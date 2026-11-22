"""Referee's independent polygon model of the base square cell of Section 5.

Built ONLY from the prose of prior/SOLUTION.md, Section 5 (not from
prior/planar_geometry.py).  Everything is exact (fractions.Fraction).

Global coordinates (u, v) of the unit cell [0,1)^2.  Block B_R = R + [0,L]^2.
Face 1: outward normal n = e1, tangent t = e2, local (z, y) = (u - L, v).
Face 2: outward normal n = e2, tangent t = e1, local (z, y) = (v - L, u).

Every piece is a convex polygon carrying
    kind  : 'block' | 'collar' | 'tab' | 'arm' | 'rod1' | 'rod2' | 'conn'
    body  : name of the rigid body it belongs to (rods are their own body)
    meta  : dictionary with what the dilation / stress checks need
"""
from fractions import Fraction as F


class Params:
    def __init__(self, M, rod_fraction=F(1, 2)):
        assert isinstance(M, int) and M >= 2
        self.M = M
        self.h = F(100, 100 * M + 1)          # h = (M + 1/100)^(-1)
        self.L = M * self.h
        self.d = self.h / 100
        assert self.d == 1 - self.L
        self.eta = self.h
        self.N = 2 * M * M
        self.p = self.h / 12
        self.z0 = self.d / 2
        self.ap = self.p / 2 + self.d / 8
        self.rf = F(rod_fraction)


class Piece:
    __slots__ = ("kind", "body", "poly", "meta")

    def __init__(self, kind, body, poly, **meta):
        self.kind, self.body, self.poly, self.meta = kind, body, poly, meta

    def __repr__(self):
        return f"Piece({self.kind}, {self.body})"


def to_global(face, z, y, L):
    """face-local (z, y) -> global (u, v)."""
    return (L + z, y) if face == 1 else (y, L + z)


def face_vectors(face):
    """(n, t) for the positive face `face`."""
    return ((1, 0), (0, 1)) if face == 1 else ((0, 1), (1, 0))


def patch_list(P):
    """Ordered chain positions r = 1..2M on a face: (r, sign, y_r)."""
    out = []
    for k in range(P.M):
        out.append((2 * k + 1, +1, k * P.h + P.h / 4))
        out.append((2 * k + 2, -1, k * P.h + 3 * P.h / 4))
    return out


def body_name(P, face, r):
    """Collar r on `face`; the two last collars are one body 'corner'."""
    return "corner" if r == 2 * P.M else f"collar{face}_{r}"


def build(M, rod_fraction=F(1, 2)):
    P = Params(M, rod_fraction)
    h, L, d, eta, N, p, z0, ap, rf = P.h, P.L, P.d, P.eta, P.N, P.p, P.z0, P.ap, P.rf
    pieces = []

    # the block and the two neighbours reached by the last bundles
    for R in ((0, 0), (1, 0), (0, 1)):
        poly = [(R[0], R[1]), (R[0] + L, R[1]), (R[0] + L, R[1] + L), (R[0], R[1] + L)]
        pieces.append(Piece("block", f"block{R[0]}{R[1]}", poly, R=R))

    for face in (1, 2):
        G = lambda z, y: to_global(face, z, y, L)
        chain = patch_list(P)
        for (r, s, yr) in chain:
            body = body_name(P, face, r)
            # collar: patch swept along m_s over d/3 <= z <= 2d/3
            za, zb = d / 3, 2 * d / 3
            poly = [G(za, yr - p / 2 + s * za), G(za, yr + p / 2 + s * za),
                    G(zb, yr + p / 2 + s * zb), G(zb, yr - p / 2 + s * zb)]
            pieces.append(Piece("collar", body, poly, face=face, r=r, s=s, yr=yr))
            # tab
            c = yr + s * z0
            poly = [G(z0 - d / 16, c - ap), G(z0 - d / 16, c + ap),
                    G(z0 + d / 16, c + ap), G(z0 + d / 16, c - ap)]
            pieces.append(Piece("tab", body, poly, face=face, r=r, s=s, c=c))
            # fine rods: first bundle (direction m_s), last bundle (direction l_s)
            for j in range(N):
                lo = (j + (1 - rf) / 2) * p / N
                hi = (j + (1 + rf) / 2) * p / N
                # first bundle, 0 <= z <= d/3
                ya, yb = yr - p / 2 + lo, yr - p / 2 + hi
                poly = [G(0, ya), G(0, yb), G(d / 3, yb + s * d / 3), G(d / 3, ya + s * d / 3)]
                pieces.append(Piece("rod1", f"rod1_{face}_{r}_{j}", poly, face=face, r=r, s=s, j=j,
                                    start_body="block00", end_body=body,
                                    z_start=F(0), z_end=d / 3, y_start=(ya, yb), slope=F(s)))
                # last bundle, 2d/3 <= z <= d, direction n + (s+eta) t
                ya2, yb2 = ya + s * zb, yb + s * zb
                sl = s + eta
                poly = [G(zb, ya2), G(zb, yb2), G(d, yb2 + sl * d / 3), G(d, ya2 + sl * d / 3)]
                nb = "block10" if face == 1 else "block01"
                pieces.append(Piece("rod2", f"rod2_{face}_{r}_{j}", poly, face=face, r=r, s=s, j=j,
                                    start_body=body, end_body=nb,
                                    z_start=zb, z_end=d, y_start=(ya2, yb2), slope=sl))
        # connectors between successive tabs: rods parallel to t
        for idx in range(len(chain) - 1):
            (r, s, yr), (r2, s2, yr2) = chain[idx], chain[idx + 1]
            c, c2 = yr + s * z0, yr2 + s2 * z0
            for j in range(N):
                lo = (j + (1 - rf) / 2) * (d / 16) / N
                hi = (j + (1 + rf) / 2) * (d / 16) / N
                zl, zh = z0 - d / 32 + lo, z0 - d / 32 + hi
                poly = [G(zl, c + ap), G(zl, c2 - ap), G(zh, c2 - ap), G(zh, c + ap)]
                pieces.append(Piece("conn", f"conn_{face}_{r}_{j}", poly, face=face, r=r, j=j,
                                    start_body=body_name(P, face, r), end_body=body_name(P, face, r2),
                                    y_start=c + ap, y_end=c2 - ap, zrange=(zl, zh)))
        # corner arm
        (r, s, yr) = chain[-1]
        c = yr + s * z0
        poly = [G(z0 - d / 32, c + ap), G(z0 - d / 32, L + z0 + d / 32),
                G(z0 + d / 32, L + z0 + d / 32), G(z0 + d / 32, c + ap)]
        pieces.append(Piece("arm", "corner", poly, face=face))
    return P, pieces


# ---------------------------------------------------------------- exact polygon tools
def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def area2(poly):
    """twice the signed area"""
    s = 0
    for i in range(len(poly)):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % len(poly)]
        s += x1 * y2 - x2 * y1
    return s


def ccw(poly):
    return poly if area2(poly) > 0 else poly[::-1]


def contains(poly, pt):
    """closed convex polygon membership (poly in any orientation)."""
    sgn = 0
    n = len(poly)
    for i in range(n):
        c = cross(poly[i], poly[(i + 1) % n], pt)
        if c != 0:
            if sgn == 0:
                sgn = 1 if c > 0 else -1
            elif (c > 0) != (sgn > 0):
                return False
    return True


def bbox(poly):
    xs = [q[0] for q in poly]
    ys = [q[1] for q in poly]
    return min(xs), max(xs), min(ys), max(ys)


def clip(subject, clipper):
    """Sutherland-Hodgman: intersection of two convex polygons (exact).
    Returns list of vertices (may be degenerate: segment or point or empty)."""
    out = ccw(list(subject))
    cl = ccw(list(clipper))
    n = len(cl)
    for i in range(n):
        a, b = cl[i], cl[(i + 1) % n]
        inp, out = out, []
        if not inp:
            break
        for k in range(len(inp)):
            cur, prv = inp[k], inp[k - 1]
            cc, cp = cross(a, b, cur), cross(a, b, prv)
            if cc >= 0:
                if cp < 0:
                    t = cp / (cp - cc)
                    out.append((prv[0] + t * (cur[0] - prv[0]), prv[1] + t * (cur[1] - prv[1])))
                out.append(cur)
            elif cp >= 0:
                t = cp / (cp - cc)
                out.append((prv[0] + t * (cur[0] - prv[0]), prv[1] + t * (cur[1] - prv[1])))
    # remove consecutive duplicates
    ded = []
    for q in out:
        if not ded or q != ded[-1]:
            ded.append(q)
    if len(ded) > 1 and ded[0] == ded[-1]:
        ded.pop()
    return ded


def classify_intersection(poly_a, poly_b):
    """('empty'|'point'|'segment'|'area', measure, vertices)"""
    ba, bb = bbox(poly_a), bbox(poly_b)
    if ba[1] < bb[0] or bb[1] < ba[0] or ba[3] < bb[2] or bb[3] < ba[2]:
        return "empty", F(0), []
    inter = clip(poly_a, poly_b)
    uniq = list(dict.fromkeys(inter))
    if not uniq:
        return "empty", F(0), []
    if len(uniq) == 1:
        return "point", F(0), uniq
    a2 = abs(area2(inter))
    if a2 == 0:
        # collinear: report squared length of the extreme pair
        best = F(0)
        ends = (uniq[0], uniq[0])
        for i in range(len(uniq)):
            for j in range(i + 1, len(uniq)):
                dd = (uniq[i][0] - uniq[j][0]) ** 2 + (uniq[i][1] - uniq[j][1]) ** 2
                if dd > best:
                    best, ends = dd, (uniq[i], uniq[j])
        return "segment", best, list(ends)
    return "area", a2 / 2, inter
