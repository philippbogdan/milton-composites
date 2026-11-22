"""Rational bounds over closed, independently specified TI stiffness intervals."""

import itertools
from fractions import Fraction as F

from inner import constants, hill_bulks, section

KEYS = ("C11", "C12", "C13", "C33", "C44")


def interval(value):
    if isinstance(value, list):
        if len(value) != 2:
            raise ValueError("a measurement interval needs two endpoints")
        lo, hi = (F(str(x)) for x in value)
    else:
        lo = hi = F(str(value))
    if hi < lo:
        raise ValueError("measurement interval endpoints are reversed")
    return lo, hi


def read_problem(data):
    if set(data["stiffness"]) != set(KEYS):
        raise ValueError("stiffness requires exactly C11,C12,C13,C33,C44 (GPa)")
    box = tuple(interval(data["stiffness"][k]) for k in KEYS)
    bulk = interval(data["bulk"])
    if bulk[0] <= 0:
        raise ValueError("both measured bulk endpoints must be positive")
    return box, bulk


def corners(box):
    return [constants(c) for c in itertools.product(*(sorted(set(i)) for i in box))]


def order_bounds(box, vertices):
    # Basis (e11+e22)/sqrt(2), e33 gives a 2x2 normal block. Enclose its
    # off-diagonal error sqrt(2)*w by a diagonal with entries d and 2*w*w/d.
    a, b, h, z, shear = box
    w = (h[1]-h[0])/2
    out = []
    for j, sign in enumerate((-1, 1)):
        planar = a[j]-b[1-j]
        normal = a[j]+b[j]+sign*3*w/2
        axial = z[j]+sign*4*w/3
        out.append(((normal+planar)/2, (normal-planar)/2, sum(h)/2, axial, shear[j]))
    try:
        return tuple(constants(c) for c in out)
    except ValueError:
        # The box is SPD by the vertex test. A scalar lower envelope always
        # exists. det/trace is below the smaller eigenvalue of an SPD 2x2 block.
        def floor(c):
            c11, c12, c13, c33, c44 = c
            s = c11+c12
            return min(c11-c12, 2*c44, (s*c33-2*c13*c13)/(s+c33))
        t = min(map(floor, vertices))
        return (t, F(0), F(0), t, t/2), constants(out[1])


def hill_shears(c):
    c11, c12, c13, c33, c44 = c
    s, d = c11+c12, c11-c12
    kr, kv = hill_bulks(c)
    trace_s = (s+c33)/(s*c33-2*c13*c13) + 2/d + 1/c44
    trace_c = s+c33+2*d+4*c44
    return 5/(2*(trace_s-1/(3*kr))), (trace_c-3*kv)/10


def intersect(left, right):
    lo, hi = max(left[0], right[0]), min(left[1], right[1])
    return (lo, hi) if lo <= hi else None


def midpoint(box):
    return tuple((a+b)/2 for a, b in box)


def common_bulks(box, vertices):
    # K_R increases with s=C11+C12 and z=C33. At fixed s,z its derivative
    # in h=C13 is 4*(s-2h)*(z-h)/(s+2z-4h)^2.
    a, b, h, z, sh = box
    s = a[1]+b[1]
    candidates = {v for v in (*h, s/2, z[1]) if h[0] <= v <= h[1]}
    left = max(hill_bulks((a[1],b[1],v,z[1],sh[0]))[0] for v in candidates)
    right = min(hill_bulks(c)[1] for c in vertices)
    return (left, right) if left <= right else None


def sample_materials(box, vertices, bulk):
    # Feasible point samples improve existential bounds. No exclusion is
    # inferred from sampling. Include a material in the band even at collapse.
    soft = tuple(box[i][j] for i, j in enumerate((0, 1, 1, 0, 0)))
    hard = tuple(box[i][j] for i, j in enumerate((1, 0, 0, 1, 1)))
    hard_low_shear = tuple(box[i][j] for i, j in enumerate((1, 1, 0, 1, 1)))
    samples = [midpoint(box), soft, hard, hard_low_shear]
    if not any(intersect(hill_bulks(c), bulk) for c in samples):
        first = min(vertices, key=lambda c: hill_bulks(c)[0])
        last = max(vertices, key=lambda c: hill_bulks(c)[1])
        if intersect(hill_bulks(first), bulk):
            samples.append(first)
        else:
            # From this low-Reuss vertex the affine Voigt bulk crosses the band.
            p, q = hill_bulks(first)[1], hill_bulks(last)[1]
            f = (bulk[0]-p)/(q-p)
            samples.append(tuple((1-f)*a+f*b for a, b in zip(first, last)))
    return list(dict.fromkeys(c for c in samples if intersect(hill_bulks(c), bulk)))


def boxed_anchors(limits, get_anchors):
    lo, hi = map(get_anchors, limits)
    return [(a[0], b[1], a[2], b[3]) for a, b in zip(lo, hi)]


def slices(bulk, bins):
    lo, hi = bulk
    if lo == hi:
        return [bulk]
    return [(lo+(hi-lo)*i/bins, lo+(hi-lo)*(i+1)/bins) for i in range(bins)]


def stiffness_axes(box, counts):
    if len(counts)!=5 or any(type(i) is not int or i<1 for i in counts):
        raise ValueError("expected five positive integer stiffness subdivision counts")
    return [slices(interval,n) for interval,n in zip(box,counts)]


def certified_section(points, band, hills):
    low, high = section(points, band)
    # Nonempty slices always have an extremizer between the global Hill bounds.
    return (hills[1] if low is None else min(low, hills[1]),
            hills[0] if high is None else max(high, hills[0]))
