"""Independent replay of laminate-tree constructions with rigorous ball arithmetic (python-flint arb).

This re-derives every step from the formulas (not from the partner's code):
  * grain stiffness of a transversely isotropic crystal with axis u (Kelvin orthonormal basis),
  * simple laminate of two tensors with normal n and fraction f of the second,
  * terminal differential-scheme roots (CONSTRUCTIONS.md (E)-(F)) for P = J and P = D,
  * coated-laminate interpolation between two isotropic materials (REGION.md (25)) to an exact bulk.
All quantities are arb balls; the reported intervals are rigorous enclosures of the exact values.
"""
import json
from fractions import Fraction as Fr
from itertools import permutations
from flint import arb, arb_mat, ctx, fmpq

PAIRS = [(0, 0), (1, 1), (2, 2), (1, 2), (2, 0), (0, 1)]


def A(x):
    if isinstance(x, arb):
        return x
    if isinstance(x, Fr):
        return arb(fmpq(x.numerator, x.denominator))
    return arb(x)


def kelvin_of_sym(m):
    """6-vector (orthonormal Kelvin) of a symmetric 3x3 arb matrix given as nested lists."""
    r2 = arb(2).sqrt()
    return [m[0][0], m[1][1], m[2][2], r2 * m[1][2], r2 * m[2][0], r2 * m[0][1]]


def U_of(n):
    """6x3 arb_mat with columns the Kelvin vectors of n (.) e_k = (n e_k^T + e_k n^T)/2, n normalised."""
    nn = (A(n[0]) ** 2 + A(n[1]) ** 2 + A(n[2]) ** 2).sqrt()
    nh = [A(v) / nn for v in n]
    cols = []
    for k in range(3):
        m = [[arb(0)] * 3 for _ in range(3)]
        m = [[(nh[i] * (1 if j == k else 0) + nh[j] * (1 if i == k else 0)) / 2 for j in range(3)] for i in range(3)]
        cols.append(kelvin_of_sym(m))
    return arb_mat(6, 3, [cols[k][i] for i in range(6) for k in range(3)])


def grain(consts, axis):
    """Kelvin 6x6 stiffness (arb_mat) of the TI crystal with symmetry axis along `axis`."""
    c11, c12, c13, c33, c44 = [A(c) for c in consts]
    lam = c12; mu = (c11 - c12) / 2
    al = c13 - c12; be = c44 - mu; ga = c11 + c33 - 2 * c13 - 4 * c44
    nn = A(axis[0]) ** 2 + A(axis[1]) ** 2 + A(axis[2]) ** 2
    P = [[A(axis[i]) * A(axis[j]) / nn for j in range(3)] for i in range(3)]
    d = [[arb(1 if i == j else 0) for j in range(3)] for i in range(3)]
    r2 = arb(2).sqrt()

    def comp(i, j, k, l):
        return (lam * d[i][j] * d[k][l] + mu * (d[i][k] * d[j][l] + d[i][l] * d[j][k])
                + al * (d[i][j] * P[k][l] + P[i][j] * d[k][l])
                + be * (d[i][k] * P[j][l] + d[i][l] * P[j][k] + d[j][k] * P[i][l] + d[j][l] * P[i][k])
                + ga * P[i][j] * P[k][l])
    out = []
    for a, (i, j) in enumerate(PAIRS):
        for b, (k, l) in enumerate(PAIRS):
            v = comp(i, j, k, l)
            if a >= 3:
                v = v * r2
            if b >= 3:
                v = v * r2
            out.append(v)
    return arb_mat(6, 6, out)


def laminate(L1, L2, n, f):
    """Two-phase simple laminate, fraction f of L2, layer normal n (exact formula)."""
    f = A(f)
    U = U_of(n)
    D = L1 - L2
    M = U.transpose() * (L1 * f + L2 * (1 - f)) * U
    X = D * U
    return L1 * (1 - f) + L2 * f - (X * M.inv() * X.transpose()) * (f * (1 - f))


def terminal_roots(Aeff, n):
    """Positive roots (x_J, x_D) of the quadratics (E) for the tensor Aeff and normal n."""
    U = U_of(n)
    G = U * (U.transpose() * Aeff * U).inv() * U.transpose()
    I6 = arb_mat(6, 6, [arb(1 if i == j else 0) for i in range(6) for j in range(6)])
    e = [arb(1) / arb(3).sqrt()] * 3 + [arb(0)] * 3
    J = arb_mat(6, 6, [e[i] * e[j] for i in range(6) for j in range(6)])
    Dm = I6 - J

    def tr(M):
        return sum((M[i, i] for i in range(6)), arb(0))
    roots = []
    for P, rank in ((J, 1), (Dm, 5)):
        z = tr(P * (Aeff - Aeff * G * Aeff))
        ell = 2 * tr(P * G * Aeff) - rank
        q = tr(P * G)
        roots.append((ell + (ell * ell + 4 * q * z).sqrt()) / (2 * q))
    return roots[0], roots[1]


def tree_tensor(consts, tree):
    axes, normals, fr, den = tree['axes'], tree['normals'], tree['fractions'], tree['denominator']
    level = [grain(consts, a) for a in axes]
    idx = 0
    while len(level) > 1:
        nxt = []
        for left, right in zip(level[::2], level[1::2]):
            nxt.append(laminate(left, right, normals[idx], Fr(fr[idx], den)))
            idx += 1
        level = nxt
    assert idx == len(normals)
    return level[0]


def anchor(consts, tree):
    """(K, mu) balls of the isotropic material obtained from the tree by the terminal construction."""
    T = tree_tensor(consts, tree)
    xj, xd = terminal_roots(T, tree['root_normal'])
    return xj / 3, xd / 2


def mix(K, host, core):
    """Coated-laminate interpolation (REGION.md (25)): host (P,g), core (Acore,b) -> shear at bulk K.
    Returns (f, mu) balls; valid when 0 <= f <= 1."""
    P, g = host
    Ac, b = core
    K = A(K)
    f = (K - P) * (3 * Ac + 4 * g) / ((Ac - P) * (3 * K + 4 * g))
    d = arb(2) / 5 * (1 / g + 2 / (3 * P + 4 * g))
    mu = g + f * (b - g) / (1 + (1 - f) * d * (b - g))
    return f, mu


def section(consts, trees, K, prec=400):
    """Rigorous enclosures of the smallest and largest shear reached at exactly bulk K by mixing any
    ordered pair of anchors that bracket K.  Returns (min_shear_ball, max_shear_ball, details)."""
    ctx.prec = prec
    pts = [anchor(consts, t) for t in trees]
    Kb = A(K)
    best_lo = best_hi = None
    info = {}
    for i, j in permutations(range(len(pts)), 2):
        (P, g), (Ac, b) = pts[i], pts[j]
        if not ((P < Kb and Kb < Ac) or (Ac < Kb and Kb < P)):
            continue
        f, mu = mix(Kb, pts[i], pts[j])
        if not (f > 0 and f < 1):
            continue
        if best_lo is None or mu.upper() < best_lo.upper():
            best_lo = mu; info['min'] = (i, j, f)
        if best_hi is None or mu.lower() > best_hi.lower():
            best_hi = mu; info['max'] = (i, j, f)
    return best_lo, best_hi, pts, info


if __name__ == "__main__":
    import argparse
    from pathlib import Path
    root = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description="Independent ball replay of fixed laminate witnesses")
    p.add_argument("certificate",nargs="?",type=Path,default=root/"certificates/zinc66.json")
    p.add_argument("--precision",type=int,default=400,help="working precision in bits")
    p.add_argument("--output",type=Path)
    args = p.parse_args()
    ctx.prec = args.precision
    cert = json.loads(args.certificate.read_text())
    path = args.certificate.parent/cert["tree_file"] if "tree_file" in cert else root/"certificates/inner.json"
    if path.suffix==".gz":
        import gzip
        with gzip.open(path,"rt") as stream:
            trees = json.load(stream)["trees"]
    else:
        trees = json.loads(path.read_text())["trees"]
    c = tuple(Fr(cert["stiffness"][key]) for key in ("C11","C12","C13","C33","C44"))
    k = A(Fr(cert["bulk"]))
    pairs = cert["tree_pairs"]
    points = {i:anchor(c,trees[i]) for i in {i for ij in pairs.values() for i in ij}}
    report = {"precision_bits":args.precision, "witnesses":{}}
    for side in ("minimum","maximum"):
        i,j = pairs[side]
        a,b = points[i][0],points[j][0]
        if not (a<k<b or b<k<a):
            raise ArithmeticError("the independently enclosed bulks do not bracket the specified bulk")
        f,mu = mix(k,points[i],points[j])
        lo,hi = map(Fr,cert["brackets"][side])
        inward = mu.upper()<=A(hi) if side=="minimum" else mu.lower()>=A(lo)
        if not (f>0 and f<1 and inward):
            raise ArithmeticError("the independent balls do not prove the requested inward endpoint")
        report["witnesses"][side] = dict(host_index=i,core_index=j,
                                          core_fraction=f.str(20),shear_GPa=mu.str(20))
    output = json.dumps(report,indent=2)+"\n"
    if args.output:
        args.output.write_text(output)
    print(output,end="")
