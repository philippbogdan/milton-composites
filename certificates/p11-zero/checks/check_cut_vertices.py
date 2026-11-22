"""No vertex of the square pattern lies on a cut line of the hexagonal assembly.

In the sector Delta the pattern occupies {d_Delta > 3h} at period l = h^2 and is cut by three
lines.  Two of them have irrational slope and contain no point with rational coordinates
inside the sector, while all pattern vertices are rational.  The third is the horizontal line
x2 = 3h, i.e. the line  v = 3/h = 3M + 3/100  in pattern coordinates (u, v) = x / l.
A vertex of the boundary of G^square lies on it iff its second coordinate is 3/100 modulo 1.

Part 1 (brute force, small M): build the exact polygon model of the base cell
(prior/checks/planar_model.py, written from the prose), collect the second coordinates of
  * all polygon vertices, and
  * all vertices of pairwise intersections of pieces of the same body (tab x collar, arm x arm,
    arm x tab, ...),
and test them against 3/100 modulo 1.  The same run verifies that the closed-form list of
vertex ordinates used in Part 2 reproduces exactly the brute-force set.

Part 2 (closed form, all M in a range): the vertex ordinates are, with h = 100/(100M+1),
d = h/100, p = h/12, N = 2M^2, y_r = k h + h/4 (s=+1) or k h + 3h/4 (s=-1), z0 = d/2,
a_p = p/2 + d/8, L = M h:
  face 1 (ordinate = tangential coordinate y):
     collar          y_r +- p/2 + s z,                 z in {d/3, 2d/3}
     tab             y_r + s z0 +- a_p
     tab x collar    y_r +- p/2 + s z,                 z in {z0 - d/16, z0 + d/16}
     first rods      y_r - p/2 + (j + c) p/N + s z,    z in {0, d/3},   c in {1/4, 3/4}
     last rods       y_r - p/2 + (j + c) p/N + s z + eta (z - 2d/3),   z in {2d/3, d}
     arm             L + z0 +- d/32
  face 2 (ordinate = L + z):
     z in {0, d/3, 2d/3, d, z0 +- d/16, z0 +- d/32},   z0 - d/32 + (j + c) d/(16 N)
  blocks: 0, L (and 1 = 0 mod 1).
For each M the equations "ordinate = 3/100" are solved exactly (for the integer j where one
occurs).  Result expected: no solution.

usage: python3 check_cut_vertices.py BRUTE_M_MAX FORMULA_M_MAX
"""
import sys, pathlib, importlib.util
from fractions import Fraction as F

sys.dont_write_bytecode = True
ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("planar_model", str(ROOT / "prior" / "checks" / "planar_model.py"))
pm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pm)

TARGET = F(3, 100)
CS = (F(1, 4), F(3, 4))


def formula_ordinates(M, enumerate_all):
    """yield (label, value or (base, step, count)) for all vertex ordinates.
    Rod families are returned as arithmetic progressions base + j*step, j < count."""
    h = F(100, 100 * M + 1)
    d, p, N, eta = h / 100, h / 12, 2 * M * M, h
    z0, ap, L = d / 2, p / 2 + d / 8, M * h
    singles, progs = [], []
    singles += [("block", F(0)), ("block", L)]
    for z in (F(0), d / 3, 2 * d / 3, d, z0 - d / 16, z0 + d / 16, z0 - d / 32, z0 + d / 32):
        singles.append(("face2", L + z))
    for c in CS:
        progs.append(("face2 conn", L + z0 - d / 32 + c * (d / 16) / N, (d / 16) / N, N))
    singles += [("arm", L + z0 - d / 32), ("arm", L + z0 + d / 32)]
    if enumerate_all:
        ks = range(M)
    else:
        k0 = int(TARGET / h)
        ks = [k for k in (k0 - 1, k0, k0 + 1) if 0 <= k < M]
    for k in ks:
        for s, yr in ((1, k * h + h / 4), (-1, k * h + 3 * h / 4)):
            for sg in (-1, 1):
                for z in (d / 3, 2 * d / 3, z0 - d / 16, z0 + d / 16):
                    singles.append(("collar/tabxcollar", yr + sg * p / 2 + s * z))
                singles.append(("tab", yr + s * z0 + sg * ap))
            for c in CS:
                for z in (F(0), d / 3):
                    progs.append(("rod1", yr - p / 2 + c * p / N + s * z, p / N, N))
                for z in (2 * d / 3, d):
                    progs.append(("rod2", yr - p / 2 + c * p / N + s * z + eta * (z - 2 * d / 3), p / N, N))
    return singles, progs


def formula_hits(M):
    singles, progs = formula_ordinates(M, enumerate_all=False)
    hits = []
    for lab, v in singles:
        if (v - TARGET).denominator == 1:
            hits.append((lab, v))
    for lab, base, step, count in progs:
        # base + j*step = TARGET + integer n; ordinates lie in [0, 1+small), so n in {0, 1}
        for n in (0, 1):
            j = (TARGET + n - base) / step
            if j.denominator == 1 and 0 <= j < count:
                hits.append((lab, base + j * step))
    return hits


def brute(M):
    P, pieces = pm.build(M)
    vals = set()
    by_body = {}
    for pc in pieces:
        for (u, v) in pc.poly:
            vals.add(v % 1)
        if pc.kind in ("collar", "tab", "arm"):
            by_body.setdefault(pc.body, []).append(pc)
    for body, lst in by_body.items():
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                kind, meas, verts = pm.classify_intersection(lst[i].poly, lst[j].poly)
                for (u, v) in verts:
                    vals.add(v % 1)
    return vals


def formula_set(M):
    singles, progs = formula_ordinates(M, enumerate_all=True)
    vals = set(v % 1 for _, v in singles)
    for lab, base, step, count in progs:
        for j in range(count):
            vals.add((base + j * step) % 1)
    return vals


def main():
    bmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    fmax = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
    ok = True
    for M in range(2, bmax + 1):
        bv = brute(M)
        fv = formula_set(M)
        hit = TARGET in bv
        # the brute-force set also contains tab-end ordinates of connectors/arms (already in
        # the formulas) -- require exact equality of the two sets
        same = (bv == fv)
        ok &= (not hit) and same
        print(f"brute  M={M:3d}: {len(bv):7d} distinct vertex ordinates mod 1; 3/100 among them: {hit}; "
              f"closed-form list reproduces the set exactly: {same}"
              + ("" if same else f"  (only brute: {len(bv - fv)}, only formula: {len(fv - bv)})"))
    bad = []
    for M in range(2, fmax + 1):
        hits = formula_hits(M)
        if hits:
            bad.append((M, hits[:3]))
    ok &= not bad
    print(f"closed form, M = 2..{fmax}: values of M with a pattern vertex on the cut line: {len(bad)}"
          + (f"  e.g. {bad[:3]}" if bad else ""))
    print("PASS" if ok else "FAIL")


if __name__ == "__main__":
    main()
