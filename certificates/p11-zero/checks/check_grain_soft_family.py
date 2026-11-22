"""The two kinds of band of a grain can fold by different amounts.

For independent core height ratios c_plus, c_minus in (2f/3, 1] the grain has
the mean gradient
    G = p3*I + (1-p3) * [[1, (a(c_plus) - a(c_minus))/2], [0, (c_plus + c_minus)/2]],
with every plate rigid and every sheet either rigidly turned or folded.  The
script checks, on a grid of (f, c_plus, c_minus):
  * compatibility of all splits (shared columns / rank-one jumps);
  * the folding conditions |H w| <= 1 and det H > p1 in each band separately;
  * the first-order strain of one band folding alone: e*N with
    N = [[0, sqrt3/2], [sqrt3/2, -1]] (no stretch along e1 and along the
    60-degree plates, shortening along the sheets), eigenvalues 1/2 and -3/2.
Run: python3 check_grain_soft_family.py
"""
import numpy as np
q = np.sqrt(3) / 2

def band(f, c, sg):
    f1, f2 = f / 3, 2 * f / 3
    p2 = (f2 - f1) / (1 - f1)
    v = np.array([0.5, sg * q]); w = np.array([0.5, -sg * q]); n = np.array([sg * q, 0.5]) * 1.0
    u = np.sqrt(1 - q * q * c * c); a = (u - 0.5) / q
    B = np.array([[1.0, sg * a], [0.0, c]]); Bv = B @ v
    cs, sn = Bv @ v, Bv[1] * v[0] - Bv[0] * v[1]
    R = np.array([[cs, -sn], [sn, cs]])
    H = (B - p2 * R) / (1 - p2)
    return dict(B=B, R=R, H=H, v=v, w=w, a=a, p1=f1, p2=p2)

cnt = 0; worst = np.inf; worst_det = np.inf
for f in np.linspace(0.05, 0.95, 19):
    f2 = 2 * f / 3; p3 = (f - f2) / (1 - f2)
    cs_ = np.linspace(f2 + 1e-6, 1.0, 40)
    for cp in cs_:
        for cm in cs_:
            bp, bm = band(f, cp, +1), band(f, cm, -1)
            # shared e1 column between the two bands, the core mean and the thick plates
            assert np.allclose(bp['B'][:, 0], [1, 0]) and np.allclose(bm['B'][:, 0], [1, 0])
            core = 0.5 * (bp['B'] + bm['B'])
            assert np.allclose(core, [[1, (bp['a'] - bm['a']) / 2], [0, (cp + cm) / 2]])
            for b in (bp, bm):
                assert abs(np.linalg.norm(b['B'] @ b['v']) - 1) < 1e-12          # 60-degree plates keep their length
                assert np.allclose(b['H'] @ b['v'], b['R'] @ b['v'])              # sheets material compatible with the plates
                worst = min(worst, 1 - np.linalg.norm(b['H'] @ b['w']))
                worst_det = min(worst_det, np.linalg.det(b['H']) - b['p1'])
            cnt += 1
print("%d triples (f, c+, c-): min(1-|Hw|) = %.2e, min(det H - p1) = %.2e  -> both bands fold independently" % (cnt, worst, worst_det))
assert worst > -1e-12 and worst_det > 0
e = 1e-6; b = band(0.6, 1 - e, +1)
N = (0.5 * (b['B'] + b['B'].T) - np.eye(2)) / e
print("first-order strain of one band folding alone, per unit compression of the band:\n", np.round(N, 5))
assert np.allclose(N, [[0, q], [q, -1]], atol=1e-5)
print("eigenvalues:", np.round(np.linalg.eigvalsh(N), 5), " normal strains along e1, v, w:", np.round([N[0, 0], b['v'] @ N @ b['v'], b['w'] @ N @ b['w']], 5))
print("grain soft family check passed")
