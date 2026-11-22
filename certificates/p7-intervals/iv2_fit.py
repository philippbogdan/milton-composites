# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""A polynomial approximate inverse A(s1, s2) = sum_{k1<=d1, k2<=d2} A_k1k2 s1^k1 s2^k2 for a patch certificate.

Every node record made by iv_node.py in `own` mode carries that node's proposal in floating point (the matrix of the
low block and the symbol of the high block).  Every entry is fitted by a polynomial in the two normalised
parameters; the coefficients are rounded to integers over 2^EXP and stored as int64, so A is an exact polynomial
with dyadic coefficients.  The operator norm of each coefficient is bounded exactly.  The result is a proposal:
iv_node.py measures the defect of A at every node and iv2_check.py uses the norms.

usage: iv2_fit.py spec.json PREFIX D1 D2 OUT.npz     (reads PREFIX%05d.json and PREFIX%05d_inv.npz where present)"""
import sys, os, json
from fractions import Fraction as F
import numpy as np
import quarter_kernel as qk

spec = json.load(open(sys.argv[1]))
prefix, d1, d2, out = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
g = spec["grid"]
n1, n2 = len(g["sigma1"]), len(g["sigma2"])
pts, lows, syms, band = [], [], [], None
for J in range(n1 * n2):
    fn = prefix % J + "_inv.npz"
    if os.path.exists(fn):
        z = np.load(fn)
        j1, j2 = divmod(J, n2)
        pts.append((float(F(g["sigma1"][j1])), float(F(g["sigma2"][j2]))))
        lows.append(z["low"]); syms.append(z["symbol"]); band = int(z["band"])
pts = np.array(pts); lows = np.array(lows); syms = np.array(syms)
m, n, low = lows.shape
K = (d1 + 1) * (d2 + 1)
assert m >= K, "need at least as many nodes with an inverse as coefficients"
V = np.stack([pts[:, 0] ** k1 * pts[:, 1] ** k2 for k1 in range(d1 + 1) for k2 in range(d2 + 1)], axis=1)
cl = np.linalg.lstsq(V, lows.reshape(m, -1), rcond=None)[0].reshape(K, n, low)
cs = np.linalg.lstsq(V, syms, rcond=None)[0]
fit_low = np.abs(np.einsum("mk,kij->mij", V, cl) - lows).max()
fit_sym = np.abs(V @ cs - syms).max()
EXP = 52
assert np.abs(cl).max() < 2 ** 10 and np.abs(cs).max() < 2 ** 10
low_int = np.rint(cl * 2.0 ** EXP).astype(np.int64)
sym_int = np.rint(cs * 2.0 ** EXP).astype(np.int64)
HIGH_MODE = int(spec.get("settings", {}).get("HIGH_MODE", 1024))
shape_w = np.array([(1 + 4 * i) * qk.weight(4 * i, False) for i in range(n)], dtype=object)
sym_w = np.array([qk.weight(abs(i), False) for i in range(-band, band + 1, 4)], dtype=object)
norms = []
for k in range(K):
    col = max(int((np.abs(low_int[k][:, j]).astype(object) * shape_w).sum()) for j in range(low))
    low_norm = F(col, (1 << EXP) * qk.WEIGHT_UNIT)
    sym_norm = F(int((np.abs(sym_int[k]).astype(object) * sym_w).sum()), (1 << EXP) * qk.WEIGHT_UNIT)
    norms.append(max(low_norm, sym_norm * (1 + F(1, HIGH_MODE - band))))
np.savez_compressed(out, low=low_int, low_exp=EXP, symbol=sym_int, symbol_exp=EXP, band=band, degs=np.array([d1, d2]))
json.dump(dict(degrees=[d1, d2], nodes_used=int(m), fit_low=float(fit_low), fit_symbol=float(fit_sym), band=band, high_mode=HIGH_MODE,
               norms=["%d/%d" % (x.numerator, x.denominator) for x in norms]), open(out.replace(".npz", ".json"), "w"), indent=1)
print("fitted degrees %d x %d from %d nodes: entrywise fit error low %.2e symbol %.2e; largest coefficient norms %s"
      % (d1, d2, m, fit_low, fit_sym, " ".join("%.3g" % float(x) for x in sorted(norms, reverse=True)[:6])))
