# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""A polynomial approximate inverse A(sigma) = sum_k A_k sigma^k for an interval certificate.

Each node record made by iv_node.py without a prescribed inverse carries the node's own proposal in floating point:
the matrix of the low block and the symbol of the high block.  Here every entry is fitted by a polynomial in the
normalised parameter sigma, the coefficients are rounded to rationals with denominator 2^64, and the operator norm
of each coefficient A_k (from the residual space to the shape space) is bounded exactly.  The result is a proposal:
iv_node.py measures the defect of A(sigma_j) at every node, and iv_check.py uses the norms.

usage: iv_fit.py spec.json PREFIX DEGREE OUT.npz
       reads PREFIX%03d.json / PREFIX%03d_inv.npz for every node that has them; writes OUT.npz and OUT.json"""
import sys, os, json, glob
from fractions import Fraction as F
import numpy as np
import quarter_kernel as qk

spec = json.load(open(sys.argv[1]))
prefix, degree, out = sys.argv[2], int(sys.argv[3]), sys.argv[4]
sig, lows, syms, band = [], [], [], None
for j, nd in enumerate(spec["nodes"]):
    fn = prefix % j + "_inv.npz"
    if os.path.exists(fn):
        z = np.load(fn)
        sig.append(float(F(nd["sigma"]))); lows.append(z["low"]); syms.append(z["symbol"]); band = int(z["band"])
sig = np.array(sig); lows = np.array(lows); syms = np.array(syms)
m, n, low = lows.shape
assert m > degree, "need more nodes with an inverse than the degree"
V = np.vander(sig, degree + 1, increasing=True)
cl = np.linalg.lstsq(V, lows.reshape(m, -1), rcond=None)[0].reshape(degree + 1, n, low)
cs = np.linalg.lstsq(V, syms, rcond=None)[0]
fit_low = np.abs(np.einsum("mk,kij->mij", V, cl) - lows).max()
fit_sym = np.abs(V @ cs - syms).max()
DEN = 1 << 64
to_int = np.frompyfunc(lambda v: int(round(float(v) * DEN)), 1, 1)
low_int = to_int(cl)                                       # object array (degree + 1, n, low)
sym_int = to_int(cs)                                       # object array (degree + 1, 2 band / 4 + 1)

# exact bounds for the operator norms of the coefficients (the weights of the certificate, rounded up)
HIGH_MODE = int(spec.get("settings", {}).get("HIGH_MODE", 1024))
input_modes = [4 * i for i in range(n)]
shape_w = [(1 + k) * qk.weight(k, False) for k in input_modes]
norms = []
for k in range(degree + 1):
    col = max(sum(abs(int(low_int[k][i][j])) * shape_w[i] for i in range(n)) for j in range(low))
    low_norm = F(col, DEN * qk.WEIGHT_UNIT)
    sym_norm = F(sum(abs(int(v)) * qk.weight(abs(i), False) for i, v in zip(range(-band, band + 1, 4), sym_int[k])), DEN * qk.WEIGHT_UNIT)
    high_norm = sym_norm * (1 + F(1, HIGH_MODE - band))
    norms.append(max(low_norm, high_norm))
np.savez_compressed(out, low=low_int, low_den=DEN, symbol=sym_int, symbol_den=DEN, band=band, allow_pickle=True)
json.dump(dict(degree=degree, nodes_used=int(m), fit_low=float(fit_low), fit_symbol=float(fit_sym), band=band, high_mode=HIGH_MODE,
               norms=["%d/%d" % (x.numerator, x.denominator) for x in norms]), open(out.replace(".npz", ".json"), "w"), indent=1)
print("fitted degree %d from %d nodes: entrywise fit error low %.2e symbol %.2e; coefficient norms %s"
      % (degree, m, fit_low, fit_sym, " ".join("%.3g" % float(x) for x in norms)))
