"""Exact evaluation of the polynomial families of profiles used by the interval and patch certificates.

A family on a patch is p(s1, s2) = sum_{k1,k2} c[k1][k2] T_k1(s1) T_k2(s2) with vectors c[k1][k2] of cosine
coefficients, given as integers over a common denominator.  The node profile at a node (s1, s2) is, by definition,
p(s1, s2) with every coefficient rounded to the nearest multiple of 1/GRID.  Node program and checker both use this
module, so they mean the same profile."""
import hashlib
from fractions import Fraction as F

GRID = 10 ** 30


def cheb_values(s, m):
    t = [F(1), F(s)]
    for k in range(2, m + 1):
        t.append(2 * s * t[-1] - t[-2])
    return t[:m + 1]


def cheb_integers(s, m):
    """integers t_k with T_k(s) = t_k / q^k for the rational s = p/q"""
    p, q = F(s).numerator, F(s).denominator
    t = [1, p]
    for k in range(2, m + 1):
        t.append(2 * p * t[-1] - q * q * t[-2])
    return t[:m + 1], q


def family2(fam, s1, s2):
    """exact p(s1, s2): list of rationals (integer arithmetic over the common denominator)"""
    c = fam["cheb_int"]; den = int(fam["cheb_den"])
    m1, m2 = len(c) - 1, len(c[0]) - 1
    t1, q1 = cheb_integers(s1, m1); t2, q2 = cheb_integers(s2, m2)
    w1 = [t1[k] * q1 ** (m1 - k) for k in range(m1 + 1)]          # T_k1(s1) q1^m1
    w2 = [t2[k] * q2 ** (m2 - k) for k in range(m2 + 1)]
    modes = len(c[0][0])
    out = [0] * modes
    for k1, row in enumerate(c):
        for k2, vec in enumerate(row):
            w = w1[k1] * w2[k2]
            if w:
                for j, v in enumerate(vec):
                    if v:
                        out[j] += w * int(v)
    common = den * q1 ** m1 * q2 ** m2
    return [F(v, common) for v in out]


def family2_slow(fam, s1, s2):
    """the same with rational arithmetic throughout (kept as a cross-check)"""
    c = fam["cheb_int"]; den = int(fam["cheb_den"])
    t1 = cheb_values(s1, len(c) - 1); t2 = cheb_values(s2, len(c[0]) - 1)
    modes = len(c[0][0])
    out = [F(0)] * modes
    for k1, row in enumerate(c):
        for k2, vec in enumerate(row):
            w = t1[k1] * t2[k2]
            if w:
                for j, v in enumerate(vec):
                    if v:
                        out[j] += w * int(v)
    return [v / den for v in out]


def rounded(v):
    return [F((2 * x.numerator * GRID + x.denominator) // (2 * x.denominator), GRID) for x in v]


def targets2(fam, b, s1, s2):
    """(mean square target, ratio target) at the node: 4 b f and r"""
    f = F(fam["f_c"]) + F(fam["h1"]) * s1
    r = F(fam["r_c"]) + F(fam["h2"]) * s2
    return 4 * F(b) * f, r


def profile_sha(x):
    """a fingerprint of a profile given as exact rationals"""
    return hashlib.sha256(",".join("%d/%d" % (F(c).numerator, F(c).denominator) for c in x).encode()).hexdigest()


def inverse_norms_1d(npzfile, high_mode):
    """exact bounds for the operator norms of the coefficients A_k of a polynomial inverse written by iv_fit.py"""
    import numpy as np
    import quarter_kernel as qk
    z = np.load(npzfile, allow_pickle=True)
    low, sym, band = z["low"], z["symbol"], int(z["band"])
    lden, sden = int(z["low_den"]), int(z["symbol_den"])
    n = low.shape[1]
    shape_w = [(1 + 4 * i) * qk.weight(4 * i, False) for i in range(n)]
    out = []
    for k in range(low.shape[0]):
        col = max(sum(abs(int(low[k][i][j])) * shape_w[i] for i in range(n)) for j in range(low.shape[2]))
        low_norm = F(col, lden * qk.WEIGHT_UNIT)
        sym_norm = F(sum(abs(int(v)) * qk.weight(abs(i), False) for i, v in zip(range(-band, band + 1, 4), sym[k])), sden * qk.WEIGHT_UNIT)
        out.append(max(low_norm, sym_norm * (1 + F(1, high_mode - band))))
    return out


def inverse_norms_2d(npzfile, high_mode):
    """the same for a two-variable inverse written by iv2_fit.py; returns the norms and the degrees"""
    import numpy as np
    import quarter_kernel as qk
    z = np.load(npzfile)
    low, sym, band = z["low"], z["symbol"], int(z["band"])
    le, se = int(z["low_exp"]), int(z["symbol_exp"])
    n = low.shape[1]
    shape_w = np.array([(1 + 4 * i) * qk.weight(4 * i, False) for i in range(n)], dtype=object)
    sym_w = np.array([qk.weight(abs(i), False) for i in range(-band, band + 1, 4)], dtype=object)
    out = []
    for k in range(low.shape[0]):
        col = max(int((np.abs(low[k][:, j]).astype(object) * shape_w).sum()) for j in range(low.shape[2]))
        low_norm = F(col, (1 << le) * qk.WEIGHT_UNIT)
        sym_norm = F(int((np.abs(sym[k]).astype(object) * sym_w).sum()), (1 << se) * qk.WEIGHT_UNIT)
        out.append(max(low_norm, sym_norm * (1 + F(1, high_mode - band))))
    return out, [int(v) for v in z["degs"]]


def file_sha(fn):
    return hashlib.sha256(open(fn, "rb").read()).hexdigest()
