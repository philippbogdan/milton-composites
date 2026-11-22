"""Build exact rational primal (second-moment) and dual (translation) certificates enclosing the
complete quadratic bound for the cubic benchmark C = diag(1,1,1,1/2,1/2,1/2) (Kelvin).

Dual  (lower bound on the optimum):  T = sum y_j T_j,  K(x)G - T >= 0,  T >= 0 on waves  =>  10 m >= T(D).
Primal (upper bound on the optimum): M >= 0 (30x30), N >= 0 (15x15) with
        <T_j, M> - <T_j|waves, N> = T_j(D)  for the 7 invariant forms  =>  sup_T T(D) <= <K(x)G, M>.
"""
from pathlib import Path
import json, sys
from fractions import Fraction
import numpy as np
from exactforms import independent_forms, gram_load, mean_D, WAVE_ROWS
from sdp import LMI, solve, barrier_terms

mats, pairs = independent_forms()
TJ = np.array(mats, dtype=float)
G = gram_load().astype(float)
Lop = np.kron(np.eye(6), G)                      # benchmark: raw stiffness K = I_6
xbar = np.array([float(v) for v in mean_D()])
c = np.array([xbar @ T @ xbar for T in TJ])
widx = [s * 5 + p for s in WAVE_ROWS for p in range(5)]
TW = TJ[:, widx][:, :, widx]
blocks = [LMI(Lop, -TJ), LMI(np.zeros((15, 15)), TW)]
# strictly feasible start: T = 0.25 |X|^2 (the Frobenius form is the pairing (0,4),(1,5),(2,6),(3,7))
iF = [k for k, p in enumerate(pairs) if p == [(0, 4), (1, 5), (2, 6), (3, 7)]][0]
Wv = np.diag([1, 1, 1, 2, 2, 2.])
assert np.abs(TJ[iF] - 2 * np.kron(Wv, G)).max() < 1e-12
y0 = np.zeros(7); y0[iF] = 0.125

def central(t_target):
    y, val, gap = solve(c, blocks, y0, tmax=t_target, mu=5.0, tol=1e-13)
    return y, val

# ---------- dual certificate (lower bound) ----------
y_hi, val_hi = central(1e12)
print("numerical optimum 10 m =", val_hi, " m =", val_hi / 10)
def rat(x, den):
    return Fraction(int(round(x * den)), den)
y_in, _ = central(1e9)                           # slightly interior point for safe rounding
DEN_Y = 10 ** 12
y_rat = [rat(v, DEN_Y) for v in y_in]

# ---------- primal certificate (upper bound) ----------
T_SM = 1e8
y_c, val_c = central(T_SM)
t_eff = None
T = np.tensordot(y_c, TJ, axes=1)
F1 = Lop - T; F2 = np.tensordot(y_c, TW, axes=1)
M0 = np.linalg.inv(F1); N0 = np.linalg.inv(F2)
# scale so that the 7 moment equations hold (least squares on a single scalar)
lhs = np.array([np.sum(Tj * M0) - np.sum(Twj * N0) for Tj, Twj in zip(TJ, TW)])
scale = (lhs @ c) / (lhs @ lhs)
M0 *= scale; N0 *= scale
res = np.array([np.sum(Tj * M0) - np.sum(Twj * N0) for Tj, Twj in zip(TJ, TW)]) - c
print("float residual of moment equations:", np.abs(res).max(), " float objective/10:", np.sum(Lop * M0) / 10)
DEN = 10 ** 18
Mr = [[rat(M0[i, j] if i <= j else M0[j, i], DEN) for j in range(30)] for i in range(30)]
Nr = [[rat(N0[i, j] if i <= j else N0[j, i], DEN) for j in range(15)] for i in range(15)]
TJi = [np.array(m, dtype=object) for m in mats]
xb = mean_D()
def pair30(A, B):
    return sum(Fraction(int(A[i][j])) * B[i][j] for i in range(30) for j in range(30))
def pairW(A, B):
    return sum(Fraction(int(A[widx[i]][widx[j]])) * B[i][j] for i in range(15) for j in range(15))
cj = [sum(xb[i] * Fraction(int(Tm[i][j])) * xb[j] for i in range(30) for j in range(30)) for Tm in mats]
r = [cj[k] - pair30(mats[k], Mr) + pairW(mats[k], Nr) for k in range(7)]
import sympy
Gam = sympy.Matrix(7, 7, lambda i, j: int(np.sum(np.array(mats[i], dtype=object) * np.array(mats[j], dtype=object))))
sol = Gam.LUsolve(sympy.Matrix([sympy.Rational(v.numerator, v.denominator) for v in r]))
corr = [Fraction(int(v.p), int(v.q)) for v in sol]
print("correction coefficients (float):", [float(v) for v in corr])
M = [[Mr[i][j] + sum(corr[k] * int(mats[k][i][j]) for k in range(7)) for j in range(30)] for i in range(30)]
out = dict(
    crystal="cubic benchmark: raw stiffness K = I_6 (Kelvin diag 1,1,1,1/2,1/2,1/2)",
    pairings=[[list(pp) for pp in p] for p in pairs],
    dual_y=[[v.numerator, v.denominator] for v in y_rat],
    primal_M=[[[M[i][j].numerator, M[i][j].denominator] for j in range(30)] for i in range(30)],
    primal_N=[[[Nr[i][j].numerator, Nr[i][j].denominator] for j in range(15)] for i in range(15)],
)
destination = Path(__file__).resolve().parent.parent / 'certs' / 'cubic_ceiling.json'
with destination.open('w') as stream:
    json.dump(out, stream)
print("written", destination)
