from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np
from elas import cubic, J6, D6, wave_basis, rot6, rot_axis, to_mat, e_h
from translation import SYM, field_op, U0, vD
from sdp import LMI, solve
np.set_printoptions(linewidth=220, precision=5, suppress=True)
C = cubic(1, 1, 0.5)
w, vec = np.linalg.eigh(D6); Dv = vec[:, w > 0.5]
PD = np.kron(np.eye(6), Dv)             # 36 x 30  (dev loads)
# invariant forms restricted to dev loads
R = np.array([PD.T @ T @ PD for T in SYM]).reshape(12, -1)
u, s, vt = np.linalg.svd(R, full_matrices=False)
r = int(np.sum(s > 1e-9)); print("invariant forms on V x V_D:", r)
TB = vt[:r].reshape(r, 30, 30)
Lop = PD.T @ field_op(C) @ PD
Wd = np.array([np.outer(U0[:, k], Dv[:, a]).reshape(36) for k in range(3) for a in range(5)]).T
Wd = PD.T @ Wd                           # 30 x 15
z = PD.T @ vD
c = np.array([z @ T @ z for T in TB])
blocks = [LMI(Lop, -TB), LMI(np.zeros((15, 15)), np.array([Wd.T @ T @ Wd for T in TB]))]
Id = np.array([np.trace(T) for T in TB])
t_final = 1e12
y, val, gap = solve(c, blocks, 0.25 * Id, tmax=t_final, mu=5.0)
print("bound m >=", val / 10)
T = np.tensordot(y, TB, axes=1)
F1 = Lop - T; F2 = Wd.T @ T @ Wd
tt = 5.0 ** np.ceil(np.log(t_final) / np.log(5.0))
M = np.linalg.inv(F1); M /= 1.0   # proportional to primal second moment (scale fixed below)
N = np.linalg.inv(F2)
# scale: primal feasibility  <T_j,M> = T_j(z) + <W^T T_j W, N>  -> M,N scaled by 1/t
ev, evec = np.linalg.eigh(F1)
print("eigs F1:", ev[:12])
K = evec[:, :4]
ev2, evec2 = np.linalg.eigh(F2)
print("eigs F2:", ev2[:8])
# dual scaling
for sc in [1.0]:
    res = [np.sum(Tj * M) - np.sum((Wd.T @ Tj @ Wd) * N) for Tj in TB]
    rhs = [z @ Tj @ z for Tj in TB]
    ratio = np.array(rhs) / np.array(res)
    print("ratios rhs/(M-N pairing):", ratio)
t_eff = 1 / np.median(ratio)
M = M / t_eff; N = N / t_eff
print("eigs of M (primal 2nd moment):", np.linalg.eigvalsh(M)[-8:])
print("eigs of N (wave covariance):", np.linalg.eigvalsh(N)[-6:])
print("energy <L,M> /10 =", np.sum(Lop * M) / 10)
np.savez(f'{RUN_DIR}/cubic_primal.npz', T=T, M=M, N=N, K=K, PD=PD, Wd=Wd, TB=TB, y=y)
# describe kernel: each kernel vector is a 6x5 matrix in (V, V_D-basis); convert to 6x6 map on V vanishing on e
print("kernel vectors as 6x6 maps (rows=strain comps, cols=load comps):")
for i in range(4):
    Xk = K[:, i].reshape(6, 5) @ Dv.T
    print(np.round(Xk, 4)); print()
