from pathlib import Path

RUN_DIR = Path(__file__).resolve().parent

import numpy as np
from elas import cubic, J6, D6, wave_basis
from translation import energy_test, SYM, field_op, load_proj, U0, vD
np.set_printoptions(linewidth=200, precision=6, suppress=True)
C = cubic(1, 1, 0.5)
val, Q, T = energy_test(C, +1, +1, 0.0, 1.0, tmax=1e13, return_T=True)
print("bound m >=", repr(val / 10))
Lop = field_op(C)
# restrict to deviatoric loads
w, vec = np.linalg.eigh(D6); Dv = vec[:, w > 0.5]
PD = np.kron(np.eye(6), Dv)             # 36 x 30
A = PD.T @ (Lop - T) @ PD
ev = np.linalg.eigvalsh(A)
print("eigs of (L_C - T) on deviatoric loads (30):"); print(ev)
Wd = np.array([np.outer(U0[:, k], Dv[:, a]).reshape(36) for k in range(3) for a in range(5)]).T
Bw = Wd.T @ T @ Wd
print("eigs of T on strain waves x dev loads (15):"); print(np.linalg.eigvalsh(Bw))
# full 36: J-load part
A36 = np.linalg.eigvalsh(Lop - T); print("eigs full 36:"); print(A36)
np.save(f'{RUN_DIR}/Tstar_cubic.npy', T)
