import numpy as np, sys
from elas import cubic
from joint import Joint
C = cubic(1, 1, 0.5)
Jt = Joint(C)
ref = 0.32052962366010473
for dm in [-3e-6, -1e-6, -3e-7, 3e-7, 1e-6, 3e-6, 1e-5]:
    v, y, eq = Jt.value(1.0, 2 * (ref + dm), tmax=1e11, mu=10.0)
    print(f"m = ref{dm:+.1e}: v = {v:+.4e}"); sys.stdout.flush()
