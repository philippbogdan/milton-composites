import numpy as np
from elas import hill, J6, D6
from joint import Joint
from translation import energy_test
def blk(A3, d3):
    M = np.zeros((6, 6)); M[:3, :3] = A3; M[3:, 3:] = np.diag(d3); return M
Fm = blk([[25, 13, -17], [13, 25, -17], [-17, -17, -8]], [-27, -27, 12]) / 7.0
S = (507 / 500) * J6 + D6 + Fm / 20
C = np.linalg.inv(S)
aV, aR, bV, bR = hill(C)
print("eig S:", np.round(np.linalg.eigvalsh(S), 4))
print("Hill: a in [%.9f, %.9f]  (k in [%.9f, %.9f]);  b in [%.9f, %.9f]" % (aR, aV, aR / 3, aV / 3, bR, bV))
Jt = Joint(C)
for (a, b) in [(1.0, 1.0), (1.0, 1.0 + 1e-6), (1.0, 1.0 - 1e-6), (1.0 + 3e-4, 1.0), (1.0 - 3e-4, 1.0), (1.0 + 2e-3, 1.0), (1.0 - 2e-3, 1.0), (1.0 - 5e-3, 1.0), (1.0 + 5e-3, 1.0)]:
    v, y, eq = Jt.value(a, b, tmax=1e12, mu=10.0)
    print(f"(a,b)=({a:.6f},{b:.7f})  i.e. (k,mu)=({a/3:.6f},{b/2:.7f}):  v = {v:+.3e}  ->", "NOT excluded" if v < 1e-9 else "excluded")
