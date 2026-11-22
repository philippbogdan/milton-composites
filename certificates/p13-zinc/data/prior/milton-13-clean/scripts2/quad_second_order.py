"""Second-order coefficient of the COMPLETE second-moment lower shear bound for cubic crystals
C = a J + p D + h K (p=1): b_quad = 1 - (6 h^2/25) g_quad + O(h^3).  Prediction: g_quad = max_j ghat_j(r),
r = 1/(a+2).  Symmetric difference in h removes the cubic term."""
import sys
sys.path.insert(0, '../scripts')
import numpy as np
from elas import cubic
from translation import energy_test
from so2 import ghat
for a in (0.5, 1.0, 2.0, 4.0, 10.0):
    r = 1 / (a + 2)
    out = []
    for h in (0.04, 0.02):
        vals = []
        for sgn in (1, -1):
            hh = sgn * h
            C = cubic(a, 1 + 3 * hh / 5, 1 - 2 * hh / 5)
            val, Q = energy_test(C, +1, +1, 0.0, 1.0, tmax=1e12)
            vals.append((1 - val / 5) / (6 * hh * hh / 25))
        out.append(0.5 * (vals[0] + vals[1]))
    extr = (4 * out[1] - out[0]) / 3
    print(f"a={a:5.1f} r={r:.4f}:  g_quad(h=.04)={out[0]:.6f}  (h=.02)={out[1]:.6f}  extrapolated {extr:.6f}   max_j ghat_j = {ghat(r).max():.6f} (j={ghat(r).argmax()})")
