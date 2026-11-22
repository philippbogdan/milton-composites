import sys
sys.path.insert(0, '../scripts')
import numpy as np, time
from multiprocessing import Pool
from elas import cubic
from translation import energy_test
from so2 import ghat
def job(args):
    a, hh = args
    C = cubic(a, 1 + 3 * hh / 5, 1 - 2 * hh / 5)
    val, Q = energy_test(C, +1, +1, 0.0, 1.0, tmax=1e11)
    return a, hh, (1 - val / 5) / (6 * hh * hh / 25)
if __name__ == "__main__":
    As = (0.5, 1.0, 4 / 3 , 2.0, 4.0, 10.0)
    jobs = [(a, s * h) for a in As for h in (0.1, 0.05) for s in (1, -1)]
    with Pool(12) as p:
        res = p.map(job, jobs, chunksize=1)
    for a in As:
        r = 1 / (a + 2)
        g1 = np.mean([v for (aa, hh, v) in res if aa == a and abs(abs(hh) - 0.1) < 1e-12])
        g2 = np.mean([v for (aa, hh, v) in res if aa == a and abs(abs(hh) - 0.05) < 1e-12])
        print(f"a={a:6.3f} r={r:.4f}: g_quad(h=.1)={g1:.6f} (h=.05)={g2:.6f} extrap {(4*g2-g1)/3:.6f}   max_j ghat_j={ghat(r).max():.6f} (j={ghat(r).argmax()})", flush=True)
