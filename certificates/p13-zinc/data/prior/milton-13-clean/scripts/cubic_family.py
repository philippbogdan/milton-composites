"""Cubic crystals with shear eigenvalues d=1, o=1/2 and varying hydrostatic eigenvalue a = 3 kappa:
complete second-moment lower bound on mu versus the best laminate (trees with root (F)), relative to
the Hill shear width.  Does the scheme close for stiff bulk (high Poisson ratio)?"""
import numpy as np, sys
from multiprocessing import Pool
from elas import cubic, hill
from translation import energy_test
from froot import optimise_F

def lam_job(args):
    a, depth, seed = args
    C = cubic(a, 1.0, 0.5)
    try:
        x, f, T, xs = optimise_F(C, depth, 0.0, 1.0, 1, 1, seed, maxit=4000)
        return a, depth, f / 2
    except Exception:
        return a, depth, np.inf

if __name__ == "__main__":
    As = [0.2, 0.5, 1.0, 2.0, 5.0, 20.0, 200.0]
    jobs = [(a, d, s) for a in As for d in (1, 2, 3, 4) for s in range(6)]
    with Pool(24) as p:
        res = p.map(lam_job, jobs, chunksize=1)
    print("  a=3k     nu     mu_R      m_quad      best laminate (2,4,8,16 leaves + F)                 gap/(mu_V-mu_R)")
    for a in As:
        C = cubic(a, 1.0, 0.5)
        aV, aR, bV, bR = hill(C)
        val, Q = energy_test(C, +1, +1, 0.0, 1.0, tmax=1e11)
        mq = val / 10
        best = [min(r[2] for r in res if r[0] == a and r[1] == d) for d in (1, 2, 3, 4)]
        k = a / 3; mu = 0.35; nu = (3 * k - 2 * mu) / (2 * (3 * k + mu))
        print(f"{a:7.1f} {nu:6.3f} {bR/2:9.6f} {mq:11.8f}   " + " ".join(f"{b:.8f}" for b in best) + f"   {(min(best)-mq)/(bV/2-bR/2):.4f}", flush=True)
