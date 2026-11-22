"""Probe of the joint Reuss corner criterion (Q2): for fully symmetric P = S - Pi S the corner
(kappa_R, mu_R) passes the joint test (18) iff ||P||^2 = 2 ||P I_3||^2.  Axial family
P = r A_2(u) + s A_4(u): equality iff s^2/r^2 = 10/3, |s/r| = 1.8257."""
import numpy as np
from multiprocessing import Pool
from elas import hill
from joint import Joint
from corner_probe import axial, sym4_to_kelvin

def job(args):
    r, ratio = args
    T = axial(r, r * ratio)
    P = sym4_to_kelvin(T)
    S = np.eye(6) + P
    C = np.linalg.inv(S)
    aV, aR, bV, bR = hill(C)
    v = Joint(C).value(aR, bR, tmax=1e11, mu=10.0)[0]
    B = np.einsum('ijkk->ij', T)
    return ratio, np.sum(P * P) - 2 * np.sum(B * B), v

if __name__ == "__main__":
    t = np.sqrt(10 / 3)
    cases = [(0.1, x) for x in (1.0, 1.5, 1.7, 1.8, t, 1.85, 1.95, 2.2, -1.5, -t, -2.2)]
    with Pool(len(cases)) as p:
        for ratio, margin, v in p.map(job, cases):
            print(f"s/r={ratio:+.4f}: ||P||^2-2||B||^2={margin:+.6f}, joint v at Reuss corner = {v:+.3e} -> {'not excluded' if v < 1e-9 else 'excluded'}")
