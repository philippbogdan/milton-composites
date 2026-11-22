"""Independent numerical probe of Astra's closed-form quadratic criterion for the joint Voigt corner
(message of 19 Nov 11:50): for P = C - Pi C with N(P)=0 (fully symmetric), the corner (kappa_V, mu_V)
passes the joint test (18) iff ||P||^2 >= ||P I_3||^2.  Axial family P = r A_2(u) + s A_4(u):
||P||^2 - ||B||^2 = (8/35) s^2 - (2/21) r^2, threshold s^2/r^2 = 5/12."""
import numpy as np, itertools
from multiprocessing import Pool
from elas import KB, hill
from joint import Joint

def sym4_to_kelvin(T):
    return np.einsum('Iij,ijkl,Jkl->IJ', KB, T, KB)

def axial(r, s, u=np.array([0, 0, 1.0])):
    d = np.eye(3)
    A0 = (np.einsum('ij,kl->ijkl', d, d) + np.einsum('ik,jl->ijkl', d, d) + np.einsum('il,jk->ijkl', d, d)) / 15
    Q = np.outer(u, u) - d / 3
    A2 = sum(np.einsum('ij,kl->ijkl', d, Q).transpose(p) for p in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (2, 3, 0, 1), (1, 3, 0, 2), (1, 2, 0, 3)]) / 7
    u4 = np.einsum('i,j,k,l->ijkl', u, u, u, u)
    A4 = u4 - A0 - A2
    return r * A2 + s * A4

def job(args):
    r, ratio = args
    P = sym4_to_kelvin(axial(r, r * ratio))
    C = np.eye(6) + P
    aV, aR, bV, bR = hill(C)
    Jt = Joint(C)
    v = Jt.value(aV, bV, tmax=1e11, mu=10.0)[0]
    B = np.einsum('ijkk->ij', axial(r, r * ratio))
    return ratio, np.sum(P * P) - np.sum(B * B), np.linalg.eigvalsh(C).min(), v

if __name__ == "__main__":
    cases = [(0.3, x) for x in (0.3, 0.5, 0.6, 0.64, 0.65, 0.7, 0.9, 1.2, -0.5, -0.7)]
    with Pool(len(cases)) as p:
        for ratio, margin, lam, v in p.map(job, cases):
            print(f"s/r={ratio:+.2f}: ||P||^2-||B||^2={margin:+.5f} (criterion {'PASS' if margin >= 0 else 'FAIL'}), min eig C={lam:.3f}, joint v at Voigt corner = {v:+.3e} -> {'not excluded' if v < 1e-9 else 'excluded'}")
