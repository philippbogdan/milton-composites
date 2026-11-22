# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy"]
# ///
"""Independent floating-point check of the frozen reference curve (not part of the proof).

Uses the second-kind transmission equation of work/planar.py (planar.response), which does not involve g or W:
the effective permittivity of the array of reference solids is compared with the disk law (1) at the exact
target r*(1/100), at the test phases (solid eps = 1+i in matrix -15+i) and three other contrasts.
"""
import sys, os, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import planar as pl
pl.set_lattice_kind('hex')

ref = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'reference.json')))
PA = ref['PA']
a = {int(k): int(v) * 2.0 ** -PA for k, v in ref['A'].items()}
F = 0.01
s113 = np.sqrt(113.0)
r = (35 * s113 - 100) / 352 + (25 + 5 * s113) * F / 88


def response(N, eps1, eps2):
    """copy of planar.response with the curve given by Laurent coefficients"""
    th = 2 * np.pi * np.arange(N) / N
    w = np.exp(1j * th)
    ks = np.array(sorted(a)); cs = np.array([a[k] for k in ks])
    W = w[:, None] ** ks[None, :]
    gam = W @ cs
    dgam = 1j * (W @ (ks * cs))
    sp = np.abs(dgam)
    nu = -1j * dgam / sp
    d2 = -(W @ (ks * ks * cs))
    kappa = (dgam.real * d2.imag - dgam.imag * d2.real) / sp ** 3
    D = gam[:, None] - gam[None, :]
    np.fill_diagonal(D, 0.3)
    Fm = pl.zeta_lattice(D) - np.pi * np.conj(D)
    Kp = (-(1 / (2 * np.pi)) * Fm * nu[:, None]).real * sp[None, :] * (2 * np.pi / N)
    Kp[np.arange(N), np.arange(N)] = -kappa * sp / (2 * N)
    lam = (eps1 - eps2) / (eps1 + eps2)
    sig = np.linalg.solve(np.eye(N) / (2 * lam) + Kp, (-nu.real).astype(complex))
    Mx = (gam.real * sig * sp).sum() * 2 * np.pi / N
    return eps2 * (1 - Mx)


for N in (3072, 4608):
    out = []
    for (ein, eout) in ((1 + 1j, -15 + 1j), (1.0, 5.0), (1.0, 0.2), (1.0, -3 + 0.5j)):
        z = response(N, ein, eout)
        out.append(abs(z - pl.law(F, r, ein, eout)))
    zt = pl.law(F, r, 1 + 1j, -15 + 1j)
    print('N=%d: law at the test phases z = %.10f%+.10fi ; |response - law| at four contrasts: %s' % (N, zt.real, zt.imag, ' '.join('%.1e' % x for x in out)), flush=True)
