"""Numerical probe, at arbitrary (triclinic) symmetry, of Astra's closed-form quadratic criteria for the
joint Hill corners (message of 19 Nov 11:50, '(Q3)'):  with P = L - Pi L, B = P I_3, H = N(P),
   joint Reuss corner (L = S) passes (18)  iff  B:H = 0 and ||P||^2 = 2||B||^2 + ||H||^2,
   joint Voigt corner (L = C) passes (18)  iff  H = 0   and ||P||^2 >= ||B||^2.
Random traceless B, H are prescribed, the harmonic (degree-four) part is scaled to hit or miss the
criterion, and the joint second-moment solver is asked whether the corner is excluded."""
import numpy as np, itertools, sys
from multiprocessing import Pool
from elas import KB, hill, J6, D6
from joint import Joint

eps3 = np.zeros((3, 3, 3))
for i, j, k in itertools.permutations(range(3)):
    eps3[i, j, k] = np.linalg.det(np.eye(3)[[i, j, k]])

def full(PK):
    return np.einsum('Iij,IJ,Jkl->ijkl', KB, PK, KB)
def Bof(PK):
    return np.einsum('ijkk->ij', full(PK))
def Hof(PK):
    return np.einsum('pik,qjl,ijkl->pq', eps3, eps3, full(PK))

# orthonormal basis of the anisotropic part of the 21-dim space
basis = []
for i in range(6):
    for j in range(i, 6):
        E = np.zeros((6, 6)); E[i, j] = E[j, i] = 1.0
        basis.append(E / np.linalg.norm(E))
basis = np.array(basis)
iso = np.array([J6.ravel() / np.linalg.norm(J6), D6.ravel() / np.linalg.norm(D6)])
Bm = basis.reshape(21, 36)
Bm = Bm - (Bm @ iso.T) @ iso
u, s, vt = np.linalg.svd(Bm, full_matrices=False)
aniso = vt[:19].reshape(19, 6, 6)                     # orthonormal basis of anisotropic tensors
Phi = np.array([np.concatenate([Bof(A).ravel(), Hof(A).ravel()]) for A in aniso]).T   # 18 x 19
uu, ss, vv = np.linalg.svd(Phi)
rank = int(np.sum(ss > 1e-9))
harm = np.tensordot(vv[rank:], aniso, axes=1)         # kernel: harmonic degree-four tensors
assert rank == 10 and harm.shape[0] == 9, (rank, harm.shape)
Phi_pinv = np.linalg.pinv(Phi)

def rand_dev(rng):
    A = rng.normal(size=(3, 3)); A = A + A.T; A -= np.trace(A) / 3 * np.eye(3)
    return A

def build(rng, Bmat, Hmat, target_norm2):
    """Anisotropic P with the given B, H and squared norm target_norm2 (None if impossible)."""
    c = Phi_pinv @ np.concatenate([Bmat.ravel(), Hmat.ravel()])
    Plow = np.tensordot(c, aniso, axes=1)
    assert np.abs(Bof(Plow) - Bmat).max() < 1e-9 and np.abs(Hof(Plow) - Hmat).max() < 1e-9
    rest = target_norm2 - np.sum(Plow * Plow)
    if rest < 0:
        return None
    h = np.tensordot(rng.normal(size=9), harm, axes=1); h /= np.linalg.norm(h)
    return Plow + np.sqrt(rest) * h

def job(args):
    label, corner, PK, scale = args
    L = np.eye(6) + scale * PK
    if np.linalg.eigvalsh(L).min() < 0.3:
        return label, None, None
    C = L if corner == 'V' else np.linalg.inv(L)
    aV, aR, bV, bR = hill(C)
    a, b = (aV, bV) if corner == 'V' else (aR, bR)
    v = Joint(C).value(a, b, tmax=1e11, mu=10.0)[0]
    return label, v, aV - aR

if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    jobs = []
    for trial in range(3):
        # Reuss: B:H = 0
        B = rand_dev(rng); H = rand_dev(rng); H -= np.sum(B * H) / np.sum(B * B) * B
        H *= 0.6 * np.linalg.norm(B) / np.linalg.norm(H)
        t = 2 * np.sum(B * B) + np.sum(H * H)
        for fac, lab in ((1.0, "criterion holds"), (0.9, "||P||^2 10% low"), (1.1, "||P||^2 10% high")):
            P = build(rng, B, H, fac * t)
            if P is not None:
                jobs.append((f"Reuss #{trial} {lab}", 'R', P, 0.12 / np.linalg.norm(P, 2)))
        H2 = H + 0.3 * np.linalg.norm(H) * B / np.linalg.norm(B)        # B:H != 0, norm condition restored
        P = build(rng, B, H2, 2 * np.sum(B * B) + np.sum(H2 * H2))
        if P is not None:
            jobs.append((f"Reuss #{trial} B:H != 0, norm equality kept", 'R', P, 0.12 / np.linalg.norm(P, 2)))
        # Voigt: H = 0
        B = rand_dev(rng); Z = np.zeros((3, 3))
        for fac, lab in ((1.3, "H=0, ||P||^2 = 1.3||B||^2 (holds)"), (1.0, "H=0, ||P||^2 = ||B||^2 (boundary)"), (0.9, "H=0, ||P||^2 = 0.9||B||^2 (fails)")):
            P = build(rng, B, Z, fac * np.sum(B * B))
            if P is not None:
                jobs.append((f"Voigt #{trial} {lab}", 'V', P, 0.12 / np.linalg.norm(P, 2)))
        Hs = 0.15 * rand_dev(rng) * np.linalg.norm(B)
        P = build(rng, B, Hs, 3.0 * np.sum(B * B))
        if P is not None:
            jobs.append((f"Voigt #{trial} H != 0, ||P||^2 = 3||B||^2", 'V', P, 0.12 / np.linalg.norm(P, 2)))
    with Pool(12) as p:
        for label, v, w in p.map(job, jobs, chunksize=1):
            if v is None:
                print(f"{label}: skipped (not positive enough)")
            else:
                print(f"{label:55s} bulk width {w:.2e}  v = {v:+.3e} -> {'not excluded' if v < 1e-9 else 'EXCLUDED'}")
