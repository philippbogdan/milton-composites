"""Exact (integer) rotation-invariant quadratic forms on tensors X_{ij,kl} (strain x deviatoric load),
in rational coordinates, for exact verification of second-moment certificates.

Coordinates: X = sum_{s,p} x[s,p] b_s (x) L_p with
  b_s : 11, 22, 33, 23+32, 13+31, 12+21          (strain basis, raw components)
  L_p : 11-33, 22-33, 23+32, 13+31, 12+21        (deviatoric load basis)
Invariant forms: all complete contractions of X (x) X by Kronecker deltas (105 pairings of 8 slots).
"""
import itertools
import numpy as np

def strain_basis():
    b = np.zeros((6, 3, 3), dtype=np.int64)
    b[0, 0, 0] = 1; b[1, 1, 1] = 1; b[2, 2, 2] = 1
    b[3, 1, 2] = b[3, 2, 1] = 1; b[4, 0, 2] = b[4, 2, 0] = 1; b[5, 0, 1] = b[5, 1, 0] = 1
    return b

def load_basis():
    L = np.zeros((5, 3, 3), dtype=np.int64)
    L[0, 0, 0] = 1; L[0, 2, 2] = -1
    L[1, 1, 1] = 1; L[1, 2, 2] = -1
    L[2, 1, 2] = L[2, 2, 1] = 1; L[3, 0, 2] = L[3, 2, 0] = 1; L[4, 0, 1] = L[4, 1, 0] = 1
    return L

def pairings(items):
    if not items:
        yield []
        return
    a = items[0]
    for i in range(1, len(items)):
        b = items[i]
        rest = items[1:i] + items[i + 1:]
        for p in pairings(rest):
            yield [(a, b)] + p

def basis_tensors():
    """E[(s,p)] = b_s (x) L_p as integer arrays (30,3,3,3,3)."""
    b = strain_basis(); L = load_basis()
    return np.einsum('sij,pkl->spijkl', b, L).reshape(30, 3, 3, 3, 3)

def form_matrix(pairing, E=None):
    """Symmetric integer 30x30 matrix of the invariant bilinear form given by a pairing of the
    8 index slots (0..3 of the first X, 4..7 of the second)."""
    if E is None:
        E = basis_tensors()
    letters = [None] * 8
    for c, (a, b_) in enumerate(pairing):
        letters[a] = letters[b_] = 'abcd'[c]
    sub = 'x' + ''.join(letters[:4]) + ',y' + ''.join(letters[4:]) + '->xy'
    M = np.einsum(sub, E, E)
    return M + M.T          # symmetrised (factor 2 irrelevant)

def independent_forms():
    """A maximal independent list of pairing forms (integer matrices) and their pairings."""
    E = basis_tensors()
    mats = []; pairs = []; rows = []
    for p in pairings(list(range(8))):
        M = form_matrix(p, E)
        if not M.any():
            continue
        v = M.reshape(-1).astype(float)
        trial = rows + [v]
        if np.linalg.matrix_rank(np.array(trial), tol=1e-8) == len(trial):
            rows.append(v); mats.append(M); pairs.append(p)
    return mats, pairs

def gram_load():
    L = load_basis()
    return np.einsum('pij,qij->pq', L, L)

def mean_D():
    """Coordinates (as Fractions) of the identity map D on deviatoric loads: sum_{pq} Ginv_pq L_p (x) L_q."""
    from fractions import Fraction
    G = gram_load()
    import sympy
    Gi = sympy.Matrix(G.tolist()).inv()
    coef = np.zeros((5, 6), dtype=object)       # L_p in strain basis b_s
    coef[0, 0] = 1; coef[0, 2] = -1; coef[1, 1] = 1; coef[1, 2] = -1; coef[2, 3] = 1; coef[3, 4] = 1; coef[4, 5] = 1
    x = [[Fraction(0)] * 5 for _ in range(6)]
    for s in range(6):
        for q in range(5):
            x[s][q] = sum(Fraction(int(coef[p, s])) * Fraction(int(Gi[p, q].p), int(Gi[p, q].q)) for p in range(5))
    return [x[s][q] for s in range(6) for q in range(5)]

WAVE_ROWS = [2, 3, 4]        # strain components 33, 23, 13 : n(.)v for n = e3

if __name__ == "__main__":
    mats, pairs = independent_forms()
    print("independent invariant forms on V x V_D:", len(mats))
    for p in pairs:
        print(p)
