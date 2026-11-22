"""Independent numerical check of the n=2 claims on random hierarchical laminates.

For random finite laminate trees of L0=diag(1,M,M,1), L1=L0+t*U S U^T (random M,t):
  * effective tensor C from the recursive layer formula (exact linear algebra on 4x4 tensors),
  * moments mu(p), mu(r), K(p,r) from the tree projections D_I,
  * check  H = t s S - t^2 diag(mu(r),mu(p)) + t^3 K S + E,  ||E|| <= t^4/(1-t),   [eq. (6)]
  * check  C - L0 = U H U^T exactly,
  * check  Psi = 9+27s+175mu(p)+5175mu(r)+7500K(p,r) >= 1/225.
"""
import sys
import numpy as np

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
U = np.zeros((4, 2)); U[0, 0] = 1; U[3, 1] = 1
S = np.array([[0., 1.], [1., 0.]])


def Nmat(n):
    N = np.zeros((4, 2))
    N[0, 0], N[1, 0], N[2, 1], N[3, 1] = n[0], n[1], n[0], n[1]
    return N


def lam(C1, C2, w, n):
    N = Nmat(n)
    Ct = (1 - w) * C1 + w * C2
    D = C1 - C2
    return w * C1 + (1 - w) * C2 - w * (1 - w) * D @ N @ np.linalg.solve(N.T @ Ct @ N, N.T @ D)


def random_tree(depth):
    if depth == 0 or rng.random() < 0.15:
        return ('leaf', int(rng.integers(2)))
    th = rng.uniform(0, np.pi)
    if rng.random() < 0.2:
        th = rng.choice([0.0, np.pi / 2])  # exercise the axis directions too
    return ('node', np.array([np.cos(th), np.sin(th)]), rng.uniform(0.05, 0.95),
            random_tree(depth - 1), random_tree(depth - 1))


def tensor(tree, L):
    if tree[0] == 'leaf':
        return L[tree[1]]
    _, n, w, a, b = tree
    return lam(tensor(a, L), tensor(b, L), w, n)


def leaves(tree, weight=1.0, path=()):
    """yield (weight, phase, path) with path = tuple of (node_id, side)"""
    if tree[0] == 'leaf':
        yield weight, tree[1], path
        return
    _, n, w, a, b = tree
    nid = id(tree)
    yield from leaves(a, weight * w, path + ((nid, 0),))
    yield from leaves(b, weight * (1 - w), path + ((nid, 1),))


def nodes(tree):
    if tree[0] == 'leaf':
        return
    yield tree
    yield from nodes(tree[3]); yield from nodes(tree[4])


def moments(tree, sym_p, sym_r):
    lv = list(leaves(tree))
    wts = np.array([l[0] for l in lv]); chi = np.array([float(l[1]) for l in lv])
    s = wts @ chi
    Tp = np.zeros(len(lv)); Tr = np.zeros(len(lv)); mup = mur = 0.0
    for nd in nodes(tree):
        nid = id(nd)
        ina = np.array([(nid, 0) in l[2] for l in lv]); inb = np.array([(nid, 1) in l[2] for l in lv])
        wa, wb = wts[ina].sum(), wts[inb].sum()
        ma, mb = (wts[ina] @ chi[ina]) / wa, (wts[inb] @ chi[inb]) / wb
        m = (wa * ma + wb * mb) / (wa + wb)
        D = np.where(ina, ma - m, 0.0) + np.where(inb, mb - m, 0.0)
        mI = wts @ D**2
        pp, rr = sym_p(nd[1]), sym_r(nd[1])
        Tp += pp * D; Tr += rr * D; mup += pp * mI; mur += rr * mI
    K = wts @ (chi * Tp * Tr)
    return s, mup, mur, K


worst_E = 0.0; min_psi = np.inf; worst_struct = 0.0; ntree = 0
for it in range(4000):
    M = 10 ** rng.uniform(0, 6); t = rng.uniform(0.01, 0.6)
    L0 = np.diag([1., M, M, 1.]); L1 = L0 + t * U @ S @ U.T
    tree = random_tree(int(rng.integers(1, 8)))
    if tree[0] == 'leaf':
        continue
    ntree += 1
    C = tensor(tree, (L0, L1))
    H = U.T @ (C - L0) @ U
    worst_struct = max(worst_struct, np.abs(C - L0 - U @ H @ U.T).max() / M)
    p = lambda n: n[0]**2 / (n[0]**2 + M * n[1]**2)
    r = lambda n: n[1]**2 / (M * n[0]**2 + n[1]**2)
    s, mup, mur, K = moments(tree, p, r)
    E = H - (t * s * S - t**2 * np.diag([mur, mup]) + t**3 * K * S)
    ratio = np.linalg.norm(E, 2) / (t**4 / (1 - t))
    worst_E = max(worst_E, ratio)
    psi = 9 + 27 * s + 175 * mup + 5175 * mur + 7500 * K
    min_psi = min(min_psi, psi)
print(f"trees tested: {ntree}")
print(f"max ||E|| / (t^4/(1-t))   = {worst_E:.4f}   (claim: <= 1)")
print(f"max |C-L0-U H U^T| / M     = {worst_struct:.2e} (claim: 0)")
print(f"min Psi over random trees  = {min_psi:.4f}   (claim: >= 1/225 = {1/225:.5f})")
assert worst_E <= 1 + 1e-6 and min_psi >= 1 / 225
