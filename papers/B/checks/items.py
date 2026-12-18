"""Every identity and every constant printed in paper.tex, one function each, in the order of the paper.

Each function returns (ok, numbers) and is registered with @item("NN"). TABLE.md has one row per item.
Kinds of check used below:
  exact symbolic  sympy identities and inequalities in free symbols,
  exact rational  gmpy2 rationals (and Gaussian rationals for complex h) on random trees with exact
                  unit normals (rational points of the sphere), so no rounding at any contrast,
  numerical       floats or mpmath on N random cases, the worst deviation or margin reported.
Every random choice comes from random.Random("20261217:<ID>"), so each run repeats exactly.
"""

import itertools
import json
import math
import os
import random

import mpmath as mp
import numpy as np
import sympy as sp
from gmpy2 import mpq

from lam import (QI, Dual, Struct, K_lam, laminate, reading, score_B, tree_B, three_layer, fix_fraction,
                 rational_unit, random_tree, float_unit, fields_np, gamma_np, volume_fraction, tree_size,
                 node_law, law_mean, mix, stop_laminate, solve,
                 eye, zeros, madd, msub, msc, mm, tr, tp, mv, dot, outer, frob2, e2, det, inv)

SEED = 20261217
HERE = os.path.dirname(os.path.abspath(__file__))
ITEMS = []
R = sp.Rational


def item(ident):
    def deco(fn):
        ITEMS.append((ident, fn))
        return fn
    return deco


def rng_for(ident):
    return random.Random(f"{SEED}:{ident}")


def g(x, d=3):
    return f"{float(x):.{d}g}"


def mequal(A, B):
    return all(A[i][j] == B[i][j] for i in range(3) for j in range(3))


def is_zero_m(A):
    return all(A[i][j] == 0 for i in range(3) for j in range(3))


def I3(one):
    return eye(one * 0 + 1)


def mpf(q):
    """An exact rational (or int) as an mpmath number."""
    q = mpq(q)
    return mp.mpf(q.numerator) / q.denominator


def fro(A):
    """Frobenius norm of a 3x3 list matrix of rationals, as an mpmath number."""
    return mp.sqrt(mpf(frob2(A)))


def sym_psd(A):
    """A symmetric 3x3 rational matrix is positive semidefinite: all principal minors are >= 0."""
    m1 = all(A[i][i] >= 0 for i in range(3))
    m2 = all(A[i][i] * A[j][j] - A[i][j] * A[j][i] >= 0 for i in range(3) for j in range(i + 1, 3))
    return m1 and m2 and det(A) >= 0


def e2s(A):
    """e2 of a sympy matrix: ((tr A)^2 - tr(A^2))/2."""
    return ((A.trace()) ** 2 - (A * A).trace()) / 2


def fros(A):
    return sum(x ** 2 for x in A)


def e2n(A):
    """e2 of a stack of numpy matrices (..., 3, 3)."""
    t = np.trace(A, axis1=-2, axis2=-1)
    return (t ** 2 - np.trace(A @ A, axis1=-2, axis2=-1)) / 2


def cofn(A):
    """Cofactor matrices of a stack of numpy 3x3 matrices."""
    C = np.empty_like(A)
    for i in range(3):
        for j in range(3):
            r = [k for k in range(3) if k != i]
            c = [k for k in range(3) if k != j]
            C[..., i, j] = (-1) ** (i + j) * (A[..., r[0], c[0]] * A[..., r[1], c[1]] - A[..., r[0], c[1]] * A[..., r[1], c[0]])
    return C


# --------------------------------------------------------------------------- random inputs

def h_real(rng):
    """Real h > -1, from just above -1 to the contrast 2e4."""
    return rng.choice([mpq(-rng.randint(1, 99), 100), mpq(rng.randint(1, 200), rng.randint(1, 20)),
                       mpq(100), mpq(1000), mpq(10000), mpq(20000)])


def h_complex(rng):
    """Complex h with 1 + h off the closed negative real axis, some of them very close to it."""
    if rng.random() < 0.3:
        return QI(mpq(-rng.randint(101, 3000), 100), mpq(rng.choice((1, -1)), 1000))
    return QI(mpq(rng.randint(-200, 20000), rng.randint(1, 10)),
              mpq(rng.choice((1, -1)) * rng.randint(1, 20000), rng.randint(1, 10)))


def exact_trees(rng, n, depth=4):
    """Random exact trees of depth 2 to depth (some forks end early), both phases present."""
    return [random_tree(rng, rng.randint(2, depth), exact=True, leaf_prob=0.2) for _ in range(n)]


def sizes(trees):
    s = [tree_size(T) for T in trees]
    return f"{len(s)} trees with {min(s)} to {max(s)} leaves"


def float_trees(rng, n, dmin=5, dmax=8):
    return [random_tree(rng, rng.randint(dmin, dmax), exact=False, leaf_prob=0.25) for _ in range(n)]


def chiI(S):
    one = S.leaves[0][0] * 0 + 1
    return [I3(one) if c == 1 else zeros(one) for _, c in S.leaves]


T_GRID = [mpq(7, 20), mpq(9, 25), mpq(2, 5), mpq(9, 20), mpq(12, 25)]    # values of t in (1/3, 1/2)


def Lq(t):
    return (3 * t - 1) * (1 - 2 * t)


def small_b_trees(rng, n, depths=(2, 4)):
    """Random exact trees with sigma fraction exactly 1 - b, b in {1/100, 1/1000, 1/10000}: a random tree,
    then one pure-phase layer that fixes the fraction."""
    out = []
    for _ in range(n):
        b = rng.choice([mpq(1, 100), mpq(1, 1000), mpq(1, 10000)])
        T = random_tree(rng, rng.randint(*depths), exact=True)
        out.append((fix_fraction(T, b, rational_unit(rng)), b))
    return out


def state_tree(U, b, t):
    """The three-layer laminate of Section 5.1 for P = I - U, U a 0/1 diagonal (so G = I)."""
    return three_layer([mpq(1 - U[0]), mpq(1 - U[1]), mpq(1 - U[2])], b, t)


def c7_tree(case, b, t):
    """Laminates of the states of Section 5.1 with psi = 0 (G = I).
    'i': U in {0, diag(1,0,0)} with weights 1 - Q, Q, normal e3, so H = 0 and beta = L.
    'ii': U in {diag(1,1,0), diag(1,0,1), diag(0,1,1), 0} with weights q, q, q, 1 - 3q, q = Q/6, so
    H = 3q and beta = L + 6 t^2 q."""
    e1, e2_, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    Q = 3 - 1 / t
    Z = state_tree((0, 0, 0), b, t)
    if case == "i":
        return (e3, Q, state_tree((1, 0, 0), b, t), Z)
    q = Q / 6
    A, Bs, Cs = state_tree((1, 1, 0), b, t), state_tree((1, 0, 1), b, t), state_tree((0, 1, 1), b, t)
    half = mpq(1, 2)
    left = (e3, 2 * q, A, Z)          # A and Z differ by diag(1,1,0): normal e3
    gB = (e2_, 4 * q, Bs, Z)          # diag(1,0,1): normal e2
    gC = (e1, 4 * q, Cs, Z)           # diag(0,1,1): normal e1
    right = (e3, half, gB, gC)        # means (v,0,v) and (0,v,v): normal e3
    return (e1, half, left, right)    # means (2q,2q,0) and (2q,2q,4q): normal e1


def tree_from_json(J):
    if not isinstance(J, dict):
        return J
    return (tuple(mpq(v) for v in J["n"]), mpq(J["share"]), tree_from_json(J["first"]), tree_from_json(J["second"]))


def normals_of(T):
    if not isinstance(T, tuple):
        return []
    return [T[0]] + normals_of(T[2]) + normals_of(T[3])


def witnesses():
    with open(os.path.join(HERE, "witnesses.json")) as fh:
        return [(tree_from_json(w["tree"]), mpq(w["b"]), mpq(w["t"]), w) for w in json.load(fh)]


def low_B_trees():
    """Trees of fraction 1 - b with B close to L: the laminates of item 43 and the small witnesses."""
    out = [(c7_tree("i", bq, tq), bq, tq) for bq in (mpq(1, 100), mpq(1, 1000)) for tq in (mpq(9, 25), mpq(9, 20))]
    out += [(c7_tree("ii", mpq(1, 100), mpq(2, 5)), mpq(1, 100), mpq(2, 5))]
    out += [(T, bq, tq) for T, bq, tq, _ in witnesses() if tree_size(T) <= 12]
    return out


def sigma_block(S):
    """T = chi Gamma chi restricted to the sigma leaves, as a dense matrix, with the index map."""
    G = S.gamma_matrix()
    sig = [i for i, (_, c) in enumerate(S.leaves) if c == 1]
    rows = [3 * i + a for i in sig for a in range(3)]
    return [[G[r][s] for s in rows] for r in rows], sig


def resolve(Tm, cc, Z):
    """(I + cc T)^{-1} applied to a field Z on the sigma leaves (list of 3x3)."""
    n = 3 * len(Z)
    one = cc * 0 + 1
    A = [[(one if r == s else one * 0) + cc * Tm[r][s] for s in range(n)] for r in range(n)]
    Rr = [[Z[r // 3][r % 3][c] * one for c in range(3)] for r in range(n)]
    X = solve(A, Rr, True)
    return [[[X[3 * k + a][c] for c in range(3)] for a in range(3)] for k in range(len(Z))]


def apply_T(Tm, Z):
    """T applied to a field on the sigma leaves (list of 3x3)."""
    n = len(Z)
    return [[[sum(Tm[3 * k + a][3 * l + bb] * Z[l][bb][c] for l in range(n) for bb in range(3)) for c in range(3)]
             for a in range(3)] for k in range(n)]


def spectral_gamma(T, dps=40):
    """Atoms (x_k, gamma_k) of gamma, the spectral measure of T/b at chi I/sqrt 3, b = 1 - f, by an mpmath
    eigendecomposition of T symmetrised in the weighted inner product."""
    S = Struct(T, mpq(1))
    with mp.workdps(dps):
        G = S.gamma_matrix()
        sig = [i for i, (_, c) in enumerate(S.leaves) if c == 1]
        rows = [3 * i + a for i in sig for a in range(3)]
        dw = [mpf(S.leaves[r // 3][0]) for r in rows]
        n = len(rows)
        A = mp.matrix(n, n)
        for a in range(n):
            for c in range(n):
                A[a, c] = mp.sqrt(dw[a]) * mpf(G[rows[a]][rows[c]]) / mp.sqrt(dw[c])
        A = (A + A.T) / 2
        E, Qm = mp.eigsy(A)
        f = mpf(S.f)
        bb = 1 - f
        xs, ws = [], []
        for k in range(n):
            wk = mp.mpf(0)
            for c in range(3):
                wk += mp.fsum(Qm[a, k] * mp.sqrt(dw[a]) for a in range(c, n, 3)) ** 2
            xs.append(E[k] / bb)
            ws.append(wk / (3 * f))
        return xs, ws


class Fields:
    """Exact fields of a tree of sigma fraction 1 - b at the contrast 1 + 1/b, in the notation of Section 4:
    E = E_{1/b}, W = Gamma(chi I), Y = (1+t)E - I, X = I/3 - W/b, D = -Gamma(chi Y)/b,
    J = (b + chi)E/(1 + b), Lambda = E^T J, q = 1 + tr Lambda, V = chi W/b."""

    def __init__(self, T, b, t):
        self.T, self.b, self.t = T, b, t
        S = self.S = Struct(T, mpq(1))
        one = mpq(1)
        self.f = S.f
        self.a = t - mpq(1, 3)
        self.chi = [mpq(c) for _, c in S.leaves]
        self.wt = [w for w, _ in S.leaves]
        self.E = S.fields(1 / b)
        self.W = S.gamma(chiI(S))
        self.Y = [msub(msc(1 + t, Ei), eye(one)) for Ei in self.E]
        self.X = [msub(msc(mpq(1, 3), eye(one)), msc(1 / b, Wi)) for Wi in self.W]
        self.D = [msub(msub(Yi, msc(self.a, eye(one))), Xi) for Yi, Xi in zip(self.Y, self.X)]
        self.J = [msc((b + c) / (1 + b), Ei) for c, Ei in zip(self.chi, self.E)]
        self.Lam = [mm(tp(Ei), Ji) for Ei, Ji in zip(self.E, self.J)]
        self.q = [1 + tr(Li) for Li in self.Lam]
        self.V = [msc(c / b, Wi) for c, Wi in zip(self.chi, self.W)]
        self.B = tree_B(T, b, t)

    def mean_chi(self, vals):
        """<.>_chi: the mean over the sigma phase."""
        return sum(w * v for w, v, c in zip(self.wt, vals, self.chi) if c == 1) / self.f

    def mean(self, vals):
        return sum(w * v for w, v in zip(self.wt, vals))


# =========================================================================== Section 1

def signed_perms():
    out = []
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            out.append(sp.Matrix(3, 3, lambda i, j: sg[i] if p[i] == j else 0))
    return out


@item("01")
def item_01():
    """Cubic cells: there are 48 signed permutations, and a matrix K with g K g^T = K for all of them is (tr K/3) I."""
    Gs = signed_perms()
    ok = len(Gs) == 48 and len({tuple(M) for M in Gs}) == 48
    ok &= all(M * M.T == sp.eye(3) for M in Gs)
    k = sp.symbols("k0:9")
    K = sp.Matrix(3, 3, k)
    eqs = [x for M in Gs for x in (M * K * M.T - K)]
    sol = sp.solve(eqs, k, dict=True)
    Ks = K.subs(sol[0])
    ok &= len(sol) == 1 and sp.simplify(Ks - Ks.trace() / 3 * sp.eye(3)) == sp.zeros(3)
    return ok, "exact symbolic: 48 distinct orthogonal matrices, the commutant of the group is the multiples of I"


@item("02")
def item_02():
    """(1.1): M_c is M(c/b) of (2.5) with f = 1 - b, B_t is affine in the two conductivities, and
    L(t) = (3t-1)(1-2t) > 0 exactly on (1/3, 1/2)."""
    b, c, s, s1, s2, t = sp.symbols("b c s s1 s2 t", positive=True)
    f = 1 - b
    Mc = b * (s - 1) / (c * (1 - b))
    h = c / b
    ok = sp.simplify(Mc - (s - 1) / (f * h)) == 0
    M1, M2 = Mc.subs({s: s1, c: 1}), Mc.subs({s: s2, c: 2})
    B = (1 - 6 * (1 + t) ** 2 * (1 - M1) + R(3, 2) * (1 + 2 * t) ** 2 * (1 - M2)) / b
    ok &= all(sp.simplify(sp.diff(B, u, v)) == 0 for u in (s1, s2) for v in (s1, s2))
    tt = sp.symbols("tt", real=True)
    L = (3 * tt - 1) * (1 - 2 * tt)
    ok &= sorted(sp.solve(L, tt)) == [R(1, 3), R(1, 2)] and sp.Poly(L, tt).LC() == -6
    ok &= L.subs(tt, R(5, 12)) == R(1, 24) and sp.diff(L, tt).subs(tt, R(5, 12)) == 0
    return ok, "exact symbolic: M_c = (sigma_*(1+h)-1)/(f h) at h = c/b, d^2 B_t = 0 in the two conductivities, L has roots 1/3, 1/2 and leading coefficient -6, max L = 1/24 at t = 5/12"


@item("03")
def item_03():
    """Figure 2: diag(g1, g2, 0) turns the unit square of e1, e2 over to signed area g1 g2 < 0 (the 2x2 determinant,
    also e2 of the matrix), drawn for g1 = -3/4, g2 = 1, signed area -3/4."""
    g1, g2 = sp.symbols("g1 g2", real=True)
    U = sp.diag(g1, g2, 0)
    ok = sp.expand(e2s(U) - g1 * g2) == 0 and U[:2, :2].det() == g1 * g2
    v = e2s(sp.diag(R(-3, 4), 1, 0))
    ok &= v == R(-3, 4) and v < 0
    return ok, "exact symbolic"


# =========================================================================== Section 2

def field_from_jumps(S, rng):
    """A random rational matrix field of mean zero whose child means differ by n_v l^T at every fork:
    built down the tree from the root mean 0."""
    one = mpq(1)
    out = [None] * S.N

    def down(k, M):
        nd = S.nodes[k]
        if nd["kids"] is None:
            out[nd["leaves"][0]] = M
            return
        l = [mpq(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(3)]
        th, n = nd["th"], nd["n"]
        down(nd["kids"][0], madd(M, msc(1 - th, outer(n, l))))
        down(nd["kids"][1], msub(M, msc(th, outer(n, l))))

    down(0, zeros(one))
    return out


def fft_gamma_uI(u):
    """Gamma(u I) on a periodic grid: the Fourier multiplier k k^T/|k|^2 applied to u (k != 0)."""
    n = u.shape[0]
    k = np.fft.fftfreq(n, 1.0 / n)
    K = np.stack(np.meshgrid(k, k, k, indexing="ij"))
    k2 = (K ** 2).sum(0)
    k2[0, 0, 0] = 1.0
    uh = np.fft.fftn(u)
    uh[0, 0, 0] = 0.0
    out = np.empty((3, 3) + u.shape)
    for a in range(3):
        for c in range(3):
            out[a, c] = np.real(np.fft.ifftn(K[a] * K[c] / k2 * uh))
    return out


def trig_field(rng, n, kmax=3, nterms=12):
    """A random real trigonometric polynomial on the grid of side n."""
    x = np.arange(n) / n
    X = np.stack(np.meshgrid(x, x, x, indexing="ij"))
    u = np.zeros((n, n, n))
    for _ in range(nterms):
        kv = [rng.randint(-kmax, kmax) for _ in range(3)]
        u += rng.uniform(-1, 1) * np.cos(2 * np.pi * (kv[0] * X[0] + kv[1] * X[1] + kv[2] * X[2]) + rng.uniform(0, 6.3))
    return u


@item("04")
def item_04():
    """Section 2: the phi_v with 1 are an orthonormal basis, G = span{phi_v n_v} is the set of fields of mean zero
    whose child means differ by n_v l^T, and (2.1): Gamma(uI) = sum_v <phi_v u> phi_v n_v (x) n_v is symmetric
    with trace u - <u>, in the laminate and in the cell."""
    rng = rng_for("04")
    ok = True
    trees = exact_trees(rng, 40, 5)
    for T in trees:
        S = Struct(T, mpq(1))
        ok &= len(S.forks) == S.N - 1
        W = [w for w, _ in S.leaves]
        ps = [S.psi(k) for k in S.forks]
        for a, (va, na) in enumerate(ps):
            ok &= sum(W[i] * p for i, p in va.items()) == 0
            for vb, _ in ps[a + 1:]:
                ok &= sum(W[i] * p * vb[i] for i, p in va.items() if i in vb) == 0
        Gm = S.gamma_matrix()
        n3 = 3 * S.N
        if S.N <= 10:
            G2 = [[sum(Gm[i][k] * Gm[k][j] for k in range(n3)) for j in range(n3)] for i in range(n3)]
            ok &= all(G2[i][j] == Gm[i][j] for i in range(n3) for j in range(n3))
            ok &= all(W[i // 3] * Gm[i][j] == W[j // 3] * Gm[j][i] for i in range(n3) for j in range(n3))
        F = field_from_jumps(S, rng)
        ok &= all(mequal(a, c) for a, c in zip(S.gamma(F), F))
        Fr = [[[mpq(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)] for _ in range(3)] for _ in range(S.N)]
        GF = S.gamma(Fr)
        ok &= is_zero_m(S.mean(GF, 0))
        for k in S.forks:
            k1, k2 = S.nodes[k]["kids"]
            n = S.nodes[k]["n"]
            dlt = msub(S.mean(GF, k1), S.mean(GF, k2))
            Pn = msub(eye(mpq(1)), outer(n, n))
            ok &= is_zero_m(mm(Pn, dlt))
        u = [mpq(rng.randint(-20, 20), rng.randint(1, 7)) for _ in range(S.N)]
        ubar = sum(w * x for w, x in zip(W, u))
        Gu = S.gamma([msc(x, eye(mpq(1))) for x in u])
        ok &= all(mequal(A, tp(A)) and tr(A) == x - ubar for A, x in zip(Gu, u))
        expl = [zeros(mpq(1)) for _ in range(S.N)]
        resid = [x - ubar for x in u]
        for k, (va, na) in zip(S.forks, ps):
            cf = sum(W[i] * p * u[i] for i, p in va.items()) / na
            n = S.nodes[k]["n"]
            for i, p in va.items():
                expl[i] = madd(expl[i], msc(cf * p, outer(n, n)))
                resid[i] -= cf * p
        ok &= all(mequal(a, c) for a, c in zip(Gu, expl)) and all(r == 0 for r in resid)
    nr = np.random.default_rng(SEED)
    worst = 0.0
    for _ in range(4):
        u = trig_field(rng, 16)
        Gu = fft_gamma_uI(u)
        worst = max(worst, np.abs(Gu - Gu.transpose(1, 0, 2, 3, 4)).max(),
                    np.abs(Gu[0, 0] + Gu[1, 1] + Gu[2, 2] - (u - u.mean())).max())
    ok &= worst < 1e-12
    return ok, (f"exact rational on {sizes(trees)}: orthonormality, Gamma^2 = Gamma, self-adjoint, Gamma F = F for "
                f"fields built from the jumps, Gamma(uI) by the formula, symmetric, trace u - <u>. Cell: FFT on 16^3, "
                f"4 random trigonometric u, worst deviation {g(worst)}")


@item("05")
def item_05():
    """Lemma 4: (2.2) in both forms, the current is solenoidal, K = <(1+h chi)E> = I + h<chi E> is symmetric,
    (2.3) for complex v, the minimum principle for sigma > 0, Gamma chi Gamma between 0 and 1."""
    rng = rng_for("05")
    ok, n = True, 0
    trees = exact_trees(rng, 30, 3)
    for T in trees:
        S = Struct(T, mpq(1))
        Gm = S.gamma_matrix()
        n3 = 3 * S.N
        chi = [mpq(c) for _, c in S.leaves]
        Wf = S.gamma(chiI(S))
        for h in (h_real(rng), h_complex(rng)):
            one = h * 0 + 1
            E = S.fields(h)
            # (2.2) second form: g solves (1 + h Gamma chi Gamma) g = -h W
            GcG = [[sum(Gm[i][k] * chi[k // 3] * Gm[k][j] for k in range(n3)) for j in range(n3)] for i in range(n3)]
            A = [[(one if i == j else one * 0) + h * GcG[i][j] for j in range(n3)] for i in range(n3)]
            Rr = [[-h * Wf[r // 3][r % 3][c] for c in range(3)] for r in range(n3)]
            gsol = solve(A, Rr, True)
            ok &= all(E[i][a][c] == (1 if a == c else 0) + gsol[3 * i + a][c] for i in range(S.N) for a in range(3) for c in range(3))
            cur = [msc(1 + h * c, Ei) for c, Ei in zip(chi, E)]
            ok &= all(is_zero_m(Gc) for Gc in S.gamma(cur))
            K1 = S.mean(cur, 0)
            K2 = madd(I3(one), msc(h, S.mean([msc(c, Ei) for c, Ei in zip(chi, E)], 0)))
            ok &= mequal(K1, K2) and mequal(K1, tp(K1)) and mequal(K1, K_lam(T, 1 + h))
            # (2.3) with a complex v
            v = [QI(mpq(rng.randint(-5, 5)), mpq(rng.randint(-5, 5))) for _ in range(3)]
            vb = [x.conj() for x in v]
            lhs = dot(vb, mv(K1, v))
            sigma = 1 + h
            rhs = 0
            for (w, c), Ei in zip(S.leaves, E):
                ev = mv(Ei, v)
                e2v = sum((x * (x.conj() if isinstance(x, QI) else x) for x in ev), QI(0))
                rhs = rhs + w * (sigma if c == 1 else 1) * e2v
            ok &= lhs == rhs
            if not isinstance(h, QI) and h > -1:
                vr = [mpq(rng.randint(-5, 5)) for _ in range(3)]
                ener = lambda F: sum(w * (sigma if c == 1 else 1) * dot(mv(Fi, vr), mv(Fi, vr)) for (w, c), Fi in zip(S.leaves, F))
                kv = dot(vr, mv(K1, vr))
                ok &= kv == ener(E)
                for _ in range(3):
                    Gr = S.gamma([[[mpq(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)] for _ in range(3)] for _ in range(S.N)])
                    ok &= kv <= ener([madd(Ei, Gi) for Ei, Gi in zip(E, Gr)])
            n += 1
    lo, hi = 0.0, 0.0
    for T in float_trees(rng, 20, 3, 6):
        S = Struct(T, 1.0)
        G = gamma_np(S)
        w = np.repeat(np.array([l[0] for l in S.leaves]), 3)
        chi = np.repeat(np.array([1.0 if c == 1 else 0.0 for _, c in S.leaves]), 3)
        Gs = np.sqrt(w)[:, None] * G / np.sqrt(w)[None, :]
        Op = Gs @ np.diag(chi) @ Gs
        ev = np.linalg.eigvalsh((Op + Op.T) / 2)
        lo, hi = min(lo, ev.min()), max(hi, ev.max())
    ok &= lo > -1e-10 and hi < 1 + 1e-10
    return ok, (f"exact on {n} (tree, h) cases, {sizes(trees)}, half with complex h: both forms of (2.2), solenoidal current, "
                f"K symmetric and equal to the lamination formula, (2.3) with complex v, minimum principle against 3 random "
                f"trial fields per real case. Spectrum of Gamma chi Gamma on 20 float trees in [{g(lo)}, 1 + {g(hi - 1)}]")


@item("06")
def item_06():
    """Lemma 5: at the root of every subtree, the child means of E are F_1 = I + (1-theta) n z^T and
    F_2 = I - theta n z^T, (i) E = E^(i) F_i on the leaves of L_i, (ii) K = theta K_1 F_1 + (1-theta) K_2 F_2 and
    n^T K_1 F_1 = n^T K_2 F_2 = n^T K, (iii) n.K_i n != 0 and det F_i = (n.Kn)/(n.K_i n) = 1 + (n.z)(1-theta) or 1 - theta (n.z)."""
    rng = rng_for("06")
    ok, n = True, 0
    trees = exact_trees(rng, 30, 4)
    for T in trees:
        S = Struct(T, mpq(1))
        for h in (h_real(rng), h_complex(rng)):
            one = h * 0 + 1
            for k in S.forks:
                nd = S.nodes[k]
                sub = nd["tree"]
                Ssub = Struct(sub, mpq(1))
                Esub = Ssub.fields(h)
                th, nv = nd["th"], nd["n"]
                k1, k2 = nd["kids"]
                Ksub = K_lam(sub, 1 + h)
                Ks = [K_lam(sub[2], 1 + h), K_lam(sub[3], 1 + h)]
                # child means of the subtree's own field
                c1, c2 = Ssub.nodes[0]["kids"]
                F1, F2 = Ssub.mean(Esub, c1), Ssub.mean(Esub, c2)
                z = [x / (1 - th) for x in mv(tp(msub(F1, I3(one))), nv)]
                ok &= mequal(F1, madd(I3(one), msc(1 - th, outer(nv, z))))
                ok &= mequal(F2, msub(I3(one), msc(th, outer(nv, z))))
                ok &= mequal(msub(F1, F2), outer(nv, z))
                for ci, Ki, Fi, sub_i in ((c1, Ks[0], F1, sub[2]), (c2, Ks[1], F2, sub[3])):
                    Si = Struct(sub_i, mpq(1))
                    Ei = Si.fields(h) if Si.N > 1 else [I3(one)]
                    leaves = Ssub.nodes[ci]["leaves"]
                    ok &= all(mequal(Esub[l], mm(Ei[j], Fi)) for j, l in enumerate(leaves))
                    nKn = dot(nv, mv(Ki, nv))
                    ok &= not (nKn == 0)
                    ok &= det(Fi) == dot(nv, mv(Ksub, nv)) / nKn
                    ok &= all(x == y for x, y in zip(mv(tp(mm(Ki, Fi)), nv), mv(tp(Ksub), nv)))
                ok &= mequal(Ksub, madd(msc(th, mm(Ks[0], F1)), msc(1 - th, mm(Ks[1], F2))))
                ok &= det(F1) == 1 + (1 - th) * dot(z, nv) and det(F2) == 1 - th * dot(z, nv)
                n += 1
    return ok, f"exact rational at {n} (fork, h) cases on {sizes(trees)}, half with complex h"


@item("07")
def item_07():
    """Lemma 5, the lamination formula: eliminating z from (ii) gives
    K = theta K1 + (1-theta) K2 - theta(1-theta)(K1-K2) n (x) n (K1-K2)/n.((1-theta)K1 + theta K2)n,
    and it agrees with the tensor of Lemma 4 on every tree."""
    th = sp.symbols("theta", positive=True)
    k1 = sp.symbols("a0:6")
    k2 = sp.symbols("c0:6")
    zz = sp.symbols("z0:3")
    sym = lambda s: sp.Matrix([[s[0], s[1], s[2]], [s[1], s[3], s[4]], [s[2], s[4], s[5]]])
    K1, K2 = sym(k1), sym(k2)
    nv = sp.Matrix([0, 0, 1])
    z = sp.Matrix(zz)
    F1 = sp.eye(3) + (1 - th) * nv * z.T
    F2 = sp.eye(3) - th * nv * z.T
    sol = sp.solve(list(nv.T * K1 * F1 - nv.T * K2 * F2), zz, dict=True)[0]
    K = (th * K1 * F1 + (1 - th) * K2 * F2).subs(sol)
    formula = th * K1 + (1 - th) * K2 - th * (1 - th) * (K1 - K2) * nv * nv.T * (K1 - K2) / (nv.T * ((1 - th) * K1 + th * K2) * nv)[0, 0]
    ok = sp.simplify(K - formula) == sp.zeros(3)
    rng = rng_for("07")
    n, worst = 0, 0.0
    for T in exact_trees(rng, 40, 4):
        S = Struct(T, mpq(1))
        for h in (h_real(rng), h_complex(rng)):
            E = S.fields(h)
            ok &= mequal(S.K_gamma(h, E), K_lam(T, 1 + h))
            n += 1
    for T in float_trees(rng, 60):
        S = Struct(T, 1.0)
        h = rng.choice([rng.uniform(-0.99, 10), 1e3, 2e4, complex(rng.uniform(-100, 2e4), rng.uniform(-1e3, 1e3))])
        E = fields_np(S, h)
        acc = np.zeros((3, 3), dtype=E.dtype)
        for (w, c), Ei in zip(S.leaves, E):
            if c == 1:
                acc += w * Ei
        Kg = np.eye(3) + h * acc
        Kl = np.array(K_lam(T, 1 + h))
        worst = max(worst, np.abs(Kg - Kl).max() / np.abs(Kl).max())
    ok &= worst < 1e-9
    return ok, f"exact symbolic elimination (n = e3, K1, K2 symmetric), exact equality on {n} (tree, h) cases, floats on 60 trees of depth 5 to 8: worst relative deviation {g(worst)}"


@item("08")
def item_08():
    """Lemma 6: on every leaf E_h is the product of the F_i along its path, and det E_h != 0 for 1 + h off the
    closed negative axis, > 0 for real sigma > 0."""
    rng = rng_for("08")
    ok, n, near = True, 0, 0
    trees = exact_trees(rng, 40, 4)
    for T in trees:
        S = Struct(T, mpq(1))
        for h in (h_real(rng), h_complex(rng)):
            one = h * 0 + 1
            E = S.fields(h)
            # the matrices F_1, F_2 of Lemma 5 at every fork, from the fields of its own subtree
            Fk = {}
            for k in S.forks:
                sub = Struct(S.nodes[k]["tree"], mpq(1))
                Es = sub.fields(h)
                Fk[k] = [sub.mean(Es, c) for c in sub.nodes[0]["kids"]]
            for li in range(S.N):
                path = [k for k in range(len(S.nodes)) if li in S.nodes[k]["leaves"]]
                Fs = [Fk[k][0 if li in S.nodes[S.nodes[k]["kids"][0]]["leaves"] else 1] for k in path[:-1]]
                Prod = I3(one)
                for F in reversed(Fs):
                    Prod = mm(Prod, F)
                ok &= mequal(E[li], Prod)
            dets = [det(Ei) for Ei in E]
            ok &= all(not (d == 0) for d in dets)
            if not isinstance(h, QI):
                ok &= all(d > 0 for d in dets)
            elif h.im.denominator == 1000:
                near += 1
            n += 1
    return ok, f"exact on {n} (tree, h) cases, {sizes(trees)}, half with complex h ({near} of them within 1e-3 of the negative axis)"


@item("09")
def item_09():
    """(2.4): chi E_h = (1 + hT)^{-1} chi I with T = chi Gamma chi self-adjoint for <A:B>_chi and 0 <= T <= 1,
    mu is a probability measure on [0, 1] with <I : phi(T) chi I>_chi = 3 int phi dmu."""
    rng = rng_for("09")
    ok, n = True, 0
    trees = exact_trees(rng, 30, 4)
    for T in trees:
        S = Struct(T, mpq(1))
        Tm, sig = sigma_block(S)
        if not sig:
            continue
        for h in (h_real(rng), h_complex(rng)):
            E = S.fields(h)
            Zr = resolve(Tm, h, [I3(h * 0 + 1) for _ in sig])
            ok &= all(mequal(Zr[k], E[i]) for k, i in enumerate(sig))
            n += 1
        W = [S.leaves[i][0] for i in sig]
        m = len(sig)
        ok &= all(W[r // 3] * Tm[r][s] == W[s // 3] * Tm[s][r] for r in range(3 * m) for s in range(3 * m))
    worst = 0.0
    for T in float_trees(rng, 30, 3, 6):
        S = Struct(T, 1.0)
        sig = [i for i, (_, c) in enumerate(S.leaves) if c == 1]
        G = gamma_np(S)
        rows = np.array([3 * i + a for i in sig for a in range(3)])
        dw = np.repeat(np.array([S.leaves[i][0] for i in sig]), 3)
        Ts = np.sqrt(dw)[:, None] * G[np.ix_(rows, rows)] / np.sqrt(dw)[None, :]
        lam, Qm = np.linalg.eigh((Ts + Ts.T) / 2)
        mu = np.zeros_like(lam)
        for c in range(3):
            e = np.zeros(len(rows)); e[c::3] = 1.0
            mu += (Qm.T @ (np.sqrt(dw) * e)) ** 2
        mu /= 3 * S.f
        hh = 10 ** rng.uniform(-1, 4)
        E = fields_np(S, hh)
        lhs = sum(S.leaves[i][0] * np.trace(E[i]) for i in sig) / S.f       # <I : (1 + hT)^{-1} chi I>_chi
        worst = max(worst, abs(mu.sum() - 1), max(0, -lam.min()), max(0, lam.max() - 1),
                    abs(lhs - 3 * (mu / (1 + hh * lam)).sum()) / 3)
    ok &= worst < 1e-9
    return ok, f"exact (resolvent against the field, self-adjointness) on {n} (tree, h) cases, {sizes(trees)}, eigendecomposition on 30 float trees: worst deviation {g(worst)}"


@item("10")
def item_10():
    """Lemma 7: (2.5) M(h) = int dmu/(1+hx) and int x dmu = (1-f)/3, with 3f int x dmu = <chi I : Gamma(chi I)> =
    <chi tr W> = f - f^2, d(h M(h))/dh = int (1+hx)^{-2} dmu, and (2.6) for h > 0."""
    rng = rng_for("10")
    ok, n = True, 0
    trees = exact_trees(rng, 50, 4)
    for T in trees:
        S = Struct(T, mpq(1))
        f = S.f
        Tm, sig = sigma_block(S)
        if not sig:
            continue
        W = [S.leaves[i][0] for i in sig]
        TI = apply_T(Tm, [I3(mpq(1)) for _ in sig])
        m1 = sum(W[k] * tr(TI[k]) for k in range(len(sig))) / (3 * f)
        ok &= m1 == (1 - f) / 3
        Wf = S.gamma(chiI(S))
        ok &= 3 * f * m1 == sum(w * c * tr(Wi) for (w, c), Wi in zip(S.leaves, Wf)) == f - f * f
        for h in (mpq(rng.randint(1, 200), rng.randint(1, 20)), mpq(rng.randint(1, 20000), rng.randint(1, 7)), mpq(-rng.randint(1, 99), 100)):
            Z = resolve(Tm, h, [I3(mpq(1)) for _ in sig])
            M_spec = sum(W[k] * tr(Z[k]) for k in range(len(sig))) / (3 * f)
            sL = reading(T, 1 + h)
            ok &= (sL - 1) / (f * h) == M_spec
            # d(h M)/dh = int (1+hx)^{-2} dmu = <|(1+hT)^{-1} chi I|^2>_chi / 3, and d sigma_*/d sigma = f d(hM)/dh
            d = sum(K_lam(T, Dual(1 + h, 1))[i][i].d for i in range(3)) / 3
            ok &= d == f * sum(W[k] * frob2(Z[k]) for k in range(len(sig))) / (3 * f)
            if h > 0:
                ok &= f / (1 + h) <= (sL - 1) / h <= f and 0 <= d <= f
            n += 1
    return ok, f"exact rational on {n} (tree, h) cases, {sizes(trees)}, derivative exactly by dual numbers"


# =========================================================================== Section 3

@item("11")
def item_11():
    """Section 3, (3.1): gamma (the image of mu under x -> x/b) is a probability on [0, 1/b] with int x dgamma = 1/3,
    rho = 3x dgamma is a probability, M_c = M(c/b) = int dgamma/(1+cx) and 1 - M_c = (c/3) int drho/(1+cx)."""
    x, c = sp.symbols("x c", positive=True)
    ok = sp.simplify(1 - 1 / (1 + c * x) - c / 3 * (3 * x) / (1 + c * x)) == 0
    rng = rng_for("11")
    worst, n = 0.0, 0
    for T, bq in small_b_trees(rng, 16):
        xs, ws = spectral_gamma(T)
        with mp.workdps(40):
            bb = mpf(bq)
            dev = [abs(mp.fsum(ws) - 1), abs(mp.fsum(w * xk for w, xk in zip(ws, xs)) - mp.mpf(1) / 3),
                   max(0, -min(xs)), max(0, max(xs) - 1 / bb)]
            for cc in (1, 2):
                s = mpf(reading(T, 1 + mpq(cc) / bq))
                Mc = bb * (s - 1) / (cc * (1 - bb))
                dev.append(abs(Mc - mp.fsum(w / (1 + cc * xk) for w, xk in zip(ws, xs))))
                dev.append(abs(1 - Mc - mp.mpf(cc) / 3 * mp.fsum(3 * xk * w / (1 + cc * xk) for w, xk in zip(ws, xs))))
            worst = max(worst, float(max(dev)))
        n += 1
    ok &= worst < 1e-25
    return ok, f"exact symbolic, 40-digit eigendecomposition on {n} trees with b down to 1e-4: worst deviation {g(worst)}"


@item("12")
def item_12():
    """Lemma 8: the partial fractions 1 - 2(1+t)^2/(1+x) + (1+2t)^2/(1+2x) = 2(x-t)^2/((1+x)(1+2x)),
    2/(1+2x) = (1+x)^{-1}(1 + 1/(1+2x)), so B_t = (1/b) int 2(x-t)^2/((1+x)(1+2x)) drho = (1/b) int r^2(1 + 1/(1+2x)) drho
    >= (1/b) int r^2 drho >= 0."""
    x, t = sp.symbols("x t", real=True)
    r = (x - t) / (1 + x)
    k = 2 * (x - t) ** 2 / ((1 + x) * (1 + 2 * x))
    ok = sp.simplify(1 - 2 * (1 + t) ** 2 / (1 + x) + (1 + 2 * t) ** 2 / (1 + 2 * x) - k) == 0
    ok &= sp.simplify(2 / (1 + 2 * x) - (1 + 1 / (1 + 2 * x)) / (1 + x)) == 0
    ok &= sp.simplify(r ** 2 * (1 + 1 / (1 + 2 * x)) - k) == 0
    rng = rng_for("12")
    worst, n, minratio = 0.0, 0, None
    cases = [(c7_tree("i", bq, tq), bq, tq) for bq in (mpq(1, 100), mpq(1, 1000)) for tq in (mpq(9, 25), mpq(2, 5))]
    cases += [(T, bq, rng.choice(T_GRID)) for T, bq in small_b_trees(rng, 20)]
    for T, bq, tq in cases:
        B = tree_B(T, bq, tq)
        xs, ws = spectral_gamma(T)
        with mp.workdps(40):
            tt, bb = mpf(tq), mpf(bq)
            rho = [3 * xk * w for xk, w in zip(xs, ws)]
            Bk = mp.fsum(p * 2 * (xk - tt) ** 2 / ((1 + xk) * (1 + 2 * xk)) for p, xk in zip(rho, xs)) / bb
            Br = mp.fsum(p * ((xk - tt) / (1 + xk)) ** 2 for p, xk in zip(rho, xs)) / bb
            worst = max(worst, float(abs(Bk - mpf(B)) / max(1, abs(mpf(B)))))
            ok &= Br <= Bk + mp.mpf(10) ** -30 and Br >= 0
            rt = Br / Bk
            minratio = rt if minratio is None else min(minratio, rt)
        n += 1
    ok &= worst < 1e-25
    return ok, f"exact symbolic, 40-digit spectral measure on {n} trees with b down to 1e-4: worst relative deviation of B_t {g(worst)}, (1/b) int r^2 drho / B_t >= {g(minratio)}"


@item("13")
def item_13():
    """Section 3, the plane: M_1 >= 3/4, 1/(1+2x) = u/(2-u) convex in u = 1/(1+x), M_2 >= M_1/(2 - M_1), B_t >= 0 for
    every real t, = 0 only at rho = delta_t, which gives P_t = (1 - 1/(3(1+t)), 1 - 2/(3(1+2t))), a measure gamma only
    for t >= 1/3, and B_t = 0 is the tangent to t -> P_t at P_t."""
    u, t, m1, m2 = sp.symbols("u t m1 m2", real=True)
    x = sp.symbols("x", positive=True)
    ok = sp.simplify(1 / (1 + 2 * x) - (1 / (1 + x)) / (2 - 1 / (1 + x))) == 0
    ok &= sp.simplify(sp.diff(u / (2 - u), u, 2) - 4 / (2 - u) ** 3) == 0
    F = 1 - 6 * (1 + t) ** 2 * (1 - m1) + R(3, 2) * (1 + 2 * t) ** 2 * (1 - m2)
    Pt = (1 - 1 / (3 * (1 + t)), 1 - 2 / (3 * (1 + 2 * t)))
    ok &= sp.simplify(F.subs({m1: Pt[0], m2: Pt[1]})) == 0
    tang = (sp.diff(Pt[0], t), sp.diff(Pt[1], t))
    ok &= sp.simplify(sp.diff(F, m1) * tang[0] + sp.diff(F, m2) * tang[1]) == 0
    sol = sp.solve([F, sp.diff(F, t)], [m1, m2], dict=True)
    ok &= len(sol) == 1 and sp.simplify(sol[0][m1] - Pt[0]) == 0 and sp.simplify(sol[0][m2] - Pt[1]) == 0
    # rho = delta_t is 3x dgamma for gamma = (1 - 1/(3t)) delta_0 + (1/(3t)) delta_t
    g0 = 1 - 1 / (3 * t)
    ok &= sp.simplify(g0 + 1 / (3 * t) * (1 / (1 + t)) - Pt[0]) == 0 and sp.simplify(g0 + 1 / (3 * t) / (1 + 2 * t) - Pt[1]) == 0
    ok &= sp.solve(sp.Eq(g0, 0), t) == [R(1, 3)]
    rng = rng_for("13")
    n, minB = 0, None
    for _ in range(3000):
        kk = rng.randint(1, 6)
        xs = [mpq(rng.randint(0, 3000), rng.randint(1, 300)) for _ in range(kk)]
        ws = [mpq(rng.randint(1, 100)) for _ in range(kk)]
        sw = sum(ws); ws = [w / sw for w in ws]
        mean = sum(w * xx for w, xx in zip(ws, xs))
        if mean == 0:
            continue
        xs = [xx / (3 * mean) for xx in xs]
        M1 = sum(w / (1 + xx) for w, xx in zip(ws, xs))
        M2 = sum(w / (1 + 2 * xx) for w, xx in zip(ws, xs))
        ok &= M1 >= mpq(3, 4) and M2 >= M1 / (2 - M1)
        for _ in range(3):
            tq = mpq(rng.randint(-3000, 3000), 1000)
            Bb = 1 - 6 * (1 + tq) ** 2 * (1 - M1) + mpq(3, 2) * (1 + 2 * tq) ** 2 * (1 - M2)
            ok &= Bb >= 0
            if not (len(xs) == 2 and min(xs) == 0):
                ok &= Bb > 0 or all(xx == tq or w == 0 for w, xx in zip(ws, xs) if xx != 0)
        n += 1
    return ok, f"exact symbolic (convexity, tangency, envelope, the measure at P_t), exact rational on {n} random measures of mean 1/3 at 3 random t in [-3, 3] each"


@item("14")
def item_14():
    """Section 3 and Figure 1, the lens: the lower curve M_2 = M_1/(2 - M_1) and the upper curve t -> P_t, t >= 1/3,
    meet at the corners (3/4, 3/5) (t = 1/3) and (1, 1) (t -> infinity), the upper lies above the lower between them,
    every composite lies between them, and both are approached as b -> 0. b B_t is (3/2)(1+2t)^2 times the vertical depth below
    the tangent at P_t."""
    t, m1, m2 = sp.symbols("t m1 m2", real=True)
    Pt = (1 - 1 / (3 * (1 + t)), 1 - 2 / (3 * (1 + 2 * t)))
    low = lambda a: a / (2 - a)
    ok = (Pt[0].subs(t, R(1, 3)), Pt[1].subs(t, R(1, 3))) == (R(3, 4), R(3, 5)) and low(R(3, 4)) == R(3, 5)
    ok &= sp.limit(Pt[0], t, sp.oo) == 1 and sp.limit(Pt[1], t, sp.oo) == 1 and low(1) == 1
    gap = sp.simplify(Pt[1] - low(Pt[0]))
    ok &= sp.simplify(gap - 2 * (3 * t - 1) / (3 * (2 * t + 1) * (3 * t + 4))) == 0      # > 0 exactly for t > 1/3
    F = 1 - 6 * (1 + t) ** 2 * (1 - m1) + R(3, 2) * (1 + 2 * t) ** 2 * (1 - m2)
    tangent_m2 = sp.solve(F, m2)[0]           # the line B_t = 0 as a graph over M_1
    ok &= sp.simplify(F - R(3, 2) * (1 + 2 * t) ** 2 * (tangent_m2 - m2)) == 0
    ok &= Lq(mpq(1, 3)) == 0 and Lq(mpq(1, 2)) == 0                               # the margin closes at the ends
    rng = rng_for("14")
    n, closest = 0, None
    for _ in range(2000):
        kk = rng.randint(1, 5)
        xs = [mpq(rng.randint(0, 2000), rng.randint(1, 200)) for _ in range(kk)]
        ws = [mpq(rng.randint(1, 100)) for _ in range(kk)]
        sw = sum(ws); ws = [w / sw for w in ws]
        mean = sum(w * xx for w, xx in zip(ws, xs))
        if mean == 0:
            continue
        xs = [xx / (3 * mean) for xx in xs]
        M1 = sum(w / (1 + xx) for w, xx in zip(ws, xs))
        M2 = sum(w / (1 + 2 * xx) for w, xx in zip(ws, xs))
        # between the curves: above the lower one and below the upper one at the same M_1
        tt = 1 / (3 * (1 - M1)) - 1             # P_t has first coordinate M_1
        ok &= M2 >= M1 / (2 - M1) and (tt < mpq(1, 3) or M2 <= 1 - 2 / (3 * (1 + 2 * tt)))
        n += 1
    # the lower curve is approached: gamma = (1-p) delta_x + p delta_X with x < 1/3 and p X = 1/3 - (1-p) x, X large
    dist = []
    for xq in (mpq(0), mpq(1, 10), mpq(1, 4)):
        for Xq in (mpq(10 ** 3), mpq(10 ** 6)):
            p = (mpq(1, 3) - xq) / (Xq - xq)
            M1 = (1 - p) / (1 + xq) + p / (1 + Xq)
            M2 = (1 - p) / (1 + 2 * xq) + p / (1 + 2 * Xq)
            dist.append(abs(M2 - M1 / (2 - M1)))
    ok &= max(dist[1::2]) < mpq(1, 10 ** 5)
    return ok, (f"exact symbolic (corners, the gap P_t,2 - M_1/(2-M_1) = 2(3t-1)/(3(2t+1)(3t+4)) at M_1 = P_t,1, b B_t = (3/2)(1+2t)^2 (tangent - M_2)), "
                f"exact rational on {n} random measures, the lower curve approached within {g(max(dist[1::2]))} with an atom at 1e6")



# =========================================================================== Section 4

@item("15")
def item_15():
    """Section 4: with a = t - 1/3, L = 3ta - 9a^2, and for 1/3 < t < 1/2: 0 < 6a < 1 and 0 < L <= 1/24 < 1."""
    t = sp.symbols("t", real=True)
    a = t - R(1, 3)
    ok = sp.expand((3 * t - 1) * (1 - 2 * t) - (3 * t * a - 9 * a ** 2)) == 0
    ok &= 6 * a.subs(t, R(1, 2)) == 1 and 6 * a.subs(t, R(1, 3)) == 0 and sp.diff(6 * a, t) > 0
    Lt = (3 * t - 1) * (1 - 2 * t)
    ok &= sp.maximum(Lt, t, sp.Interval(R(1, 3), R(1, 2))) == R(1, 24)
    return ok, "exact symbolic"


def low_and_random(rng, nrand=10):
    cases = low_B_trees()
    cases += [(T, bq, rng.choice(T_GRID)) for T, bq in small_b_trees(rng, nrand)]
    return cases


@item("16")
def item_16():
    """(4.1) and Lemma 9(i): Y = tI - W/b - Gamma(chi Y)/b = aI + X + D, the columns of D are gradients
    (Gamma D = D), and in the phase sigma X is symmetric with tr X = 1 - (1-f)/b = 0."""
    rng = rng_for("16")
    ok, n = True, 0
    for T, bq, tq in low_and_random(rng):
        F = Fields(T, bq, tq)
        S = F.S
        one = mpq(1)
        GY = S.gamma([Yi if c == 1 else zeros(one) for Yi, c in zip(F.Y, F.chi)])
        ok &= all(mequal(Yi, msub(msub(msc(tq, eye(one)), msc(1 / bq, Wi)), msc(1 / bq, Gi))) for Yi, Wi, Gi in zip(F.Y, F.W, GY))
        ok &= all(mequal(Di, msc(-1 / bq, Gi)) for Di, Gi in zip(F.D, GY))
        ok &= all(mequal(a, c) for a, c in zip(S.gamma(F.D), F.D))
        ok &= all(mequal(Xi, tp(Xi)) and tr(Xi) == 0 for Xi, c in zip(F.X, F.chi) if c == 1)
        ok &= all(mequal(Yi, madd(madd(msc(F.a, eye(one)), Xi), Di)) for Yi, Xi, Di in zip(F.Y, F.X, F.D))
        n += 1
    return ok, f"exact rational on {n} trees of fraction 1 - b, b down to 1e-4"


@item("17")
def item_17():
    """Lemma 9(ii): chi Y = -r(T/b) chi I, <|Gamma(chi Y)|^2> = f <chi Y : T chi Y>_chi = f b int r^2 drho, so
    <|D|^2>/f = (1/b) int r^2 drho <= B."""
    rng = rng_for("17")
    ok, n, worst, maxratio = True, 0, 0.0, 0.0
    for T, bq, tq in low_and_random(rng, 8):
        F = Fields(T, bq, tq)
        S = F.S
        one = mpq(1)
        Tm, sig = sigma_block(S)
        chiY = [F.Y[i] for i in sig]
        # -r(X) chi I with X = T/b: (t - X)(1 + X)^{-1} chi I = (1 + t)(1 + X)^{-1} chi I - chi I
        Xm = [[v / bq for v in row] for row in Tm]
        res = resolve(Xm, one, [eye(one) for _ in sig])
        ok &= all(mequal(chiY[k], msub(msc(1 + tq, res[k]), eye(one))) for k in range(len(sig)))
        GY = S.gamma([Yi if c == 1 else zeros(one) for Yi, c in zip(F.Y, F.chi)])
        lhs = F.mean([frob2(Gi) for Gi in GY])
        TY = apply_T(Tm, chiY)
        mid = sum(S.leaves[i][0] * sum(chiY[k][p][q] * TY[k][p][q] for p in range(3) for q in range(3)) for k, i in enumerate(sig))
        ok &= lhs == mid
        D2 = F.mean([frob2(Di) for Di in F.D])
        ok &= D2 / F.f <= F.B
        maxratio = max(maxratio, float(D2 / F.f / F.B))
        xs, ws = spectral_gamma(T)
        with mp.workdps(40):
            tt, bb = mpf(tq), mpf(bq)
            ir2 = mp.fsum(3 * xk * w * ((xk - tt) / (1 + xk)) ** 2 for xk, w in zip(xs, ws))
            worst = max(worst, float(abs(mpf(D2 / F.f) - ir2 / bb) / (1 + ir2 / bb)))
        n += 1
    ok &= worst < 1e-25
    return ok, f"exact rational on {n} trees, spectral side at 40 digits: worst relative deviation {g(worst)}, largest <|D|^2>/(f B) = {g(maxratio, 4)}"


@item("18")
def item_18():
    """Lemma 9(iii), the identities: r = -t + 3x(1+t)/(3(1+x)), r^2 = t^2 + 3x(-t/3 + r(tx+1+2t)/(3(1+x))),
    (1+t)/(1+x) = 1 - r, 0 < (tx+1+2t)/(1+x) <= 1+2t <= 2 for x >= 0, hence int r dgamma = -a - (1/3) int r drho and
    |int r^2 dgamma - ta| <= (2/3) int |r| drho for every probability gamma of mean 1/3."""
    x, t = sp.symbols("x t", positive=True)
    r = (x - t) / (1 + x)
    ok = sp.simplify(r - (-t + 3 * x * (1 + t) / (3 * (1 + x)))) == 0
    ok &= sp.simplify(r ** 2 - (t ** 2 + 3 * x * (-t / 3 + r * (t * x + 1 + 2 * t) / (3 * (1 + x))))) == 0
    ok &= sp.simplify((1 + t) / (1 + x) - (1 - r)) == 0
    kx = (t * x + 1 + 2 * t) / (1 + x)
    ok &= sp.simplify(sp.diff(kx, x) + (1 + t) / (1 + x) ** 2) == 0 and kx.subs(x, 0) == 1 + 2 * t    # decreasing from 1 + 2t
    ok &= sp.limit(kx, x, sp.oo) == t
    rng = rng_for("18")
    n, worst_id, worst2 = 0, mpq(0), 0.0
    for _ in range(4000):
        kk = rng.randint(1, 6)
        xs = [mpq(rng.randint(0, 5000), rng.randint(1, 100)) for _ in range(kk)]
        ws = [mpq(rng.randint(1, 100)) for _ in range(kk)]
        sw = sum(ws); ws = [w / sw for w in ws]
        mean = sum(w * xx for w, xx in zip(ws, xs))
        if mean == 0:
            continue
        xs = [xx / (3 * mean) for xx in xs]
        tq = mpq(rng.randint(334, 499), 1000)
        aq = tq - mpq(1, 3)
        rr = [(xx - tq) / (1 + xx) for xx in xs]
        rho = [3 * xx * w for xx, w in zip(xs, ws)]
        i_r_g = sum(w * ri for w, ri in zip(ws, rr))
        i_r_rho = sum(p * ri for p, ri in zip(rho, rr))
        ok &= i_r_g == -aq - i_r_rho / 3
        i_r2 = sum(w * ri * ri for w, ri in zip(ws, rr))
        i_abs = sum(p * abs(ri) for p, ri in zip(rho, rr))
        ok &= abs(i_r2 - tq * aq) <= mpq(2, 3) * i_abs
        if i_abs > 0:
            worst2 = max(worst2, float(abs(i_r2 - tq * aq) / (mpq(2, 3) * i_abs)))
        n += 1
    return ok, f"exact symbolic identities, exact rational on {n} random measures of mean 1/3 with t in (1/3, 1/2): largest |int r^2 dgamma - ta| / ((2/3) int |r| drho) = {g(worst2, 4)}"


@item("19")
def item_19():
    """Lemma 9(iii), the bounds: int |r| drho <= sqrt(b B), <tr Y>_chi = -3 int r dgamma, <|Y|^2>_chi = 3 int r^2 dgamma,
    |<tr Y>_chi - 3a| <= sqrt(b B) and |<|Y|^2>_chi - 3ta| <= 2 sqrt(b B)."""
    rng = rng_for("19")
    ok, n, rat1, rat2, worst = True, 0, 0.0, 0.0, 0.0
    for T, bq, tq in low_and_random(rng, 10):
        F = Fields(T, bq, tq)
        a = F.a
        mtr = F.mean_chi([tr(Yi) for Yi in F.Y])
        mY2 = F.mean_chi([frob2(Yi) for Yi in F.Y])
        bB = bq * F.B
        ok &= (mtr - 3 * a) ** 2 <= bB and (mY2 - 3 * tq * a) ** 2 <= 4 * bB
        rat1 = max(rat1, float(abs(mtr - 3 * a)) / math.sqrt(float(bB)))
        rat2 = max(rat2, float(abs(mY2 - 3 * tq * a)) / (2 * math.sqrt(float(bB))))
        xs, ws = spectral_gamma(T)
        with mp.workdps(40):
            tt = mpf(tq)
            rr = [(xk - tt) / (1 + xk) for xk in xs]
            iabs = mp.fsum(3 * xk * w * abs(ri) for xk, w, ri in zip(xs, ws, rr))
            ok &= iabs <= mp.sqrt(mpf(bB)) * (1 + mp.mpf(10) ** -30)
            worst = max(worst, float(abs(mpf(mtr) + 3 * mp.fsum(w * ri for w, ri in zip(ws, rr)))),
                        float(abs(mpf(mY2) - 3 * mp.fsum(w * ri ** 2 for w, ri in zip(ws, rr))) / (1 + abs(mpf(mY2)))))
        n += 1
    ok &= worst < 1e-25
    return ok, (f"exact rational on {n} trees (the laminates of item 43, the small witnesses of item 59, random trees), b down to 1e-4: "
                f"largest |<tr Y>_chi - 3a|/sqrt(bB) = {g(rat1, 4)}, largest |<|Y|^2>_chi - 3ta|/(2 sqrt(bB)) = {g(rat2, 4)}, spectral sides at 40 digits: worst deviation {g(worst)}")


@item("20")
def item_20():
    """Lemma 9(iv): in the phase sigma A_xi - I - xi Y is (1+xi t)/(1+xi x) - 1 + xi(x-t)/(1+x) = -xi(1-xi) x r/(1+xi x) of T/b
    applied to chi I, |1+xi x|^2 >= (1 + x Re xi)^2 >= 4 x Re xi, and <|A_xi - I - xi Y|^2>_chi <= |xi|^2 |1-xi|^2 b B/(4 Re xi)."""
    x, t, xi = sp.symbols("x t xi")
    r = (x - t) / (1 + x)
    ok = sp.simplify((1 + xi * t) / (1 + xi * x) - 1 + xi * (x - t) / (1 + x) + xi * (1 - xi) * x * r / (1 + xi * x)) == 0
    al, be, xx = sp.symbols("alpha beta x", positive=True)
    ok &= sp.expand((1 + al * xx) ** 2 + be ** 2 * xx ** 2 - (1 + al * xx) ** 2 - be ** 2 * xx ** 2) == 0
    ok &= sp.expand((1 + al * xx) ** 2 - 4 * al * xx - (1 - al * xx) ** 2) == 0
    rng = rng_for("20")
    n, worst = 0, 0.0
    cases = [(c7_tree("i", mpq(1, 100), mpq(2, 5)), mpq(1, 100), mpq(2, 5))]
    cases += [(T, bq, tq) for T, bq, tq, _ in witnesses() if tree_size(T) <= 12]
    cases += [(T, bq, rng.choice(T_GRID)) for T, bq in small_b_trees(rng, 10, (1, 3))]
    for T, bq, tq in cases:
        S = Struct(T, mpq(1))
        sig = [i for i, (_, c) in enumerate(S.leaves) if c == 1]
        f = S.f
        E1 = S.fields(1 / bq)
        Bq = tree_B(T, bq, tq)
        for _ in range(2):
            xiv = QI(mpq(rng.randint(1, 40), rng.randint(1, 10)), mpq(rng.randint(-40, 40), rng.randint(1, 10)))
            Ex = S.fields(xiv / bq)
            dev = 0
            for i in sig:
                M = msub(msub(msc(1 + xiv * tq, Ex[i]), I3(xiv)), msc(xiv, msub(msc(1 + tq, E1[i]), eye(mpq(1)))))
                dev = dev + S.leaves[i][0] * sum(M[p][q].abs2() for p in range(3) for q in range(3))
            dev = dev / f
            rhs = xiv.abs2() * (1 - xiv).abs2() * bq * Bq / (4 * xiv.re)
            ok &= dev <= rhs
            worst = max(worst, float(dev / rhs))
            n += 1
    return ok, f"exact symbolic, exact (Gaussian rational) on {n} (tree, xi) cases with Re xi > 0: largest ratio of the two sides {g(worst, 4)}"


@item("21")
def item_21():
    """(4.2) for a real 3x3 matrix A: e2(A) = tr cof A = ((tr A)^2 - tr(A^2))/2 = sum of the principal 2x2 minors,
    |A|^2 + 2 e2(A) = (tr A)^2 + 2|skew A|^2, tr(A^2) = |A|^2 - 2|skew A|^2, (tr A)^2 <= 3|A - skew A|^2, |e2(A)| <= |A|^2,
    e2(n l^T) = 0."""
    U = sp.Matrix(3, 3, sp.symbols("u0:9", real=True))
    skw = (U - U.T) / 2
    cof = U.adjugate().T
    minors = sum(U[i, i] * U[j, j] - U[i, j] * U[j, i] for i in range(3) for j in range(i + 1, 3))
    ok = sp.expand(cof.trace() - e2s(U)) == 0 and sp.expand(minors - e2s(U)) == 0
    ok &= sp.expand(fros(U) + 2 * e2s(U) - U.trace() ** 2 - 2 * fros(skw)) == 0
    ok &= sp.expand((U * U).trace() - fros(U) + 2 * fros(skw)) == 0
    Ssym = (U + U.T) / 2
    dev = Ssym - Ssym.trace() / 3 * sp.eye(3)
    ok &= sp.expand(3 * fros(Ssym) - Ssym.trace() ** 2 - 3 * fros(dev)) == 0          # so (tr A)^2 <= 3|sym A|^2
    # e2 = 3 s^2 - |dev|^2/2 + |skew|^2/2 and |A|^2 = 3 s^2 + |dev|^2 + |skew|^2, s = tr A/3: -|A|^2/2 <= e2 <= |A|^2
    s_ = U.trace() / 3
    ok &= sp.expand(e2s(U) - (3 * s_ ** 2 - fros(dev) / 2 + fros(skw) / 2)) == 0
    ok &= sp.expand(fros(U) - (3 * s_ ** 2 + fros(dev) + fros(skw))) == 0
    nv, lv = sp.Matrix(sp.symbols("n0:3")), sp.Matrix(sp.symbols("l0:3"))
    ok &= sp.expand(e2s(nv * lv.T)) == 0
    nr = np.random.default_rng(SEED)
    Z = nr.normal(size=(200000, 3, 3)) * nr.lognormal(0, 2, size=(200000, 1, 1))
    ratio = (np.abs(e2n(Z)) / (Z ** 2).sum(axis=(1, 2))).max()
    ok &= ratio <= 1
    return ok, f"exact symbolic for real A (sharp constant 1, attained at A = I, and e2 >= -|A|^2/2), 200000 random real A: max |e2|/|A|^2 = {g(ratio)}"


@item("22")
def item_22():
    """Lemma 10: (a) child means of a field F with F - <F> gradient differ by n l^T, (b) n^T(J_v1 - J_v2) = 0 for solenoidal
    J, (c) W_v1 - W_v2 = (p_v1 - p_v2) n (x) n, and (4.3) at every node: <e2(F)>_v = e2(F_v), <F^T J>_v = F_v^T J_v,
    <W^2 - chi W>_v = W_v^2 - p_v W_v."""
    rng = rng_for("22")
    ok, n, nn = True, 0, 0
    trees = exact_trees(rng, 40, 4)
    for T in trees:
        S = Struct(T, mpq(1))
        chi = [mpq(c) for _, c in S.leaves]
        W = S.gamma(chiI(S))
        h1, h2 = rng.choice([(h_real(rng), h_real(rng)), (h_complex(rng), h_real(rng)), (h_complex(rng), h_complex(rng))])
        E1, E2 = S.fields(h1), S.fields(h2)
        F = E1
        J = [msc(1 + h2 * c, Ei) for c, Ei in zip(chi, E2)]
        for k in S.forks:
            nd = S.nodes[k]
            k1, k2 = nd["kids"]
            nv = nd["n"]
            Pn = msub(eye(mpq(1)), outer(nv, nv))
            ok &= is_zero_m(mm(Pn, msub(S.mean(F, k1), S.mean(F, k2))))
            ok &= all(x == 0 for x in mv(tp(msub(S.mean(J, k1), S.mean(J, k2))), nv))
            ok &= mequal(msub(S.mean(W, k1), S.mean(W, k2)), msc(S.mean(chi, k1) - S.mean(chi, k2), outer(nv, nv)))
        for v in range(len(S.nodes)):
            Fv, Jv, Wv, pv = S.mean(F, v), S.mean(J, v), S.mean(W, v), S.mean(chi, v)
            ok &= S.mean([e2(a) for a in F], v) == e2(Fv)
            ok &= mequal(S.mean([mm(tp(a), c) for a, c in zip(F, J)], v), mm(tp(Fv), Jv))
            ok &= mequal(S.mean([msub(mm(a, a), msc(c, a)) for a, c in zip(W, chi)], v), msub(mm(Wv, Wv), msc(pv, Wv)))
            nn += 1
        n += 1
    return ok, f"exact on {sizes(trees)} at {nn} nodes, F = E at one contrast and J the current at another (real or complex)"


@item("23")
def item_23():
    """(4.4) for every bilinear map, the three right sides in the proof of Lemma 10 vanish for a unit n, and <e2(D)> = 0
    for every field D whose columns are gradients."""
    th = sp.symbols("theta")
    a1, a2, b1, b2 = (sp.Matrix(sp.symbols(f"{s}0:2")) for s in ("a", "c", "d", "e"))
    Cm = sp.Matrix(2, 2, sp.symbols("m0:4"))
    beta = lambda A, Bv: (A.T * Cm * Bv)[0, 0]
    Av, Bv = th * a1 + (1 - th) * a2, th * b1 + (1 - th) * b2
    ok = sp.expand(th * beta(a1, b1) + (1 - th) * beta(a2, b2) - beta(Av, Bv) - th * (1 - th) * beta(a1 - a2, b1 - b2)) == 0
    u, v = sp.symbols("u v", real=True)
    nv = sp.Matrix([2 * u, 2 * v, 1 - u ** 2 - v ** 2]) / (1 + u ** 2 + v ** 2)     # every unit vector but one
    N = nv * nv.T
    ok &= sp.simplify(N * N - N) == sp.zeros(3)
    rng = rng_for("23")
    n = 0
    trees = exact_trees(rng, 60, 5)
    for T in trees:
        S = Struct(T, mpq(1))
        cplx = rng.random() < 0.5
        def rnd():
            if cplx:
                return QI(mpq(rng.randint(-9, 9), rng.randint(1, 9)), mpq(rng.randint(-9, 9), rng.randint(1, 9)))
            return mpq(rng.randint(-9, 9), rng.randint(1, 9))
        D = S.gamma([[[rnd() for _ in range(3)] for _ in range(3)] for _ in range(S.N)])
        ok &= S.mean([e2(a) for a in D], 0) == 0
        n += 1
    return ok, f"exact symbolic, <e2(D)> = 0 exact on {sizes(trees)} with random rational (half complex) D in the range of Gamma"


@item("24")
def item_24():
    """Proposition 11: in the phase sigma tr Y = 3a + tr D and skew Y = skew D, <|Y|^2 + 2e2(Y)>_chi = 9a^2 + 6a<tr D>_chi +
    <(tr D)^2 + 2|skew D|^2>_chi <= 9a^2 + 6a<tr D>_chi + <|D|^2 + 2e2(D)>/f, and B >= L + 2<e2(Y)>_chi - 3 sqrt(b B)."""
    rng = rng_for("24")
    ok, n, minmargin = True, 0, None
    for T, bq, tq in low_and_random(rng, 10):
        F = Fields(T, bq, tq)
        a, f = F.a, F.f
        sk = lambda A: msc(mpq(1, 2), msub(A, tp(A)))
        for Yi, Di, c in zip(F.Y, F.D, F.chi):
            if c == 1:
                ok &= tr(Yi) == 3 * a + tr(Di) and mequal(sk(Yi), sk(Di))
        lhs = F.mean_chi([frob2(Yi) + 2 * e2(Yi) for Yi in F.Y])
        mtrD = F.mean_chi([tr(Di) for Di in F.D])
        mid = 9 * a * a + 6 * a * mtrD + F.mean_chi([tr(Di) ** 2 + 2 * frob2(sk(Di)) for Di in F.D])
        whole = F.mean([frob2(Di) + 2 * e2(Di) for Di in F.D])
        ok &= lhs == mid and mid <= 9 * a * a + 6 * a * mtrD + whole / f and whole == F.mean([frob2(Di) for Di in F.D])
        L = Lq(tq)
        me2 = F.mean_chi([e2(Yi) for Yi in F.Y])
        gap = F.B - L - 2 * me2                        # must be >= -3 sqrt(bB)
        ok &= gap >= 0 or gap * gap <= 9 * bq * F.B
        m = float(gap) / (3 * math.sqrt(float(bq * F.B)))
        minmargin = m if minmargin is None else min(minmargin, m)
        n += 1
    return ok, f"exact rational on {n} trees, b down to 1e-4: smallest (B - L - 2<e2(Y)>_chi)/(3 sqrt(bB)) = {g(minmargin, 4)} (>= -1 is the claim)"


@item("25")
def item_25():
    """Section 4.2: a simple laminate (one layer, the phase 1 of fraction b) has E = I - n (x) n/2 and e2(Y) = t(2t-1) < 0 in
    the phase sigma at contrast 1 + 1/b, and b B -> (1-t)^2/3 > 0, so B is of order 1/b. Fields with |Y| > kappa/b occupy at most
    <|Y|^2>_chi b^2/kappa^2 <= (3ta + 2 sqrt(bB)) b^2/kappa^2 of the conducting phase (Chebyshev and Lemma 9(iii))."""
    ok, rows = True, []
    for tq in (mpq(9, 25), mpq(2, 5), mpq(9, 20)):
        for bq in (mpq(1, 100), mpq(1, 1000), mpq(1, 10000)):
            T = ((0, 0, 1), bq, 0, 1)
            S = Struct(T, mpq(1))
            E = S.fields(1 / bq)
            i = [k for k, (_, c) in enumerate(S.leaves) if c == 1][0]
            ok &= mequal(E[i], msub(eye(mpq(1)), msc(mpq(1, 2), outer((0, 0, 1), (0, 0, 1)))))
            Y = msub(msc(1 + tq, E[i]), eye(mpq(1)))
            ok &= e2(Y) == tq * (2 * tq - 1) < 0
            bB = bq * tree_B(T, bq, tq)
            lim = (1 - tq) ** 2 / 3
            ok &= abs(bB - lim) < 10 * bq
            if bq == mpq(1, 10000):
                rows.append(f"t={g(tq)}: bB = {g(bB, 6)} (limit {g(lim, 6)})")
    b, t = sp.symbols("b t", positive=True)
    def s(c):
        sig = 1 + c / b
        return (2 * ((1 - b) * sig + b) + 1 / ((1 - b) / sig + b)) / 3
    M = lambda c: b * (s(c) - 1) / (c * (1 - b))
    bBs = 1 - 6 * (1 + t) ** 2 * (1 - M(1)) + R(3, 2) * (1 + 2 * t) ** 2 * (1 - M(2))
    ok &= sp.simplify(sp.limit(bBs, b, 0) - (1 - t) ** 2 / 3) == 0
    for T, bq, tq in low_B_trees():
        F = Fields(T, bq, tq)
        mY2 = F.mean_chi([frob2(Yi) for Yi in F.Y])
        ok &= mpf(mY2) <= mpf(3 * tq * F.a) + 2 * mp.sqrt(mpf(bq * F.B)) + mp.mpf(10) ** -30
        for kap in (mpq(1, 1000), mpq(1, 100), mpq(1, 10)):
            vol = F.mean_chi([mpq(int(frob2(Yi) > (kap / bq) ** 2)) for Yi in F.Y])
            ok &= vol <= mY2 * bq ** 2 / kap ** 2
    return ok, "exact rational at b = 1e-2, 1e-3, 1e-4, exact symbolic limit, Chebyshev exact on the trees of item 19: " + ", ".join(rows)



@item("26")
def item_26():
    """Lemma 12: e2 is the sum of the pairwise products of the eigenvalues, e2 = |u|^2 + 2 y0 Re u for eigenvalues y0, u, conj(u),
    so a real matrix with all eigenvalues in Re >= 0 has e2 >= 0, and a real Z with e2(Z) < 0 has an eigenvalue y with Re y < 0,
    det(I + wZ) is a polynomial equal to 1 at w = 0 and vanishes at w0 = -1/y with Re w0 > 0."""
    y0, p, qq, y1, y2, y3, w = sp.symbols("y0 p q y1 y2 y3 w", real=True)
    u = p + sp.I * qq
    ok = sp.expand(y0 * u + y0 * sp.conjugate(u) + u * sp.conjugate(u) - (p ** 2 + qq ** 2 + 2 * y0 * p)) == 0
    Zs = sp.Matrix(3, 3, sp.symbols("z0:9", real=True))
    cp = sp.expand((sp.eye(3) * w - Zs).det())
    ok &= sp.expand(cp.coeff(w, 1) - e2s(Zs)) == 0                     # e2 = sum of pairwise products of eigenvalues
    ok &= sp.expand((sp.eye(3) + w * Zs).det()).subs(w, 0) == 1
    nr = np.random.default_rng(SEED)
    # matrices with spectrum in Re >= 0: S diag-or-rotation-block S^{-1}
    minpos = np.inf
    for _ in range(20000):
        Sm = nr.normal(size=(3, 3))
        if abs(np.linalg.det(Sm)) < 1e-3:
            continue
        if nr.random() < 0.5:
            Dm = np.diag(nr.exponential(size=3))
        else:
            a0, ar, ai = nr.exponential(), nr.exponential(), nr.normal()
            Dm = np.array([[a0, 0, 0], [0, ar, ai], [0, -ai, ar]])
        A = Sm @ Dm @ np.linalg.inv(Sm)
        scale = (A ** 2).sum()
        minpos = min(minpos, e2n(A) / scale)
    ok &= minpos > -1e-12
    nneg, worst = 0, 0.0
    for _ in range(20000):
        Z = nr.normal(size=(3, 3))
        if e2n(Z) >= 0:
            continue
        ev = np.linalg.eigvals(Z)
        y = ev[np.argmin(ev.real)]
        w0 = -1 / y
        ok &= y.real < 0 and w0.real > 0
        worst = max(worst, abs(np.linalg.det(np.eye(3) + w0 * Z)) / (1 + abs(w0)) ** 3)
        nneg += 1
    ok &= worst < 1e-12
    return ok, f"exact symbolic, 20000 random matrices with spectrum in Re >= 0: min e2/|A|^2 = {g(minpos)}, {nneg} random Z with e2 < 0: |det(I + w0 Z)| <= {g(worst)} (relative)"


@item("27")
def item_27():
    """Lemma 13: with xi = w/R, R >= 1, Re w > 0: |xi|^2 |1-xi|^2/(4 Re xi) <= |w|^2 (1+|w|)^2/(4 Re w) / R. For kappa >= b and
    0 <= |Y| <= kappa/b the dyadic R = 2^k <= max(1,|Y|) < 2R has R <= kappa/b, |Y| < 2R and R^2 <= 1 + |Y|^2, the leaves with
    e2(Y) <= -Delta R^2 have e2(Y)^- <= |Y|^2 < 4R^2, and sum over 2^k <= kappa/b of 4 R^2 C' b B/(delta^2 R) <= 8 C' kappa B/delta^2."""
    w_ = sp.symbols("w")
    rng = rng_for("27")
    ok, worst = True, 0.0
    for _ in range(20000):
        ang = rng.uniform(-1.55, 1.55)
        w = 10 ** rng.uniform(-3, 2) * complex(math.cos(ang), math.sin(ang))
        Rr = 2 ** rng.randint(0, 30)
        xi = w / Rr
        lhs = abs(xi) ** 2 * abs(1 - xi) ** 2 / (4 * xi.real)
        rhs = abs(w) ** 2 * (1 + abs(w)) ** 2 / (4 * w.real) / Rr
        ok &= lhs <= rhs * (1 + 1e-12)
        worst = max(worst, lhs / rhs)
    for _ in range(20000):
        bq = mpq(1, 10 ** rng.randint(1, 6))
        kap = bq * mpq(rng.randint(1, 10 ** 6), rng.randint(1, 1000)) if rng.random() < 0.8 else bq
        if kap < bq:
            kap = bq
        X = kap / bq
        y = X * mpq(rng.randint(0, 10 ** 6), 10 ** 6)
        k = 0
        while 2 ** (k + 1) <= max(1, y):
            k += 1
        Rr = 2 ** k
        ok &= Rr <= X and y < 2 * Rr and Rr <= max(1, y) and Rr * Rr <= 1 + y * y
        K = 0
        while 2 ** (K + 1) <= X:
            K += 1
        ok &= sum(4 * 2 ** i for i in range(K + 1)) <= 8 * X       # the sum over R of 4 R^2/R
    return ok, f"numerical on 20000 random (w, R): largest ratio of the two sides {g(worst, 4)}, exact on 20000 random (b, kappa, |Y|) for the dyadic choice and the geometric sum"


def stopped_cases(rng, n, kind):
    """Random exact trees with fraction 1 - b, b = 1/100, their fields at the contrast 1 + 1/b, and a stopped laminate.
    kind 'rand': a random closed rule on q and e2(E). kind 'lemma14': the rule of Step 5, q_w >= q_* or m_w <= -c2 - 1."""
    out = []
    while len(out) < n:
        T, bq = small_b_trees(rng, 1, (2, 4))[0]
        tq = rng.choice(T_GRID)
        F = Fields(T, bq, tq)
        S = F.S
        if S.N < 4:
            continue
        qroot = F.mean(F.q)
        m_leaf = [e2(Ei) / qi for Ei, qi in zip(F.E, F.q)]
        qs = sorted(F.q)
        if qs[-1] <= qroot or qs[-1] <= 4:
            continue
        qstar = max(qroot, mpq(4)) + (qs[-1] - max(qroot, mpq(4))) * mpq(rng.randint(1, 9), 10)
        mmin = min(m_leaf)
        c2 = max(mpq(0), mpq(int(-mmin * mpq(rng.randint(2, 8), 10)))) if mmin < -1 else mpq(0)
        if kind == "lemma14":
            conds = [(F.q, qstar), ([-(e2(Ei) + (c2 + 1) * qi) for Ei, qi in zip(F.E, F.q)], 0)]
        else:
            coef = [mpq(rng.randint(-5, 5), rng.randint(1, 5)) for _ in range(2)]
            vals = [coef[0] * qi + coef[1] * e2(Ei) for Ei, qi in zip(F.E, F.q)]
            root = F.mean(vals)
            top = max(vals)
            if top <= root:
                continue
            conds = [(vals, root + (top - root) * mpq(rng.randint(1, 9), 10))]
        pts = stop_laminate(S, conds)
        if not any(p["kind"] == "stop" for p in pts):
            continue
        out.append((F, pts, conds, qstar, c2))
    return out


def descendants(pts, i):
    out = []
    for j, p in enumerate(pts):
        k = j
        while k is not None:
            if pts[k]["parent"] == i:
                out.append(j)
                break
            k = pts[k]["parent"]
    return out


@item("28")
def item_28():
    """Section 4.4: (4.5) at every visited fork, (4.6), the identities (4.3) at every visited point (stops included), the
    antichain inequality sum_w pi(w)<phi>_w <= <phi> for phi >= 0, the first points of a property, and
    sum over the terminal points below w of pi(tau) q_tau = pi(w) q_w (the paths through w have probability pi(w) q_w/q_root)."""
    rng = rng_for("28")
    ok, npts, nstop, ncase = True, 0, 0, 0
    for F, pts, conds, _, _ in stopped_cases(rng, 12, "rand"):
        S = F.S
        root = node_law(S, 0)
        term = [i for i, p in enumerate(pts) if p["kind"] != "fork"]
        tot = {}
        for i in term:
            for l, pr in pts[i]["law"].items():
                tot[l] = tot.get(l, 0) + pts[i]["pi"] * pr
        ok &= {l: v for l, v in tot.items() if v != 0} == root
        for i, p in enumerate(pts):
            kids = [j for j, c in enumerate(pts) if c["parent"] == i]
            if p["kind"] == "fork":
                ok &= len(kids) == 2
                comb = {}
                for j in kids:
                    share = pts[j]["pi"] / p["pi"]
                    for l, pr in pts[j]["law"].items():
                        comb[l] = comb.get(l, 0) + share * pr
                ok &= {l: v for l, v in comb.items() if v != 0} == p["law"]
            law = p["law"]
            Ew, Jw, Ww, pw = law_mean(law, F.E), law_mean(law, F.J), law_mean(law, F.W), law_mean(law, F.chi)
            ok &= law_mean(law, [e2(a) for a in F.E]) == e2(Ew)
            ok &= mequal(law_mean(law, [mm(tp(a), c) for a, c in zip(F.E, F.J)]), mm(tp(Ew), Jw))
            ok &= mequal(law_mean(law, [msub(mm(a, a), msc(c, a)) for a, c in zip(F.W, F.chi)]), msub(mm(Ww, Ww), msc(pw, Ww)))
            below = [j for j in descendants(pts, i) if pts[j]["kind"] != "fork"]
            if p["kind"] != "fork":
                below = [i]
            ok &= sum(pts[j]["pi"] * law_mean(pts[j]["law"], F.q) for j in below) == p["pi"] * law_mean(law, F.q)
            npts += 1
            nstop += p["kind"] == "stop"
        # antichains: the terminal points, and random cuts
        for _ in range(5):
            phi = [mpq(rng.randint(0, 9)) for _ in range(S.N)]
            chosen = [i for i in range(len(pts)) if rng.random() < 0.4]
            anti = [i for i in chosen if not any(i in descendants(pts, j) for j in chosen if j != i)]
            ok &= sum(pts[i]["pi"] * law_mean(pts[i]["law"], phi) for i in anti) <= F.mean(phi)
            # first points with a property: none below another, and every path through a point with it meets one
            prop = {i for i in range(len(pts)) if rng.random() < 0.3}
            first = [i for i in prop if not any(i in descendants(pts, j) for j in prop if j != i)]
            ok &= all(i not in descendants(pts, j) for i in first for j in first if i != j)
            for i in prop:
                k, hit = i, False
                while k is not None:
                    hit |= k in first
                    k = pts[k]["parent"]
                ok &= hit
        ncase += 1
    return ok, f"exact rational on {ncase} random trees (b = 1/100) stopped by random closed rules: {npts} visited points of which {nstop} stops"


@item("29")
def item_29():
    """Figure 3: the fork with proportions 3/8, 5/8 stopped at v(3/4) (lambda_+ = 3/4, lambda_- = 0) has new children the stop and v2
    with proportions 1/2 each, the stop is the mixture of v1 and v2 in proportions 3/4, 1/4, and the weights of v1 and v2 are
    1/2 * 3/4 = 3/8 and 1/2 * 1/4 + 1/2 = 5/8."""
    th, lp, lm = mpq(3, 8), mpq(3, 4), mpq(0)
    sp_, sm_ = (th - lm) / (lp - lm), (lp - th) / (lp - lm)
    ok = (sp_, sm_) == (mpq(1, 2), mpq(1, 2))
    ok &= sp_ * lp == mpq(3, 8) and sp_ * (1 - lp) + sm_ == mpq(5, 8)
    T = ((1, 0, 0), th, 1, 0)
    S = Struct(T, mpq(1))
    pts = stop_laminate(S, [([mpq(1), mpq(0)], lp)])           # the rule holds at v(lambda) exactly for lambda >= 3/4
    stop = [p for p in pts if p["kind"] == "stop"]
    leaf = [p for p in pts if p["kind"] == "leaf"]
    ok &= len(stop) == 1 and stop[0]["lam"] == lp and stop[0]["pi"] == mpq(1, 2) and len(leaf) == 1 and leaf[0]["pi"] == mpq(1, 2)
    ok &= stop[0]["law"] == {0: mpq(3, 4), 1: mpq(1, 4)}
    w1 = stop[0]["pi"] * stop[0]["law"].get(0, 0)
    w2 = stop[0]["pi"] * stop[0]["law"].get(1, 0) + leaf[0]["pi"]
    ok &= (w1, w2) == (mpq(3, 8), mpq(5, 8))
    return ok, "exact rational, by the formula (4.5) and by the stopping procedure of item 28"


@item("30")
def item_30():
    """Lemma 14, Notation: J = (b + chi)E/(1+b) is the current at 1 + 1/b over 1 + 1/b and solenoidal, Lambda_w = E_w^T J_w =
    <Lambda>_w is positive semidefinite, q_w = <q>_w >= 1, e2(E_w) = <e2(E)>_w, Lambda_root = K(sigma)/sigma <= I, 1 <= q_root <= 4,
    m_root = 3/q_root in (0, 3], E = alpha(I + Y) = F_0 - alpha W/b, |J|^2 <= tr(E^T J), <|J|^2> <= <tr Lambda> <= 3,
    W/b = tI - Y + D in the phase sigma, <|D|^2> <= B, and <|Y|^2>_chi <= 3ta + 2 when B <= 1, b <= 1/2."""
    rng = rng_for("30")
    ok, n, nlow, Z2 = True, 0, 0, []
    for T, bq, tq in low_and_random(rng, 10):
        F = Fields(T, bq, tq)
        S = F.S
        one = mpq(1)
        h = 1 / bq
        al = 1 / (1 + tq)
        ok &= all(mequal(Ji, msc((1 + h * c) / (1 + h), Ei)) for Ji, Ei, c in zip(F.J, F.E, F.chi))
        ok &= all(is_zero_m(Gi) for Gi in S.gamma(F.J))
        for v in range(len(S.nodes)):
            Ev, Jv = S.mean(F.E, v), S.mean(F.J, v)
            Lv = mm(tp(Ev), Jv)
            ok &= mequal(Lv, S.mean(F.Lam, v)) and mequal(Lv, tp(Lv)) and sym_psd(Lv)
            ok &= S.mean(F.q, v) == 1 + tr(Lv) >= 1 and S.mean([e2(a) for a in F.E], v) == e2(Ev)
        sig = 1 + h
        K = K_lam(T, sig)
        Lr = mm(tp(S.mean(F.E, 0)), S.mean(F.J, 0))
        ok &= mequal(Lr, msc(1 / sig, K)) and sym_psd(msub(msc(sig, eye(one)), K))
        qr = 1 + tr(Lr)
        ok &= 1 <= qr <= 4 and e2(S.mean(F.E, 0)) / qr == 3 / qr
        ok &= all(mequal(Ei, msc(al, madd(eye(one), Yi))) and mequal(Ei, msub(madd(eye(one), msc(al, Di)), msc(al / bq, Wi)))
                  for Ei, Yi, Di, Wi in zip(F.E, F.Y, F.D, F.W))
        ok &= all(frob2(Ji) <= tr(Li) for Ji, Li in zip(F.J, F.Lam))
        ok &= F.mean([frob2(Ji) for Ji in F.J]) <= F.mean([tr(Li) for Li in F.Lam]) <= 3
        ok &= all(mequal(msc(1 / bq, Wi), madd(msub(msc(tq, eye(one)), Yi), Di)) for Wi, Yi, Di, c in zip(F.W, F.Y, F.D, F.chi) if c == 1)
        ok &= F.mean([frob2(Di) for Di in F.D]) <= F.f * F.B <= F.B
        if F.B <= 1:
            ok &= F.mean_chi([frob2(Yi) for Yi in F.Y]) <= 3 * tq * F.a + 2
            with mp.workdps(30):
                Zl = [fro(madd(eye(one), msc(al, Di))) + 2 * al * fro(Vi) + fro(Ji) for Di, Vi, Ji in zip(F.D, F.V, F.J)]
                Z2.append(float(mp.fsum(mpf(w) * z * z for w, z in zip(F.wt, Zl))))
            nlow += 1
        n += 1
    return ok, f"exact rational on {n} trees, b down to 1e-4 ({nlow} with B <= 1, where <Z^2> ranges over [{g(min(Z2))}, {g(max(Z2))}])"


@item("31")
def item_31():
    """Lemma 14, A positive part and (4.7): Sigma_w = <(W - W_w)^2>_w = <chi W>_w - p_w W_w is positive semidefinite with
    tr Sigma_w = p_w(1 - p_w), W_w = (b V_w - Sigma_w)/p_w, and where p_w >= 1/2: E_w = P_w + H_w, P_w = alpha Sigma_w/(b p_w) >= 0,
    |P_w| <= (1 - p_w)/b, |H_w| <= <Z>_w and |J_w| <= <Z>_w, Z = |F_0| + 2 alpha |V| + |J|."""
    rng = rng_for("31")
    ok, npt, rP, rH, rJ = True, 0, 0.0, 0.0, 0.0
    for T, bq, tq in low_and_random(rng, 12):
        F = Fields(T, bq, tq)
        S = F.S
        one = mpq(1)
        al = 1 / (1 + tq)
        F0 = [madd(eye(one), msc(al, Di)) for Di in F.D]
        with mp.workdps(40):
            Zl = [fro(a) + 2 * al * fro(Vi) + fro(Ji) for a, Vi, Ji in zip(F0, F.V, F.J)]
        laws = [node_law(S, k) for k in range(len(S.nodes))]
        for k in S.forks:
            k1, k2 = S.nodes[k]["kids"]
            laws.append(mix(node_law(S, k1), node_law(S, k2), mpq(rng.randint(1, 99), 100)))
        for law in laws:
            Ww, pw = law_mean(law, F.W), law_mean(law, F.chi)
            Sig = law_mean(law, [mm(msub(a, Ww), msub(a, Ww)) for a in F.W])
            ok &= mequal(Sig, msub(law_mean(law, [msc(c, a) for a, c in zip(F.W, F.chi)]), msc(pw, Ww)))
            ok &= tr(Sig) == pw * (1 - pw) and mequal(Sig, tp(Sig)) and sym_psd(Sig)
            if pw == 0:
                continue
            Vw = law_mean(law, F.V)
            ok &= mequal(Ww, msc(1 / pw, msub(msc(bq, Vw), Sig)))
            if pw >= mpq(1, 2):
                Pw = msc(al / (bq * pw), Sig)
                Hw = msub(law_mean(law, F0), msc(al / pw, Vw))
                ok &= mequal(law_mean(law, F.E), madd(Pw, Hw)) and sym_psd(Pw)
                ok &= frob2(Pw) <= ((1 - pw) / bq) ** 2
                with mp.workdps(40):
                    Zw = mp.fsum(mpf(p) * Zl[i] for i, p in law.items())
                    hw, jw = fro(Hw), fro(law_mean(law, F.J))
                    ok &= hw <= Zw * (1 + mp.mpf(10) ** -30) and jw <= Zw * (1 + mp.mpf(10) ** -30)
                    rH, rJ = max(rH, float(hw / Zw)), max(rJ, float(jw / Zw))
                if pw < 1:
                    rP = max(rP, math.sqrt(float(frob2(Pw))) / float((1 - pw) / bq))
                npt += 1
    return ok, f"exact rational (norms at 40 digits) at {npt} points with p_w >= 1/2 (nodes and v(lambda)): largest |P_w| b/(1-p_w) = {g(rP, 4)}, |H_w|/<Z>_w = {g(rH, 4)}, |J_w|/<Z>_w = {g(rJ, 4)}"



@item("32")
def item_32():
    """Lemma 14, The target: the singular values of cof E are the products of pairs of those of E, so in the phase sigma
    (Lambda = E^T E, q = 1 + |E|^2) |cof E|^2 <= 3 l1(Lambda) l2(Lambda) <= 3 q^2 l2(Lambda/q), with l2(Lambda/q) < 1/2. With
    f >= 1/2 and q_root <= 4: <|cof E| 1{|E|^2 >= R}>_chi <= (sqrt 3/f)<chi q l2(Lambda/q)^{1/2} 1{q >= R}> <= 8 sqrt 3 (delta0^{1/2} +
    P*(A)), and delta0 = (eps0/16 sqrt 3)^2, eps_1 = eps0/16 sqrt 3 turn eps0 < 8 sqrt 3 (delta0^{1/2} + P*(A)) into P*(A) > eps_1."""
    nr = np.random.default_rng(SEED)
    E = nr.normal(size=(100000, 3, 3)) * nr.lognormal(0, 2, size=(100000, 1, 1))
    sv = np.linalg.svd(E, compute_uv=False)
    svc = np.sort(np.linalg.svd(cofn(E), compute_uv=False), axis=1)[:, ::-1]
    pairs = np.sort(np.stack([sv[:, 0] * sv[:, 1], sv[:, 0] * sv[:, 2], sv[:, 1] * sv[:, 2]], 1), axis=1)[:, ::-1]
    dev = (np.abs(svc - pairs) / pairs[:, :1]).max()
    l = sv ** 2
    q = 1 + l.sum(1)
    c2 = (cofn(E) ** 2).sum((1, 2))
    r1 = (c2 / (3 * l[:, 0] * l[:, 1])).max()
    r2 = (3 * l[:, 0] * l[:, 1] / (3 * q ** 2 * l[:, 1] / q)).max()
    ok = dev < 1e-9 and r1 <= 1 + 1e-12 and r2 <= 1 and (l[:, 1] / q).max() < 0.5
    e0, P = sp.symbols("epsilon0 P", positive=True)
    s3 = sp.sqrt(3)
    d0, eps = (e0 / (16 * s3)) ** 2, e0 / (16 * s3)
    ok &= sp.simplify(s3 / R(1, 2) * 4 - 8 * s3) == 0
    ok &= sp.simplify(e0 / (8 * s3) - sp.sqrt(d0) - eps) == 0          # eps0 < 8 sqrt3 (sqrt d0 + P) iff P > eps
    rng = rng_for("32")
    worst = 0.0
    for _ in range(30):
        T, bq = small_b_trees(rng, 1, (3, 6))[0]
        S = Struct(T, mpq(1))
        b = float(bq)
        Ef = fields_np(S, 1 / b)
        w = np.array([float(x) for x, _ in S.leaves])
        chi = np.array([float(c) for _, c in S.leaves])
        J = ((b + chi) / (1 + b))[:, None, None] * Ef
        Lam = np.transpose(Ef, (0, 2, 1)) @ J
        ql = 1 + np.trace(Lam, axis1=1, axis2=2)
        l2 = np.sort(np.linalg.eigvalsh((Lam + np.transpose(Lam, (0, 2, 1))) / 2), axis=1)[:, ::-1][:, 1] / ql
        qroot = (w * ql).sum()
        f = (w * chi).sum()
        cof = np.sqrt((cofn(Ef) ** 2).sum((1, 2)))
        for Rr in np.quantile(ql, [0.2, 0.5, 0.8]):
            for d0v in (1e-4, 1e-2, 0.1):
                a1 = (w * chi * cof * ((Ef ** 2).sum((1, 2)) >= Rr)).sum() / f
                a2 = np.sqrt(3) / f * (w * chi * ql * np.sqrt(np.maximum(l2, 0)) * (ql >= Rr)).sum()
                Pt = (w * ql * ((ql >= Rr) & (l2 >= d0v))).sum() / qroot
                a3 = 8 * np.sqrt(3) * (np.sqrt(d0v) + Pt)
                ok &= a1 <= a2 * (1 + 1e-9) and a2 <= a3 * (1 + 1e-9)
                worst = max(worst, a2 / a3)
    return ok, (f"exact symbolic for the constants, 100000 random E: singular values of cof E deviate from the pair products by {g(dev)}, "
                f"max |cof E|^2/(3 l1 l2) = {g(r1, 6)}, max l2(Lambda/q) = {g((l[:, 1] / q).max(), 4)}, the chain on 30 float trees "
                f"(b down to 1e-4) at 9 (R, delta0) each: largest second/third = {g(worst, 4)}")


@item("33")
def item_33():
    """Lemma 14, Step 1: for a unit eigenvector u of l1(Lambda_w) and Pi = I - u (x) u, <tr(Pi Lambda Pi)>_w = l2(Lambda_w) +
    l3(Lambda_w) <= 2 rho q_w when l2(Lambda_w/q_w) <= rho, tr(Pi Lambda Pi) >= l2(Lambda) + l3(Lambda) for every unit u, and
    rho <= delta0 eps_1/32 gives 2 rho/delta0 <= eps_1/16."""
    nr = np.random.default_rng(SEED)
    A = nr.normal(size=(100000, 3, 3))
    Lam = A @ np.transpose(A, (0, 2, 1))
    u = nr.normal(size=(100000, 3))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    Pi = np.eye(3) - u[:, :, None] * u[:, None, :]
    trc = np.trace(Pi @ Lam @ Pi, axis1=1, axis2=2)
    ev, V = np.linalg.eigh(Lam)
    ok = (trc - ev[:, 0] - ev[:, 1] >= -1e-10 * ev[:, 2]).all()
    Pi1 = np.eye(3) - V[:, :, 2][:, :, None] * V[:, :, 2][:, None, :]
    dev = np.abs(np.trace(Pi1 @ Lam @ Pi1, axis1=1, axis2=2) - ev[:, 0] - ev[:, 1]).max() / ev[:, 2].max()
    ok &= dev < 1e-12
    d0, e = sp.symbols("delta0 epsilon", positive=True)
    ok &= sp.simplify(2 * (d0 * e / 32) / d0 - e / 16) == 0
    rng = rng_for("33")
    n = 0
    for _ in range(20):
        T, bq = small_b_trees(rng, 1, (3, 5))[0]
        F = Fields(T, bq, rng.choice(T_GRID))
        for v in F.S.forks:
            Lv = F.S.mean(F.Lam, v)
            Lf = np.array([[float(x) for x in row] for row in Lv])
            evv, Vv = np.linalg.eigh(Lf)
            P1 = np.eye(3) - np.outer(Vv[:, 2], Vv[:, 2])
            mean_c = sum(float(F.wt[i] / F.S.nodes[v]["w"]) * np.trace(P1 @ np.array([[float(x) for x in row] for row in F.Lam[i]]) @ P1)
                         for i in F.S.nodes[v]["leaves"])
            ok &= abs(mean_c - evv[0] - evv[1]) <= 1e-9 * (1 + evv[2])
            n += 1
    return ok, f"numerical on 100000 random positive semidefinite Lambda and unit u (equality at the top eigenvector to {g(dev)}), at {n} fork means of 20 trees, exact symbolic for the constant"


@item("34")
def item_34():
    """Lemma 14, Step 2 as printed: for 0 < eta <= rho/4, rho <= 1/2, P >= 0 with eigenvalues p1 >= p2 >= rho/eta - eta and |H| <= eta:
    m = e2(P + H) = e2(P) + ((tr P)I - P):H^T + e2(H) >= p1 p2 - 2 sqrt 3 p1 eta - eta^2 (the eigenvalues of (tr P)I - P lie in
    [0, 2 p1]) >= (rho/eta - eta)(rho/eta - 5 eta) - eta^2 >= rho^2/eta^2 - 6 rho >= rho^2/(4 eta^2), using eta^2 <= rho/8. Also the
    second singular value of E^T J is at most s2(E)|J|, and s2(P + H) <= p2 + |H|."""
    Pm = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"P{min(i, j)}{max(i, j)}"))
    Hm = sp.Matrix(3, 3, sp.symbols("h0:9"))
    ok = sp.expand(e2s(Pm + Hm) - e2s(Pm) - ((Pm.trace() * sp.eye(3) - Pm).T * Hm.T).trace() - e2s(Hm)) == 0
    rho, eta, p1, p2 = sp.symbols("rho eta p1 p2", positive=True)
    s = rho / eta - eta
    mid = s * (rho / eta - 5 * eta) - eta ** 2
    ok &= sp.expand(mid - (rho ** 2 / eta ** 2 - 6 * rho) - 4 * eta ** 2) == 0            # second step, margin 4 eta^2
    ok &= sp.expand(rho ** 2 / eta ** 2 - 6 * rho - rho ** 2 / (4 * eta ** 2) - R(3, 4) * rho / eta ** 2 * (rho - 8 * eta ** 2)) == 0
    # eta <= rho/4 and rho <= 1/2 give eta^2 <= rho^2/16 <= rho/32 <= rho/8
    ok &= sp.simplify((rho / 4) ** 2 - rho / 32 - rho * (rho - R(1, 2)) / 16) == 0
    # first step: p1 p2 - 2 sqrt3 p1 eta - eta^2 is increasing in p1 and p2 once p2 >= 2 sqrt3 eta, and s >= (1 + 2 sqrt3) eta
    rng = rng_for("34")
    worst_chain, worst_e2 = None, None
    for _ in range(20000):
        rq = mpq(rng.randint(1, 10 ** 6), 2 * 10 ** 6)
        eq = rq / 4 * mpq(rng.randint(1, 10 ** 6), 10 ** 6)
        sq = rq / eq - eq
        q2 = sq + mpq(rng.randint(0, 1000), 100) * rng.choice((0, 1))
        q1 = q2 + mpq(rng.randint(0, 1000), 100) * rng.choice((0, 1))
        lhs = q1 * q2 - 2 * mpq(173206, 100000) * q1 * eq - eq ** 2  # a lower bound for p1 p2 - 2 sqrt3 p1 eta - eta^2
        c1 = sq * (rq / eq - 5 * eq) - eq ** 2
        c2 = rq ** 2 / eq ** 2 - 6 * rq
        c3 = rq ** 2 / (4 * eq ** 2)
        ok &= sq > (1 + 2 * mpq(173206, 100000)) * eq and lhs >= c1 >= c2 >= c3 and eq ** 2 <= rq / 8
        m = float(c2 / c3)
        worst_chain = m if worst_chain is None else min(worst_chain, m)
    nr = np.random.default_rng(SEED)
    nn = 0
    for _ in range(40000):
        rv = nr.uniform(1e-3, 0.5)
        ev = nr.uniform(0.01, 1) * rv / 4
        Q, _ = np.linalg.qr(nr.normal(size=(3, 3)))
        lo = rv / ev
        pe = np.sort(np.concatenate([lo * (1 + nr.exponential(size=2)), nr.exponential(size=1) * lo * nr.uniform()]))[::-1]
        Pm_ = Q @ np.diag(pe) @ Q.T
        Hn = nr.normal(size=(3, 3))
        Hn *= ev * nr.uniform() / np.linalg.norm(Hn)
        A = Pm_ + Hn
        if np.linalg.svd(A, compute_uv=False)[1] <= rv / ev:
            continue
        m = e2n(A) / (rv ** 2 / (4 * ev ** 2))
        worst_e2 = m if worst_e2 is None else min(worst_e2, m)
        Tp = np.trace(Pm_) * np.eye(3) - Pm_
        evT = np.linalg.eigvalsh(Tp)
        ok &= evT.min() >= -1e-9 * pe[0] and evT.max() <= 2 * pe[0] * (1 + 1e-12)
        ok &= np.linalg.norm(Tp) <= 2 * np.sqrt(3) * pe[0] * (1 + 1e-12)
        nn += 1
    ok &= worst_e2 >= 1
    for _ in range(20000):
        Em, Jm = nr.normal(size=(3, 3)), nr.normal(size=(3, 3))
        s_EJ = np.linalg.svd(Em.T @ Jm, compute_uv=False)[1]
        ok &= s_EJ <= np.linalg.svd(Em, compute_uv=False)[1] * np.linalg.norm(Jm) * (1 + 1e-12)
        Pq = nr.normal(size=(3, 3)); Pq = Pq @ Pq.T
        Hq = nr.normal(size=(3, 3)) * nr.uniform()
        ok &= np.linalg.svd(Pq + Hq, compute_uv=False)[1] <= np.linalg.eigvalsh(Pq)[1] + np.linalg.norm(Hq) + 1e-9
    return ok, (f"exact symbolic identities, exact rational chain on 20000 random (rho, eta, p1, p2): smallest "
                f"(rho^2/eta^2 - 6 rho)/(rho^2/(4 eta^2)) = {g(worst_chain, 4)}, {nn} random (P, H) with s2(P+H) > rho/eta: "
                f"smallest e2(P+H)/(rho^2/(4 eta^2)) = {g(worst_e2, 4)}, 20000 random cases of the two singular value bounds")


@item("35")
def item_35():
    """Lemma 14, Step 3: if <Z>_w >= 2c then <Z 1{Z >= c}>_w >= <Z>_w/2, 2^{i+1} * 2 eta^{-1} 2^{-i/2} = (4/eta) 2^{i/2}, and
    summing the geometric series at each value of Z, sum_i a_i(eta) <= (28/eta^2)<Z^2>: the sum at a value Z is at most
    8(2 + sqrt 2) Z^2/eta^2, and 8(2 + sqrt 2) = 27.31 < 28."""
    i, eta, Zs = sp.symbols("i eta Z", positive=True)
    ok = sp.simplify(2 ** (i + 1) * 2 / eta * 2 ** (-i / 2) - 4 / eta * 2 ** (i / 2)) == 0
    K = sp.symbols("K", integer=True, nonnegative=True)
    geo = sp.summation(2 ** (sp.Symbol("j", integer=True) / sp.Integer(2)), (sp.Symbol("j", integer=True), 0, K))
    ok &= sp.simplify(geo - (2 ** ((K + 1) / sp.Integer(2)) - 1) / (sp.sqrt(2) - 1)) == 0
    const = sp.nsimplify(8 * sp.sqrt(2) / (sp.sqrt(2) - 1))
    ok &= sp.simplify(const - 8 * (2 + sp.sqrt(2))) == 0 and const < 28
    # the sum at Z: i runs over 2^{i/2} <= 2Z/eta, so with 2^{K/2} <= 2Z/eta the ratio to Z^2/eta^2 is
    # (4/eta) Z (2^{(K+1)/2} - 1)/(sqrt2 - 1) / (Z^2/eta^2) <= 8 sqrt2 (1 - 2^{-(K+1)/2})/(sqrt2 - 1)
    worst = 0.0
    for z in np.exp(np.linspace(np.log(0.5), np.log(1e8), 200001)):
        Kz = math.floor(2 * math.log2(2 * z)) if 2 * z >= 1 else -1
        ssum = sum(4 * 2 ** (j / 2) * z for j in range(Kz + 1))
        worst = max(worst, ssum / z ** 2)
    ok &= worst < 28
    nr = np.random.default_rng(SEED)
    for _ in range(2000):
        Zv = nr.exponential(size=50) * nr.lognormal(0, 1)
        wv = nr.dirichlet(np.ones(50))
        c = (wv * Zv).sum() / 2 * nr.uniform()
        ok &= (wv * Zv * (Zv >= c)).sum() >= (wv * Zv).sum() / 2 - 1e-12
    return ok, f"exact symbolic, sup over 200001 values of Z (eta = 1) of the sum over Z^2: {g(worst, 6)} (8(2 + sqrt 2) = {g(8 * (2 + math.sqrt(2)), 6)}), 2000 random laws for the half"


@item("36")
def item_36():
    """Lemma 14, Steps 4 and 5: c2 = 4 c1^2, q_* = 2^j >= 16 > 4 >= q_root, Step 2 at eta0 = rho/4 gives m_w >= 4 > 0, the removed
    probability eps_1/16 + 4 eps_1/8 = 9 eps_1/16 leaves 7 eps_1/16 > eps_1/4, Markov's bound (c2 + 4)/(c2 + 1 + rho^2/(4 eta^2)), and on stopped
    laminates with the rule q_w >= q_* or m_w <= -c2 - 1: every visited point has q_w <= q_* and m_w >= -c2 - 1, stops have equality in
    one, leaves reached without stopping have q < q_*, sum_tau pi(tau) q_tau m_tau/q_root = e2(I)/q_root = m_root <= 3, and
    m_tau + c2 + 1 >= 0 at every terminal point."""
    e, c1, rho = sp.symbols("epsilon c1 rho", positive=True)
    ok = sp.simplify(e / 16 + 4 * e / 8 - 9 * e / 16) == 0 and sp.simplify(e - 9 * e / 16 - 7 * e / 16) == 0 and R(7, 16) > R(1, 4)
    ok &= sp.simplify(rho ** 2 / (4 * (rho / 4) ** 2)) == 4 and 2 ** 4 > 4
    ok &= sp.simplify((2 * c1) ** 2 - 4 * c1 ** 2) == 0
    rng = rng_for("36")
    nst, ncase, nterm = 0, 0, 0
    for F, pts, conds, qstar, c2 in stopped_cases(rng, 10, "lemma14"):
        qroot = F.mean(F.q)
        ok &= qroot <= 4 < qstar and e2(eye(mpq(1))) / qroot > 0
        tot = 0
        for p in pts:
            law = p["law"]
            qw = law_mean(law, F.q)
            e2w = law_mean(law, [e2(a) for a in F.E])
            ok &= e2w == e2(law_mean(law, F.E))
            mw = e2w / qw
            ok &= qw <= qstar and mw >= -c2 - 1
            if p["kind"] == "stop":
                ok &= qw == qstar or mw == -c2 - 1
                nst += 1
            if p["kind"] == "leaf":
                ok &= qw < qstar and mw > -c2 - 1
            if p["kind"] != "fork":
                tot += p["pi"] * qw * mw
                ok &= mw + c2 + 1 >= 0
                nterm += 1
        ok &= tot / qroot == 3 / qroot <= 3
        # Markov on the terminal law pi(tau) q_tau/q_root
        for Kq in (mpq(1), mpq(10), mpq(100)):
            mass = sum(p["pi"] * law_mean(p["law"], F.q) for p in pts if p["kind"] != "fork"
                       and law_mean(p["law"], [e2(a) for a in F.E]) / law_mean(p["law"], F.q) >= Kq) / qroot
            ok &= mass <= (c2 + 4) / (c2 + 1 + Kq)
        ncase += 1
    return ok, f"exact symbolic for the numbers, exact rational on {ncase} random trees (b = 1/100) stopped by the rule of Step 5: {nterm} terminal points of which {nst} stops"


@item("37")
def item_37():
    """Section 4.6 (proof of Theorem 2): e2(Y) = (1+t)^2 e2(E) - 2(1+t) tr E + 3, e2(Y)^- <= 4|cof E| + 6|E| (from |e2(E)| <= sqrt 3 |cof E|,
    |tr E| <= sqrt 3 |E|, (1+t)^2 sqrt 3 < 4, 2(1+t) sqrt 3 < 6), and with Delta = delta/24, eps0 = delta/32, R >= (288/delta)^2,
    b < b0 <= min(kappa, 1/2, delta^2/9), kappa/b0 >= 2 + 2 R^{1/2}: |E| >= (|Y| - sqrt 3)/(1+t) >= R^{1/2} where |Y| > kappa/b,
    4 eps0 + 6 R^{-1/2} * 6 <= delta/8 + 36/R^{1/2} <= delta/4, <|E|^2>_chi <= <tr Lambda>/f <= 6, 3ta + 2 <= 5,
    delta/4 + 6 Delta = delta/2, and L - 2 delta - 3 b^{1/2} >= L - 3 delta. B <= 1 may be assumed since L < 1."""
    t = sp.symbols("t", positive=True)
    Em = sp.Matrix(3, 3, sp.symbols("e0:9", real=True))
    Y = (1 + t) * Em - sp.eye(3)
    ok = sp.expand(e2s(Y) - ((1 + t) ** 2 * e2s(Em) - 2 * (1 + t) * Em.trace() + 3)) == 0
    ok &= (R(3, 2) ** 2) ** 2 * 3 < 16 and (2 * R(3, 2)) ** 2 * 3 < 36          # (1+t)^2 sqrt3 < 4 and 2(1+t) sqrt3 < 6 for t < 1/2
    nr = np.random.default_rng(SEED)
    worst = 0.0
    for tv in (0.34, 0.4, 0.49):
        Ev = nr.normal(size=(100000, 3, 3)) * nr.lognormal(0, 2, size=(100000, 1, 1))
        Yv = (1 + tv) * Ev - np.eye(3)
        neg = np.maximum(-e2n(Yv), 0)
        bound = 4 * np.sqrt((cofn(Ev) ** 2).sum((1, 2))) + 6 * np.sqrt((Ev ** 2).sum((1, 2)))
        worst = max(worst, (neg / bound).max())
    ok &= worst <= 1
    d = sp.symbols("delta", positive=True)
    Delta, e0 = d / 24, d / 32
    Rmin = (288 / d) ** 2
    ok &= sp.simplify(4 * e0 - d / 8) == 0 and sp.simplify(36 / sp.sqrt(Rmin) - d / 8) == 0
    ok &= sp.simplify(d / 4 + 6 * Delta - d / 2) == 0 and sp.simplify(3 * sp.sqrt(d ** 2 / 9) - d) == 0
    ok &= (3 * t * (t - R(1, 3)) + 2).subs(t, R(1, 2)) <= 5
    rng = rng_for("37")
    for _ in range(20000):
        dq = mpq(rng.randint(1, 1000), 1000)
        Rq = (288 / dq) ** 2 * (1 + mpq(rng.randint(0, 100), 10))
        sR = math.sqrt(float(Rq))
        tq = mpq(rng.randint(334, 499), 1000)
        kap = mpq(rng.randint(1, 1000), 1000)
        b0 = min(kap, mpq(1, 2), dq * dq / 9, kap / (2 + 2 * mpq(math.ceil(sR))))
        bq = b0 * mpq(rng.randint(1, 999), 1000)
        ok &= (float(kap / bq) - math.sqrt(3)) / (1 + float(tq)) >= sR
        ok &= 4 * dq / 32 + 36 / sR <= float(dq) / 4 * (1 + 1e-12)
        ok &= 3 * math.sqrt(float(bq)) <= float(dq) * (1 + 1e-12)
    rng2 = rng_for("37b")
    for T, bq in small_b_trees(rng2, 10):
        F = Fields(T, bq, rng2.choice(T_GRID))
        ok &= F.mean_chi([frob2(Ei) for Ei in F.E]) <= F.mean([tr(Li) for Li in F.Lam]) / F.f <= 6
    return ok, f"exact symbolic, 300000 random E at t = 0.34, 0.4, 0.49: largest e2(Y)^-/(4|cof E| + 6|E|) = {g(worst, 4)}, 20000 random (delta, R, t, kappa, b), 10 trees for <|E|^2>_chi <= 6"



# =========================================================================== Section 5

@item("38")
def item_38():
    """(5.1): t = 1/(3 - Q) maps 0 < Q < 1 onto 1/3 < t < 1/2 (so Q = 3 - 1/t), and beta = L(t) + 2 t^2 H = L(t) + 2<e2(t U_alpha)>:
    the two conductivities read L(t) plus twice the mean signed area of t U_alpha."""
    Q, t = sp.symbols("Q t", positive=True)
    tt = 1 / (3 - Q)
    ok = tt.subs(Q, 0) == R(1, 3) and tt.subs(Q, 1) == R(1, 2) and sp.simplify(sp.diff(tt, Q) - 1 / (3 - Q) ** 2) == 0
    ok &= sp.simplify(3 - 1 / tt - Q) == 0
    U = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"u{min(i, j)}{max(i, j)}"))
    ok &= sp.expand(e2s(t * U) - t ** 2 * e2s(U)) == 0
    # a state keeps some eigenvalues of G: if its e2 (the sum of the products of pairs of kept values) is negative, it keeps a
    # negative and a positive one
    rng = rng_for("38")
    for _ in range(20000):
        gv = [mpq(rng.randint(-50, 50), rng.randint(1, 9)) for _ in range(3)]
        keep = [rng.randint(0, 1) for _ in range(3)]
        kept = [x for x, k in zip(gv, keep) if k]
        if e2(diag3([x * k for x, k in zip(gv, keep)])) < 0:
            ok &= min(kept) < 0 < max(kept)
    return ok, "exact symbolic, exact rational on 20000 random states for the remark after Proposition 15"


@item("39")
def item_39():
    """Section 5.1, the material: with S = h f0 (K - I)^{-1} (S = I for the pure phase sigma), layering with the phase 1 in
    proportion theta normal to n changes f0 to (1 - theta) f0 and S to S + h f0 theta n (x) n, so three layers removing the
    volume fractions b t pi_i give (5.2): f_alpha = 1 - b t tr P_alpha and K_alpha = I + h f_alpha (I + h b t P_alpha)^{-1},
    and <<tr P_alpha>> = 3 - Q = 1/t, <<f_alpha>> = 1 - b."""
    h, th, f0 = sp.symbols("h theta f0", positive=True)
    k = sp.symbols("k0:6")
    K = sp.Matrix([[k[0], k[1], k[2]], [k[1], k[3], k[4]], [k[2], k[4], k[5]]])
    nv = (0, 0, 1)
    Kl = [[K[i, j] for j in range(3)] for i in range(3)]
    Kn = sp.Matrix(laminate(Kl, [[1 if i == j else 0 for j in range(3)] for i in range(3)], nv, 1 - th))
    S_old = h * f0 * (K - sp.eye(3)).inv()
    S_new = h * (1 - th) * f0 * (Kn - sp.eye(3)).inv()
    ok = sp.simplify(S_new - S_old - h * f0 * th * sp.Matrix(3, 3, lambda i, j: nv[i] * nv[j])) == sp.zeros(3)
    ok &= sp.simplify(h * 1 * ((1 + h) * sp.eye(3) - sp.eye(3)).inv() - sp.eye(3)) == sp.zeros(3)
    b, t = sp.symbols("b t", positive=True)
    pis = sp.symbols("pi1:4", nonnegative=True)
    for order in itertools.permutations(range(3)):
        T = three_layer(list(pis), b, t, order)
        Kt = K_lam(T, 1 + h)
        fa = 1 - b * t * sum(pis)
        ok &= sp.simplify(volume_fraction(T) - fa) == 0
        ok &= all(sp.simplify(Kt[i][j] - ((1 + h * fa / (1 + h * b * t * pis[i])) if i == j else 0)) == 0 for i in range(3) for j in range(3))
    rng = rng_for("39")
    n = 0
    for _ in range(60):
        Rm = rational_rotation(rng)
        axes = [tuple(Rm[i][kk] for i in range(3)) for kk in range(3)]
        pv = [mpq(rng.randint(0, 3), rng.randint(1, 3)) * rng.choice((0, 1, 1)) for _ in range(3)]
        bq, tq = rng.choice([mpq(1, 100), mpq(1, 1000), mpq(1, 10000)]), rng.choice(T_GRID)
        hq = rng.choice([1 / bq, 2 / bq, mpq(rng.randint(1, 50), 7)])
        T = three_layer(pv, bq, tq, tuple(rng.sample(range(3), 3)), axes)
        P = mm(mm(Rm, diag3(pv)), tp(Rm))
        fa = 1 - bq * tq * sum(pv)
        Kf = madd(eye(mpq(1)), msc(hq * fa, inv(madd(eye(mpq(1)), msc(hq * bq * tq, P)))))
        ok &= volume_fraction(T) == fa and mequal(K_lam(T, 1 + hq), Kf)
        n += 1
    Qs = sp.symbols("Q", positive=True)
    trG, trU = 3, Qs
    ok &= sp.simplify((trG - trU) - 1 / (1 / (3 - Qs))) == 0 and sp.simplify(1 - b * (1 / (3 - Qs)) * (3 - Qs) - (1 - b)) == 0
    return ok, f"exact symbolic (the rule for any symmetric K, (5.2) for all 6 orders of the layers), exact rational on {n} cases with rational rotations, b down to 1e-4"


def rational_rotation(rng):
    """An exact rational rotation: the Cayley transform (I - A)^{-1}(I + A) of a rational skew A."""
    a, b_, c = (mpq(rng.randint(-30, 30), rng.randint(1, 12)) for _ in range(3))
    A = [[mpq(0), a, b_], [-a, mpq(0), c], [-b_, -c, mpq(0)]]
    I = eye(mpq(1))
    return mm(inv(msub(I, A)), madd(I, A))


def diag3(v):
    z = v[0] * 0
    return [[v[i] if i == j else z for j in range(3)] for i in range(3)]


@item("40")
def item_40():
    """Proposition 15, Step 2: with h b = c, Z_b = sigma K_alpha^{-1} = (I + ctP)(I + (bc/(b+c)) t (P - pI))^{-1}, Z_0 = I + ctP,
    dZ_b/db at 0 = t(I + ctP)(pI - P), (S1) gives (I + ctP)(I + ctU) = I + ctG, so with (1 - Gamma)G = I, (1 - Gamma)(Z_0 J_0) = I for
    J_0 = (I + ctU)/(1 + ct) (5.4), the field Z_0 J_0 = (I + ctG)/(1 + ct) (Section 1), and (1 + ct) J_0 = I + c (tU)."""
    b, c, t = sp.symbols("b c t", positive=True)
    pis = sp.symbols("pi1:4", nonnegative=True)
    p = sum(pis)
    ok = True
    for i in range(3):
        Kii = 1 + (c / b) * (1 - b * t * p) / (1 + c * t * pis[i])
        want = (1 + c * t * pis[i]) / (1 + (b * c / (b + c)) * t * (pis[i] - p))
        ok &= sp.simplify((1 + c / b) / Kii - want) == 0
        ok &= sp.simplify(want.subs(b, 0) - (1 + c * t * pis[i])) == 0
        ok &= sp.simplify(sp.diff(want, b).subs(b, 0) - t * (1 + c * t * pis[i]) * (p - pis[i])) == 0
    P = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"P{min(i, j)}{max(i, j)}"))
    U = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"U{min(i, j)}{max(i, j)}"))
    ok &= sp.expand((sp.eye(3) + c * t * P) * (sp.eye(3) + c * t * U) - (sp.eye(3) + c * t * (P + U)) - c ** 2 * t ** 2 * P * U) == sp.zeros(3)
    return ok, "exact symbolic (in the principal basis of P for Z_b, any symmetric P, U for the product, whose remainder c^2 t^2 PU vanishes by (S1))"


def model_Ndot(nr, m=12, k=10):
    """A finite model of Step 3: Omega = m points of equal weight, Gamma the orthogonal projection onto a random subspace of
    mean-zero vector fields of dimension k, Z_b = Z0 + b Z1 with Z0 >= I. Returns N_b at b = 0, J0, Jdot, Z0, Z1, basis."""
    n = 3 * m
    A = nr.normal(size=(n, k))
    for c in range(3):
        e = np.zeros(n); e[c::3] = 1.0
        A -= np.outer(e, e @ A) / m
    Gb, _ = np.linalg.qr(A)
    Kb = np.linalg.svd(np.eye(n) - Gb @ Gb.T)[0][:, :n - k]       # an orthonormal basis of the solenoidal fields
    def blocks():
        out = np.zeros((n, n))
        for i in range(m):
            Mi = nr.normal(size=(3, 3)); out[3 * i:3 * i + 3, 3 * i:3 * i + 3] = Mi @ Mi.T
        return out
    Z0 = np.eye(n) + blocks()
    Z1 = blocks() - blocks()
    Ec = np.zeros((n, 3))
    for c in range(3):
        Ec[c::3, c] = 1.0
    def solveJ(Zm, rhs):
        cf = np.linalg.solve(Kb.T @ Zm @ Kb, Kb.T @ rhs)
        return Kb @ cf
    return dict(n=n, m=m, Kb=Kb, Z0=Z0, Z1=Z1, Ec=Ec, solveJ=solveJ)


@item("41")
def item_41():
    """Proposition 15, Step 3: N_b = <<J_b^T Z_b J_b>>, so dN/db = -<<J_0^T Zdot J_0>>, N_0 = <<J_0>> = (1 - c/(3(1+ct))) I when
    <<U>> = (Q/3) I, Q = 3 - 1/t, tr[(I+ctU)(I+ctP)(pI-P)(I+ctU)] = 2p + 2ct(p tr U + e2(P)) + c^2 t^2 p |U|^2 when PU = 0,
    e2(G) = e2(P) + e2(U) + p tr U, <<e2(G)>> = 3 for G = I + D^2 psi, and (5.5)."""
    nr = np.random.default_rng(SEED)
    worst = 0.0
    for _ in range(50):
        Mo = model_Ndot(nr)
        mean = lambda F: F.reshape(Mo["m"], 3, -1).mean(0)
        J0 = Mo["solveJ"](Mo["Z0"], Mo["Ec"])
        Jd = Mo["solveJ"](Mo["Z0"], -Mo["Z1"] @ J0)
        N0 = mean(J0)
        N0q = J0.T @ Mo["Z0"] @ J0 / Mo["m"]
        Nd = mean(Jd)
        Ndq = -J0.T @ Mo["Z1"] @ J0 / Mo["m"]
        hh = 1e-6
        Jp = Mo["solveJ"](Mo["Z0"] + hh * Mo["Z1"], Mo["Ec"])
        Jm = Mo["solveJ"](Mo["Z0"] - hh * Mo["Z1"], Mo["Ec"])
        Nfd = (mean(Jp) - mean(Jm)) / (2 * hh)
        worst = max(worst, np.abs(N0 - N0q).max(), np.abs(Nd - Ndq).max(), np.abs(Nfd - Ndq).max() * 1e-3)
    ok = worst < 1e-7
    c, t, Qs = sp.symbols("c t Q", positive=True)
    ok &= sp.simplify(((1 + c * t * (3 - 1 / t) / 3) / (1 + c * t)) - (1 - c / (3 * (1 + c * t)))) == 0
    l = sp.symbols("ell")
    p1, p2, p3 = sp.symbols("p1:4")
    u = sp.symbols("u0:6")
    I = sp.eye(3)
    full = sp.Matrix([[u[0], u[1], u[2]], [u[1], u[3], u[4]], [u[2], u[4], u[5]]])
    for P, U in [(sp.diag(p1, p2, p3), sp.zeros(3)), (sp.diag(p1, p2, 0), sp.diag(0, 0, u[0])),
                 (sp.diag(p1, 0, 0), sp.Matrix([[0, 0, 0], [0, u[0], u[1]], [0, u[1], u[2]]])), (sp.zeros(3), full)]:
        p = P.trace()
        lhs = ((I + l * U) * (I + l * P) * (p * I - P) * (I + l * U)).trace()
        ok &= (P * U) == sp.zeros(3) and sp.expand(lhs - (2 * p + 2 * l * (p * U.trace() + e2s(P)) + l ** 2 * p * fros(U))) == 0
        ok &= sp.expand(e2s(P + U) - (e2s(P) + e2s(U) + p * U.trace())) == 0
    Pm = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"P{min(i, j)}{max(i, j)}"))
    Um = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"U{min(i, j)}{max(i, j)}"))
    ok &= sp.expand(e2s(Pm + Um) - e2s(Pm) - e2s(Um) - Pm.trace() * Um.trace() + (Pm * Um).trace()) == 0
    # (5.5): (1+ct)^2 tr Ndot = -t <<tr[...]>> with <<p>> = 1/t and <<p tr U + e2(P)>> = <<e2(G) - e2(U)>> = 3 - H
    H, Sg = sp.symbols("H Sigma")
    rhs = -t * (2 / t + 2 * c * t * (3 - H) + c ** 2 * t ** 2 * Sg)
    ok &= sp.expand(rhs - (-2 - 2 * c * t ** 2 * (3 - H) - c ** 2 * t ** 3 * Sg)) == 0
    rng = rng_for("41")
    worst_e2 = 0.0
    for _ in range(4):
        psi = trig_field(rng, 16, 3, 10)
        Hs = hessian_fft(psi)
        G = np.eye(3)[None, None, None] + np.moveaxis(Hs, (0, 1), (-2, -1))
        worst_e2 = max(worst_e2, abs(e2n(G).mean() - 3), np.abs(np.trace(G, axis1=-2, axis2=-1).mean() - 3))
    ok &= worst_e2 < 1e-10
    return ok, (f"finite model (50 random Gamma, Z_b): worst deviation {g(worst)} in N_0 = <<J0^T Z0 J0>> and Ndot, exact symbolic "
                f"for N_0, the trace expansion (every rank of P), e2(G) and (5.5), FFT on 4 random trigonometric psi: |<<e2(G)>> - 3| <= {g(worst_e2)}")


def hessian_fft(psi):
    """The Hessian D^2 psi of a periodic grid function (period 1), spectrally: shape (3, 3, n, n, n)."""
    n = psi.shape[0]
    k = 2 * np.pi * np.fft.fftfreq(n, 1.0 / n)
    K = np.stack(np.meshgrid(k, k, k, indexing="ij"))
    ph = np.fft.fftn(psi)
    return np.array([[np.real(np.fft.ifftn(-K[a] * K[c] * ph)) for c in range(3)] for a in range(3)])


@item("42")
def item_42():
    """Proposition 15, Step 4: tr N_b/3 and 3/tr(N_b^{-1}) both equal n0 + b tr Ndot/3 + O(b^2), M_c = b(s_c - 1)/(c(1-b)) =
    ((1 + b/c) s_c/sigma_c - b/c)/(1 - b) = n0 + b(tr Ndot/3 + n0 + (n0 - 1)/c) + O(b^2) = 1 - c/(3(1+ct)) + b(c beta + c^2 B0)/(3(1+ct)^2)
    + O(b^2) with B0 = t^2(Q - t <<p|U|^2>>), using Q = 3 - 1/t and t(5 - 1/t - 6t) = L(t), then in (1.1) the order one cancels, B0
    cancels, and B_t = 2(beta + B0) - (beta + 2 B0) + O(b) = beta + O(b)."""
    b, c, t, s, H, Sg, n0, nd = sp.symbols("b c t s H Sigma n0 nd")
    ok = sp.simplify(b * (s - 1) / (c * (1 - b)) - ((1 + b / c) * s / (1 + c / b) - b / c) / (1 - b)) == 0
    N = sp.diag(n0 + b * sp.Symbol("d1"), n0 + b * sp.Symbol("d2"), n0 + b * sp.Symbol("d3"))
    trd = sp.Symbol("d1") + sp.Symbol("d2") + sp.Symbol("d3")
    ok &= sp.simplify(sp.series(3 / (N.inv().trace()), b, 0, 2).removeO() - (n0 + b * trd / 3)) == 0
    Mser = sp.series(((1 + b / c) * (n0 + b * nd) - b / c) / (1 - b), b, 0, 2).removeO()
    ok &= sp.simplify(Mser - (n0 + b * (nd + n0 + (n0 - 1) / c))) == 0
    L = (3 * t - 1) * (1 - 2 * t)
    ok &= sp.expand(t * (5 - 1 / t - 6 * t) - L) == 0
    D = 1 + c * t
    A0 = 1 - c / (3 * D)
    trNd = (-2 - 2 * c * t ** 2 * (3 - H) - c ** 2 * t ** 3 * Sg) / D ** 2
    beta, B0 = L + 2 * t ** 2 * H, t ** 2 * ((3 - 1 / t) - t * Sg)
    ok &= sp.simplify(trNd / 3 + A0 + (A0 - 1) / c - (c * beta + c ** 2 * B0) / (3 * D ** 2)) == 0
    bt, B0s = sp.symbols("beta B0")
    def m(cc):
        Dc = 1 + cc * t
        return 1 - cc / (3 * Dc) + b * (cc * bt + cc ** 2 * B0s) / (3 * Dc ** 2)
    Bsc = (1 - 6 * (1 + t) ** 2 * (1 - m(1)) + R(3, 2) * (1 + 2 * t) ** 2 * (1 - m(2))) / b
    ok &= sp.simplify(Bsc - bt) == 0
    ok &= sp.simplify(-6 * (1 + t) ** 2 * (-(bt + B0s) / (3 * (1 + t) ** 2)) - 2 * (bt + B0s)) == 0
    ok &= sp.simplify(R(3, 2) * (1 + 2 * t) ** 2 * (-(2 * bt + 4 * B0s) / (3 * (1 + 2 * t) ** 2)) + (bt + 2 * B0s)) == 0
    return ok, "exact symbolic: with these M_c the score is exactly beta, so the O(b^2) terms of M_c give B_t = beta + O(b)"


@item("43")
def item_43():
    """Proposition 15 on laminates with psi = 0 (G = I): the states of Section 5.1 joined by local laminates obeying (S2) give
    B_t -> beta = L + 2 t^2 H with |B_t - beta| <= C b: (i) U in {0, diag(1,0,0)} (H = 0, beta = L), (ii) U in {diag(1,1,0),
    diag(1,0,1), diag(0,1,1), 0} with weights q, q, q, 1 - 3q, q = Q/6 (H = 3q)."""
    ok, rows, worst = True, [], 0.0
    for case in ("i", "ii"):
        for tq in (mpq(9, 25), mpq(2, 5), mpq(9, 20)):
            Q = 3 - 1 / tq
            lim = Lq(tq) + (0 if case == "i" else 2 * tq ** 2 * 3 * (Q / 6))
            Bs, bs = [], (mpq(1, 100), mpq(1, 1000), mpq(1, 10000))
            for bq in bs:
                T = c7_tree(case, bq, tq)
                ok &= volume_fraction(T) == 1 - bq
                Bs.append(tree_B(T, bq, tq))
            slopes = [(B - lim) / bq for B, bq in zip(Bs, bs)]
            ok &= abs(slopes[2] - slopes[1]) < mpq(2, 100) * abs(slopes[2]) + mpq(1, 10 ** 6)
            worst = max(worst, max(abs(float(sl)) for sl in slopes))
            extrap = (10 * Bs[2] - Bs[1]) / 9
            ok &= abs(extrap - lim) < mpq(1, 10 ** 6) * lim
            rows.append(f"({case}) t={g(tq)}: B_t = {g(Bs[2], 8)} at b = 1e-4, beta = {g(lim, 8)}")
    return ok, f"exact rational at b = 1e-2, 1e-3, 1e-4: |B_t - beta|/b <= {g(worst, 4)}, " + ", ".join(rows)



def rule_a(law, agree_axes=(0, 1, 2)):
    """The local laminate of Rule A (Section 5.3) for a law on 0/1 triples (states, all weights positive): take two states
    s, s' with weights w, w', give the two children the weight w + w' on s or on s' and the parent's weights on the other
    states, with proportions w/(w + w') and w'/(w + w'), normal an axis on which s and s' agree, and repeat in each child.
    Returns ('leaf', s) or ('fork', axis, proportion, first, second)."""
    st = sorted(law)
    if len(st) == 1:
        return ("leaf", st[0])
    s, s2 = st[0], st[1]
    w, w2 = law[s], law[s2]
    axis = next(k for k in agree_axes if s[k] == s2[k])
    c1 = {k: v for k, v in law.items() if k != s2}
    c1[s] = w + w2
    c2 = {k: v for k, v in law.items() if k != s}
    c2[s2] = w + w2
    return ("fork", axis, w / (w + w2), rule_a(c1, agree_axes), rule_a(c2, agree_axes))


def rule_b(th1, law23):
    """Rule B: iota_1 = 1 with probability th1, independent of (iota_2, iota_3) with the law law23, the first fork separates
    iota_1 (normal e2), the forks below separate (iota_2, iota_3) as in Rule A (normal e1)."""
    def below(i1):
        return rule_a({(i1,) + k: v for k, v in law23.items() if v != 0}, agree_axes=(0,))
    if th1 == 1:
        return below(1)
    if th1 == 0:
        return below(0)
    return ("fork", 1, th1, below(1), below(0))


def local_forks(T):
    return 0 if T[0] == "leaf" else 1 + local_forks(T[3]) + local_forks(T[4])


def local_law(T):
    if T[0] == "leaf":
        return {T[1]: mpq(1)}
    out = {}
    for share, sub in ((T[2], T[3]), (1 - T[2], T[4])):
        for k, v in local_law(sub).items():
            out[k] = out.get(k, 0) + share * v
    return out


def local_s2(T, gvals):
    """(S2): at every fork the means of U_iota = diag(iota_i g_i) over the two children differ on the normal axis by zero."""
    if T[0] == "leaf":
        return True
    m = [sum(v * k[T[1]] for k, v in local_law(sub).items()) * gvals[T[1]] for sub in (T[3], T[4])]
    return m[0] == m[1] and local_s2(T[3], gvals) and local_s2(T[4], gvals)


def to_lam(T, leaf):
    """A local laminate of states as a tree of lam.py, each state replaced by leaf(state)."""
    if T[0] == "leaf":
        return leaf(T[1])
    e = tuple(1 if k == T[1] else 0 for k in range(3))
    return (e, T[2], to_lam(T[3], leaf), to_lam(T[4], leaf))


@item("44")
def item_44():
    """Section 5.1, Laminates attain L(t): with psi = 0 (G = I) the four states 0, e1 (x) e1, e2 (x) e2, e3 (x) e3 with weights 1 - Q,
    Q/3, Q/3, Q/3 joined by Rule A are selection data with H = 0, the material is one laminate of fraction 1 - b, and
    B_t = L(t) + O(b) with t = 1/(3 - Q)."""
    ok, rows, worst = True, [], 0.0
    for Q in (mpq(1, 10), mpq(1, 2), mpq(9, 10)):
        tq = 1 / (3 - Q)
        law = {(0, 0, 0): 1 - Q, (1, 0, 0): Q / 3, (0, 1, 0): Q / 3, (0, 0, 1): Q / 3}
        loc = rule_a(law)
        ok &= local_law(loc) == law and local_s2(loc, (1, 1, 1)) and local_forks(loc) == 7
        ok &= sum(v * sum(k) for k, v in law.items()) / 3 == Q / 3                      # <<U>> = (Q/3) I
        ok &= sum(v * e2(diag3([mpq(x) for x in k])) for k, v in law.items()) == 0      # H = 0
        sl = []
        for bq in (mpq(1, 100), mpq(1, 1000), mpq(1, 10000)):
            T = to_lam(loc, lambda s: state_tree(s, bq, tq))
            ok &= volume_fraction(T) == 1 - bq
            sl.append((tree_B(T, bq, tq) - Lq(tq)) / bq)
        ok &= abs(sl[2] - sl[1]) < mpq(2, 100) * abs(sl[2]) + mpq(1, 10 ** 6)
        worst = max(worst, max(abs(float(x)) for x in sl))
        rows.append(f"Q={g(Q)} (t={g(tq, 4)}): (B_t - L)/b = {g(sl[0], 4)}, {g(sl[1], 4)}, {g(sl[2], 4)}")
    return ok, f"exact rational at b = 1e-2, 1e-3, 1e-4, local laminate of 7 forks: " + ", ".join(rows)


# --------------------------------------------------------------------------- Lemma 16

def G_of_R(R_):
    """G from R = D^2 w = [[w_xx, d^T], [d, B]] (sympy 3x3), by (5.6)."""
    wxx, d, Bm = R_[0, 0], R_[1:, 0], R_[1:, 1:]
    Bi = Bm.inv()
    G = sp.zeros(3)
    G[0, 0] = -wxx + (d.T * Bi * d)[0, 0]
    G[0, 1:] = -(d.T * Bi)
    G[1:, 0] = -(Bi * d)
    G[1:, 1:] = Bi
    return G


@item("45")
def item_45():
    """Lemma 16, Step 1: the function under the minimum is w - y.q plus terms free of q, Phi = psi + (x^2 + |y|^2)/2 =
    max_q(y.q - w), (5.6) (G is the Hessian of Phi, its quadratic form, det G = -w_xx/det B), dx dy = det B dx dq, psi(20z)/400 has the
    same Hessian, -w_xx >= g1 when g1 >= 0, the quadratic form of G is max_m 2 l.m - (v,m).D^2 w (v,m) at m = B^{-1}(l - dv), and a
    change -eps D of D^2 w changes G at the rate Theta^T D Theta, Theta(v,l) = (v, B^{-1}(l - dv))."""
    x, y1, y2, q1, q2 = sp.symbols("x y1 y2 q1 q2", real=True)
    wf = sp.Function("w")(x, q1, q2)
    inner = R(1, 2) * ((q1 - y1) ** 2 + (q2 - y2) ** 2) + wf + x ** 2 / 2 - (q1 ** 2 + q2 ** 2) / 2
    ok = sp.expand(inner - (wf - y1 * q1 - y2 * q2) - (y1 ** 2 + y2 ** 2 + x ** 2) / 2) == 0
    wxx, d1, d2, b11, b12, b22, v, l1, l2 = sp.symbols("wxx d1 d2 b11 b12 b22 v l1 l2", real=True)
    Rm = sp.Matrix([[wxx, d1, d2], [d1, b11, b12], [d2, b12, b22]])
    G = G_of_R(Rm)
    Bi = Rm[1:, 1:].inv()
    vec = sp.Matrix([v, l1, l2])
    ld = sp.Matrix([l1, l2]) - sp.Matrix([d1, d2]) * v
    qf = -wxx * v ** 2 + (ld.T * Bi * ld)[0, 0]
    ok &= sp.simplify((vec.T * G * vec)[0, 0] - qf) == 0 and sp.simplify(G.det() + wxx / Rm[1:, 1:].det()) == 0
    m1, m2 = sp.symbols("m1 m2", real=True)
    mv_ = sp.Matrix([v, m1, m2])
    fm = 2 * (l1 * m1 + l2 * m2) - (mv_.T * Rm * mv_)[0, 0]
    mstar = Bi * ld
    ok &= all(sp.simplify(sp.diff(fm, mm_).subs({m1: mstar[0], m2: mstar[1]})) == 0 for mm_ in (m1, m2))
    ok &= sp.simplify(fm.subs({m1: mstar[0], m2: mstar[1]}) - qf) == 0
    Jac = sp.Matrix([[1, 0, 0], [sp.diff(wf, q1, x), sp.diff(wf, q1, q1), sp.diff(wf, q1, q2)], [sp.diff(wf, q2, x), sp.diff(wf, q2, q1), sp.diff(wf, q2, q2)]])
    ok &= sp.simplify(Jac.det() - (sp.diff(wf, q1, q1) * sp.diff(wf, q2, q2) - sp.diff(wf, q1, q2) ** 2)) == 0
    z = sp.symbols("z0:3", real=True)
    av = sp.symbols("a0:3", real=True)
    pf = sp.sin(av[0]) * sp.cos(2 * av[1]) + av[0] * av[2] ** 3 + sp.exp(av[1] - av[2])
    sc = pf.subs({av[k]: 20 * z[k] for k in range(3)}, simultaneous=True) / 400
    ok &= all(sp.simplify(sp.diff(sc, z[i], z[j]) - sp.diff(pf, av[i], av[j]).subs({av[k]: 20 * z[k] for k in range(3)}, simultaneous=True)) == 0
              for i in range(3) for j in range(3))
    mm_s = sp.symbols("m0:6")
    Dm = sp.Matrix([[mm_s[0], mm_s[1], mm_s[2]], [mm_s[1], mm_s[3], mm_s[4]], [mm_s[2], mm_s[4], mm_s[5]]])
    lam_ = sp.symbols("lam")
    dG = sp.diff(G_of_R(Rm - lam_ * Dm), lam_).subs(lam_, 0)
    Th = sp.zeros(3)
    Th[0, 0] = 1
    Th[1:, 0] = -Bi * Rm[1:, 0]
    Th[1:, 1:] = Bi
    ok &= sp.simplify(dG - Th.T * Dm * Th) == sp.zeros(3)
    Gf = sp.lambdify((wxx, d1, d2, b11, b12, b22), G, "numpy")
    nr = np.random.default_rng(SEED)
    nn = 0
    for _ in range(20000):
        Bm_ = nr.normal(size=(2, 2)); Bm_ = Bm_ @ Bm_.T + 0.05 * np.eye(2)
        dv = nr.normal(size=2)
        wv = nr.normal() * 2
        Gv = np.array(Gf(wv, dv[0], dv[1], Bm_[0, 0], Bm_[0, 1], Bm_[1, 1]), dtype=float)
        g1 = np.linalg.eigvalsh(Gv)[0]
        if g1 >= 0:
            ok &= -wv >= g1 - 1e-9 * (1 + abs(g1))
            nn += 1
    return ok, f"exact symbolic, {nn} random D^2 w with g1 >= 0 for -w_xx >= g1"


def g3_model():
    """The background potential w0 of Lemma 16, Step 2, as numpy functions of (x, phi1, phi2), phi_i = M q_i: returns H = G - I."""
    s = sp.symbols("s", real=True)
    xi_mid = sp.exp(-1 / (2 - s)) / (sp.exp(-1 / (2 - s)) + sp.exp(-1 / (s - 1)))      # a smooth cut-off on 1 < s < 2
    f0, f1, f2 = (sp.lambdify(s, sp.diff(xi_mid, s, k), "numpy") for k in range(3))

    def zeta(x, k=0):
        ax = np.abs(x)
        out = np.zeros_like(x, dtype=float)
        if k == 0:
            out[ax <= 1] = 1.0
        mid = (ax > 1) & (ax < 2)
        if mid.any():
            out[mid] = (f0, f1, f2)[k](ax[mid]) * (np.sign(x[mid]) ** k)
        return out

    def H(x, p1, p2, M):
        z0, z1, z2 = zeta(x, 0), zeta(x, 1), zeta(x, 2)
        a = [(0.4 + x / 25) * z0, (0.4 - x / 25) * z0]
        a1 = [z0 / 25 + (0.4 + x / 25) * z1, -z0 / 25 + (0.4 - x / 25) * z1]
        a2 = [2 * z1 / 25 + (0.4 + x / 25) * z2, -2 * z1 / 25 + (0.4 - x / 25) * z2]
        c1, c2 = np.cos(p1), np.cos(p2)
        rpp = np.where(np.abs(x) <= 1, 0.0, -10.0 / 9.0)
        wxx = rpp + (a2[0] * c1 + a2[1] * c2) / M ** 2
        d = [-a1[0] * np.sin(p1) / M, -a1[1] * np.sin(p2) / M]
        Bi = [1 / (1 - a[0] * c1), 1 / (1 - a[1] * c2)]
        G = np.zeros(x.shape + (3, 3))
        G[..., 0, 0] = -wxx + Bi[0] * d[0] ** 2 + Bi[1] * d[1] ** 2
        G[..., 0, 1] = G[..., 1, 0] = -Bi[0] * d[0]
        G[..., 0, 2] = G[..., 2, 0] = -Bi[1] * d[1]
        G[..., 1, 1] = Bi[0]
        G[..., 2, 2] = Bi[1]
        return G - np.eye(3), (c1, c2, a)
    return H


@item("46")
def item_46():
    """Lemma 16, Step 2: cos(M q) with M = pi N/10 has period 20/N, r = 0 on [-1, 1], r = -(5/9)(|x| - 1)^2 on 1 <= |x| <= 10 has
    r'' = -10/9 there, 1 + r'' is even with mean zero over a period, and r + x^2/2 extends with period 20 in W^{2,inf}, a_{1,2} =
    (2/5 +- x/25) zeta lie in [0, 12/25], B = diag(1 - a_i cos M q_i) lies between 13/25 I and 37/25 I, d = w_qx = -M^{-1}(a_i' sin M q_i),
    w_{0,xx} = 0 in the slab and = -10/9 + O(M^{-2}) outside, c_i = a_i cos/(1 - a_i cos) in [-12/37, 12/13], (5.7): in the slab
    the nonzero eigenvalues of G are those of B^{-1/2}(I + d d^T)B^{-1/2} >= B^{-1} >= (25/37) I, so lambda_1 = -1, lambda_2, lambda_3 >=
    -12/37 and lambda_2 lambda_3 = F_0, outside the slab H is within O(1/M) of diag(1/9, c1, c2)."""
    x, q, N, q1, q2 = sp.symbols("x q N q1 q2", real=True)
    Mm = sp.pi * N / 10
    ok = sp.simplify(sp.cos(Mm * (q + 20 / N)) - sp.cos(Mm * q)) == 0
    r = -R(5, 9) * (x - 1) ** 2                     # on 1 <= x <= 10, and r is even
    ok &= sp.diff(r, x, 2) == -R(10, 9) and r.subs(x, 1) == 0 and sp.diff(r, x).subs(x, 1) == 0
    per = r + x ** 2 / 2                            # at x = 10 against x = -10 (by evenness): equal values, equal first derivatives
    ok &= sp.diff(per, x).subs(x, 10) == 0 and sp.diff(per, x, 2).subs(x, 10) == 1 - R(10, 9)
    ok &= (2 * 1 + 18 * (1 - R(10, 9))) == 0          # integral of 1 + r'' over a period [-10, 10]
    ok &= R(2, 5) + R(2, 25) == R(12, 25) and R(2, 5) - R(2, 25) == R(8, 25)
    u = sp.symbols("u")
    cu = u / (1 - u)
    ok &= 1 - R(12, 25) == R(13, 25) and 1 + R(12, 25) == R(37, 25)
    ok &= cu.subs(u, -R(12, 25)) == -R(12, 37) and cu.subs(u, R(12, 25)) == R(12, 13) and sp.simplify(sp.diff(cu, u) - 1 / (1 - u) ** 2) == 0
    ok &= 1 / R(37, 25) - 1 == -R(12, 37)
    af = [sp.Function("a1")(x), sp.Function("a2")(x)]
    w0 = sp.Function("r")(x) + (q1 ** 2 + q2 ** 2) / 2 + (af[0] * sp.cos(Mm * q1) + af[1] * sp.cos(Mm * q2)) / Mm ** 2
    ok &= sp.simplify(sp.diff(w0, q1, x) + sp.diff(af[0], x) * sp.sin(Mm * q1) / Mm) == 0
    ok &= sp.simplify(sp.diff(w0, q1, q1) - (1 - af[0] * sp.cos(Mm * q1))) == 0
    lam_, b1, b2, d1, d2 = sp.symbols("lambda b1 b2 d1 d2", positive=True)
    Rm = sp.Matrix([[0, d1, d2], [d1, b1, 0], [d2, 0, b2]])
    Nm = sp.diag(1 / b1, 1 / b2) * (sp.eye(2) + sp.Matrix([d1, d2]) * sp.Matrix([[d1, d2]]))
    ok &= sp.simplify((lam_ * sp.eye(3) - G_of_R(Rm)).det() - lam_ * (lam_ * sp.eye(2) - Nm).det()) == 0
    Bh = sp.diag(1 / sp.sqrt(b1), 1 / sp.sqrt(b2))
    ok &= sp.simplify((Nm - sp.eye(2)).det() - (Bh * (sp.eye(2) + sp.Matrix([d1, d2]) * sp.Matrix([[d1, d2]])) * Bh - sp.eye(2)).det()) == 0
    Hf = g3_model()
    rep = []
    for Nv in (50, 200):
        M = np.pi * Nv / 10
        xs = np.linspace(1.0001, 10, 400)
        ph = np.linspace(0, np.pi, 61)
        X, P1, P2 = np.meshgrid(xs, ph, ph, indexing="ij")
        Hm, (c1, c2, a) = Hf(X, P1, P2, M)
        diag = np.zeros_like(Hm)
        diag[..., 0, 0] = 1 / 9
        diag[..., 1, 1] = a[0] * c1 / (1 - a[0] * c1)
        diag[..., 2, 2] = a[1] * c2 / (1 - a[1] * c2)
        dev = np.abs(Hm - diag).max()
        Xs, Q1, Q2 = np.meshgrid(np.linspace(0, 1, 101), ph, ph, indexing="ij")
        Hs, _ = Hf(Xs, Q1, Q2, M)
        ev = np.linalg.eigvalsh(Hs)
        ok &= np.abs(ev[..., 0] + 1).max() < 1e-9 and ev[..., 1].min() >= -12 / 37 - 1e-12
        rep.append(f"N={Nv}: M max|H - diag(1/9, c1, c2)| = {M * dev:.3g} outside, in the slab |lambda_1 + 1| <= {np.abs(ev[..., 0] + 1).max():.1g}, min lambda_2 = {ev[..., 1].min():.4f}")
    return ok, "exact symbolic, the model on grids for N = 50, 200: " + ", ".join(rep)


@item("47")
def item_47():
    """Lemma 16, Step 3, the numbers: (B1) 12/37 < 4/9, for (B3) the products of two diagonal entries of diag(1/9, c1, c2) are at most
    (1/9)(12/13), or (12/37)^2 when c1, c2 < 0, or by (5.8) c1 c2 <= a1 a2/((1-a1)(1-a2)) <= ((2/5)^2 - (x/25)^2)/((3/5)^2 - (x/25)^2) when
    c1, c2 >= 0, which for |x| >= 1 is at most 99/224 < 4/9 (its value at |x| = 1), the diagonal entries of G outside the slab are at least
    25/37, for (B2) F_0 = c1 c2 at d = 0, F_0 is even in d, c1 c2 <= 4/9 with equality only at x = 0, cos phi_1 = cos phi_2 = 1, where its
    Hessian in (x, phi_1, phi_2) is diag(-2/405, -20/27, -20/27)."""
    x, p1, p2, zt, cs = sp.symbols("x phi1 phi2 zeta c", real=True)
    ok = R(12, 37) < R(4, 9) and R(1, 9) * R(12, 13) < R(4, 9) and R(12, 37) ** 2 < R(4, 9) and R(99, 224) < R(4, 9)
    a1, a2 = R(2, 5) + x / 25, R(2, 5) - x / 25
    prof = (R(4, 25) - (x / 25) ** 2) / (R(9, 25) - (x / 25) ** 2)
    ok &= sp.simplify(a1 * a2 / ((1 - a1) * (1 - a2)) - prof) == 0 and prof.subs(x, 1) == R(99, 224)
    uu = sp.symbols("u", nonnegative=True)
    ok &= sp.simplify(sp.diff((R(4, 25) - uu) / (R(9, 25) - uu), uu) + R(1, 5) / (R(9, 25) - uu) ** 2) == 0     # decreasing in x^2
    # monotone in zeta in [0, 1]: d/dzeta of zeta^2 A/(1 - 4 zeta/5 + zeta^2 A), A = a1 a2 at zeta = 1, is 2 zeta A (1 - 2 zeta/5)/den^2
    A = sp.symbols("A", positive=True)
    fz = zt ** 2 * A / (1 - 4 * zt / 5 + zt ** 2 * A)
    ok &= sp.simplify(sp.diff(fz, zt) - 2 * zt * A * (1 - 2 * zt / 5) / (1 - 4 * zt / 5 + zt ** 2 * A) ** 2) == 0
    ok &= sp.simplify((zt * a1) * (zt * a2) - zt ** 2 * (R(4, 25) - (x / 25) ** 2)) == 0
    ok &= sp.simplify((1 - zt * a1) * (1 - zt * a2) - (1 - 4 * zt / 5 + zt ** 2 * (R(4, 25) - (x / 25) ** 2))) == 0
    ac = sp.symbols("a", positive=True)
    ok &= sp.simplify(sp.diff(ac * cs / (1 - ac * cs), cs) - ac / (1 - ac * cs) ** 2) == 0      # c_i increasing in cos
    ok &= R(10, 9) >= R(25, 37) and 1 / (1 + R(12, 25)) == R(25, 37)
    C1 = a1 * sp.cos(p1) / (1 - a1 * sp.cos(p1))
    C2 = a2 * sp.cos(p2) / (1 - a2 * sp.cos(p2))
    F = C1 * C2
    o = {x: 0, p1: 0, p2: 0}
    hess = [[sp.simplify(sp.diff(F, a, bb).subs(o)) for bb in (x, p1, p2)] for a in (x, p1, p2)]
    ok &= hess == [[-R(2, 405), 0, 0], [0, -R(20, 27), 0], [0, 0, -R(20, 27)]] and F.subs(o) == R(4, 9)
    b1, b2, d1, d2 = sp.symbols("b1 b2 d1 d2", positive=True)
    Nm = lambda e1, e2_: sp.diag(1 / b1, 1 / b2) * (sp.eye(2) + sp.Matrix([e1, e2_]) * sp.Matrix([[e1, e2_]]))
    F0 = (Nm(d1, d2) - sp.eye(2)).det()
    ok &= sp.simplify(F0.subs({d1: 0, d2: 0}) - (1 / b1 - 1) * (1 / b2 - 1)) == 0
    ok &= sp.simplify(F0 - (Nm(-d1, -d2) - sp.eye(2)).det()) == 0 and sp.simplify(F0 - (Nm(-d1, d2) - sp.eye(2)).det()) == 0
    return ok, "exact symbolic"


@item("48")
def item_48():
    """Lemma 16, Step 3 for a stated N (the claims are for N large): on the model at N = 50 and N = 200, (B1) in the slab lambda_1
    lambda_2, lambda_1 lambda_3 <= 12/37, (B2) in the closed slab F_0 <= 4/9 with the maximum only at X = 0 and a negative definite
    Hessian there, (B3) outside the slab g1 >= varpi and all three products lambda_i lambda_j <= 4/9 - varpi for a varpi > 0."""
    Hf = g3_model()
    ok, rep = True, []
    xs = np.concatenate([np.linspace(0, 2.5, 501), np.linspace(2.5, 10, 76)[1:]])
    ph = np.linspace(0, np.pi, 121)
    P1, P2 = np.meshgrid(ph, ph, indexing="ij")
    for Nv in (50, 200):
        M = np.pi * Nv / 10
        F0max, second, slab_prod, out_prod, out_g1 = -np.inf, -np.inf, -np.inf, -np.inf, np.inf
        for xv in xs:
            X = np.full(P1.shape, xv)
            Hm, _ = Hf(X, P1, P2, M)
            ev = np.linalg.eigvalsh(Hm)
            prods = np.stack([ev[..., 0] * ev[..., 1], ev[..., 0] * ev[..., 2], ev[..., 1] * ev[..., 2]], -1)
            if xv <= 1:
                F0 = prods[..., 2]
                F0max = max(F0max, F0.max())
                mask = (P1 > 0) | (P2 > 0) | (xv > 0)
                second = max(second, F0[mask].max())
                slab_prod = max(slab_prod, prods[..., :2].max())
            else:
                out_prod = max(out_prod, prods.max())
                out_g1 = min(out_g1, (1 + ev[..., 0]).min())
        hh = 1e-3
        def F0at(v):
            Hm, _ = Hf(np.array([v[0]]), np.array([v[1]]), np.array([v[2]]), M)
            ev = np.linalg.eigvalsh(Hm)[0]
            return ev[1] * ev[2]
        Hs = np.zeros((3, 3))
        for i in range(3):
            for j in range(3):
                ei, ej = np.eye(3)[i] * hh, np.eye(3)[j] * hh
                Hs[i, j] = (F0at(ei + ej) - F0at(ei - ej) - F0at(-ei + ej) + F0at(-ei - ej)) / (4 * hh * hh)
        hev = np.linalg.eigvalsh((Hs + Hs.T) / 2)
        varpi = min(out_g1, 4 / 9 - out_prod)
        ok &= abs(F0max - 4 / 9) < 1e-12 and second < 4 / 9 and slab_prod <= 12 / 37 + 1e-12 and hev.max() < 0 and varpi > 0
        rep.append(f"N={Nv}: max F_0 = 4/9 at 0 (next grid value {second:.9f}), Hessian eigenvalues {hev[0]:.4f}, {hev[1]:.4f}, {hev[2]:.5f}, "
                   f"slab products with lambda_1 <= {slab_prod:.4f}, outside g1 >= {out_g1:.4f} and products <= {out_prod:.4f}, varpi = {varpi:.4f}")
    return ok, "numerical, grid x step 0.005 on [0, 2.5] and 0.1 on [2.5, 10], phi step 1.5 degrees (symmetries used): " + ". ".join(rep)


@item("49")
def item_49():
    """Lemma 16, Step 4: at X = 0, d = 0, B = (3/5) I_2 and G(D^2 w0) = diag(0, 5/3, 5/3), so lambda = (-1, 2/3, 2/3) and F = 4/9,
    F = lambda_2 lambda_3 = e2(H) - lambda_1(tr H - lambda_1), g1 = -w_xx near there (derivative -1), g1 = 0 exactly when det G = 0,
    i.e. w_xx = 0, and at the point lambda_1 < 0 < lambda_2 <= lambda_3, B >= I/2."""
    ok = 1 - R(2, 5) == R(3, 5) and 1 / R(3, 5) == R(5, 3) and R(5, 3) - 1 == R(2, 3) and R(2, 3) ** 2 == R(4, 9)
    G0 = G_of_R(sp.Matrix([[0, 0, 0], [0, R(3, 5), 0], [0, 0, R(3, 5)]]))
    ok &= G0 == sp.diag(0, R(5, 3), R(5, 3)) and R(3, 5) >= R(1, 2)
    l1, l2, l3 = sp.symbols("l1:4")
    Hd = sp.diag(l1, l2, l3)
    ok &= sp.expand(e2s(Hd) - l1 * (Hd.trace() - l1) - l2 * l3) == 0
    wxx, eps = sp.symbols("wxx epsilon", real=True)
    Gw = G_of_R(sp.Matrix([[wxx, 0, 0], [0, R(3, 5), 0], [0, 0, R(3, 5)]]))
    ok &= Gw[0, 0] == -wxx and sp.diff(Gw[0, 0], wxx) == -1
    wxx2, d1, d2, b11, b12, b22 = sp.symbols("w d1 d2 b11 b12 b22", real=True)
    Rm = sp.Matrix([[wxx2, d1, d2], [d1, b11, b12], [d2, b12, b22]])
    ok &= sp.simplify(G_of_R(Rm).det() * Rm[1:, 1:].det() + wxx2) == 0
    return ok, "exact symbolic"


@item("50")
def item_50():
    """Lemma 16, Steps 5 and 6: for S > 0 the Hessian of (S^+)^3 is 6 S grad S (x) grad S + 3 S^2 D^2 S, and its first and second
    derivatives vanish at S = 0 (so (S^+)^3 is C^2), it is >= 3 varsigma S^2 I when D^2 S >= varsigma I, W_1 = zeta (x^2 beta0/2 + nu)
    has W_1,xx = beta0 + nu'' where zeta = 1, W_1 = 0 where beta0 = nu = 0, and g1 g2 g3 = det G = -w_xx/det B."""
    X = sp.symbols("x0:3", real=True)
    Sf = sp.Function("S")(*X)
    cube = Sf ** 3
    Hc = sp.Matrix(3, 3, lambda i, j: sp.diff(cube, X[i], X[j]))
    gS = sp.Matrix([sp.diff(Sf, xx) for xx in X])
    HS = sp.Matrix(3, 3, lambda i, j: sp.diff(Sf, X[i], X[j]))
    ok = sp.simplify(Hc - (6 * Sf * gS * gS.T + 3 * Sf ** 2 * HS)) == sp.zeros(3)
    s = sp.symbols("s")
    ok &= sp.diff(s ** 3, s).subs(s, 0) == 0 and sp.diff(s ** 3, s, 2).subs(s, 0) == 0
    nr = np.random.default_rng(SEED)
    worst = np.inf
    for _ in range(20000):
        Sv = nr.exponential()
        gv = nr.normal(size=3)
        A = nr.normal(size=(3, 3)); A = A @ A.T
        vs = np.linalg.eigvalsh(A)[0]
        Dm = 6 * Sv * np.outer(gv, gv) + 3 * Sv ** 2 * A
        worst = min(worst, np.linalg.eigvalsh(Dm)[0] / (3 * vs * Sv ** 2))
    ok &= worst >= 1 - 1e-9
    x = sp.symbols("x", real=True)
    b0, nu = sp.symbols("beta0"), sp.Function("nu")(x)
    W1 = 1 * (x ** 2 * b0 / 2 + nu)
    ok &= sp.simplify(sp.diff(W1, x, 2) - (b0 + sp.diff(nu, x, 2))) == 0 and W1.subs({b0: 0}).subs(nu, 0) == 0
    return ok, f"exact symbolic, 20000 random cases of the lower bound: smallest ratio {g(worst, 4)}, det G = -w_xx/det B is item 45"


# --------------------------------------------------------------------------- Lemma 17

@item("51")
def item_51():
    """Lemma 17: cof H is divergence free (each 2x2 minor of a Hessian is a divergence, so its mean is zero), in the eigenframe
    cof H = diag(l2 l3, l1 l3, l1 l2) and U = kappa(alpha0 I - cof H) has entries kappa S_i, Q = 3 kappa alpha0, with the theta_i of the
    proof, 0 <= theta_1 <= 1 and u_1 = theta_1 g_1, Rule A applies only where g1 >= 0, its four states have e2 = 0 and its local laminate
    satisfies (S2) with at most seven forks, Rule B satisfies (S2), uses iota_1 = 0 only where g1 >= 0, and its mean of e2(U_iota) is
    theta1 g1 (theta2 g2 + theta3 g3) = u1(u2 + u3) = kappa^2 S1 (S2 + S3), at most -2 c0^2 kappa^2 where S1 <= -c0, the mean of U_iota is U,
    P_iota >= 0, P_iota U_iota = 0, theta1 <= kappa/(kappa + c0 S1) gives S1 <= 2 C kappa^2/(c0(1 - 2 C kappa)) where theta1 > 1 - 2 C kappa."""
    X = sp.symbols("x0:3", real=True)
    psi = sp.Function("psi")(*X)
    Hm = sp.Matrix(3, 3, lambda i, j: sp.diff(psi, X[i], X[j]))
    cof = Hm.adjugate().T
    ok = all(sp.simplify(sum(sp.diff(cof[i, j], X[i]) for i in range(3))) == 0 for j in range(3))
    p = [sp.diff(psi, xx) for xx in X]
    ok &= sp.simplify(Hm[0, 0] * Hm[1, 1] - Hm[0, 1] ** 2 - (sp.diff(p[0] * Hm[1, 1], X[0]) - sp.diff(p[0] * Hm[0, 1], X[1]))) == 0
    l1, l2, l3, kap, al0 = sp.symbols("l1 l2 l3 kappa alpha0", real=True)
    Hd = sp.diag(l1, l2, l3)
    ok &= Hd.adjugate().T == sp.diag(l2 * l3, l1 * l3, l1 * l2)
    Ud = kap * (al0 * sp.eye(3) - Hd.adjugate().T)
    ok &= Ud == sp.diag(kap * (al0 - l2 * l3), kap * (al0 - l1 * l3), kap * (al0 - l1 * l2)) and 3 * (kap * al0) == 3 * kap * al0
    c0s, S1, Cs = sp.symbols("c0 S1 C", positive=True)
    ok &= sp.simplify(kap * S1 / (kap * S1 + c0s * S1 ** 2) - kap / (kap + c0s * S1)) == 0
    # kappa/(kappa + c0 S1) > 1 - 2 C kappa  <=>  S1 < 2 C kappa^2/(c0 (1 - 2 C kappa))
    ok &= sp.simplify(sp.solve(sp.Eq(kap / (kap + c0s * S1), 1 - 2 * Cs * kap), S1)[0] - 2 * Cs * kap ** 2 / (c0s * (1 - 2 * Cs * kap))) == 0
    rng = rng_for("51")
    nA, nB, maxf = 0, 0, 0
    for _ in range(3000):
        kq = mpq(1, rng.choice((20, 50, 100)))
        c0 = mpq(1, 10)
        S = [mpq(rng.randint(-1000, 1000), 1000) if rng.random() < 0.7 else kq * kq * mpq(rng.randint(0, 100), 100),
             c0 + mpq(rng.randint(0, 1000), 1000), c0 + mpq(rng.randint(0, 1000), 1000)]
        gv = [kq * S[0] if S[0] < 0 else kq * S[0] + c0 * S[0] ** 2 + mpq(rng.randint(0, 3), 10) * rng.choice((0, 1)),
              c0 + mpq(rng.randint(0, 2000), 1000), c0 + mpq(rng.randint(0, 2000), 1000)]
        u = [kq * s_ for s_ in S]
        th = [None, u[1] / gv[1], u[2] / gv[2]]
        if S[0] < 0:
            th[0] = mpq(1)
        else:
            th[0] = u[0] / gv[0] if gv[0] > 0 else mpq(0)
        ok &= 0 <= th[0] <= 1 and u[0] == th[0] * gv[0] and all(0 < th[i] for i in (1, 2))
        if sum(th) <= 1:
            ok &= gv[0] >= 0
            law = {k: v for k, v in {(1, 0, 0): th[0], (0, 1, 0): th[1], (0, 0, 1): th[2], (0, 0, 0): 1 - sum(th)}.items() if v != 0}
            loc = rule_a(law)
            ok &= local_law(loc) == law
            ok &= all(e2(diag3([k[i] * gv[i] for i in range(3)])) == 0 for k in law)
            nA += 1
        else:
            loc = rule_b(th[0], {k: v for k, v in {(1, 0): th[1], (0, 1): th[2], (0, 0): 1 - th[1] - th[2]}.items() if v != 0})
            law = local_law(loc)
            ok &= all(gv[0] >= 0 for k in law if k[0] == 0)
            me2 = sum(v * e2(diag3([k[i] * gv[i] for i in range(3)])) for k, v in law.items())
            ok &= me2 == th[0] * gv[0] * (th[1] * gv[1] + th[2] * gv[2]) == u[0] * (u[1] + u[2]) == kq ** 2 * S[0] * (S[1] + S[2])
            if S[0] <= -c0:
                ok &= me2 <= -2 * c0 ** 2 * kq ** 2
            if S[0] >= 0:
                Cq = max(th[1], th[2]) / kq
                ok &= th[0] <= kq / (kq + c0 * S[0]) and S[0] <= 2 * Cq * kq ** 2 / (c0 * (1 - 2 * Cq * kq))
            nB += 1
        ok &= local_s2(loc, gv) and local_forks(loc) <= 7
        maxf = max(maxf, local_forks(loc))
        meanU = [sum(v * k[i] * gv[i] for k, v in local_law(loc).items()) for i in range(3)]
        ok &= meanU == u
        ok &= all((1 - k[i]) * gv[i] >= 0 for k in local_law(loc) for i in range(3))
    return ok, f"exact symbolic, exact rational on {nA} points under Rule A and {nB} under Rule B: largest number of forks {maxf}"



# =========================================================================== Section 5.4 and 5.5

@item("52")
def item_52():
    """(5.13): e.Ae - (2 e.j - j.A^{-1} j) = (Ae - j).A^{-1}(Ae - j) >= 0 with equality at j = Ae, on laminates
    v.Kv = <(v + g).A(v + g)> at the field and less than at any other gradient g, = 2 v.<j> - <j.A^{-1} j> at the current and more than
    at any other solenoidal j, and (Lemma 18) the current with mean e_k has <p.A^{-1} p> = e_k.K^{-1} e_k."""
    a = sp.symbols("a0:6")
    A = sp.Matrix([[a[0], a[1], a[2]], [a[1], a[3], a[4]], [a[2], a[4], a[5]]])
    e, j = sp.Matrix(sp.symbols("e0:3")), sp.Matrix(sp.symbols("j0:3"))
    Ai = A.inv()
    ok = sp.simplify((e.T * A * e)[0] - (2 * (e.T * j)[0] - (j.T * Ai * j)[0]) - ((A * e - j).T * Ai * (A * e - j))[0]) == 0
    rng = rng_for("52")
    n = 0
    for T in exact_trees(rng, 25, 3):
        S = Struct(T, mpq(1))
        h = mpq(rng.randint(1, 300), rng.randint(1, 10)) if rng.random() < 0.7 else mpq(-rng.randint(1, 99), 100)
        E = S.fields(h)
        Acoef = [1 + h * c for _, c in S.leaves]
        K = K_lam(T, 1 + h)
        v = [mpq(rng.randint(-5, 5)) for _ in range(3)]
        en = lambda fs: sum(w * a_ * dot(f_, f_) for (w, _), a_, f_ in zip(S.leaves, Acoef, fs))
        dual = lambda js: 2 * dot(v, [sum(w * jj[k] for (w, _), jj in zip(S.leaves, js)) for k in range(3)]) - sum(w * dot(jj, jj) / a_ for (w, _), a_, jj in zip(S.leaves, Acoef, js))
        ev = [mv(Ei, v) for Ei in E]
        jv = [[a_ * x for x in e_] for a_, e_ in zip(Acoef, ev)]
        kv = dot(v, mv(K, v))
        ok &= en(ev) == kv == dual(jv)
        for _ in range(3):
            Gr = S.gamma([[[mpq(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)] for _ in range(3)] for _ in range(S.N)])
            ok &= en([[x + y for x, y in zip(e_, [Gi[k][0] for k in range(3)])] for e_, Gi in zip(ev, Gr)]) >= kv
            Fr = [[[mpq(rng.randint(-9, 9), rng.randint(1, 9)) for _ in range(3)] for _ in range(3)] for _ in range(S.N)]
            GF = S.gamma(Fr)
            sol = [[Fi[k][0] - Gi[k][0] for k in range(3)] for Fi, Gi in zip(Fr, GF)]          # a solenoidal field
            ok &= dual([[x + y for x, y in zip(j_, s_)] for j_, s_ in zip(jv, sol)]) <= kv
        Ki = inv(K)
        for k in range(3):
            ek = [mpq(int(i == k)) for i in range(3)]
            load = mv(Ki, ek)
            pk = [[a_ * x for x in mv(Ei, load)] for a_, Ei in zip(Acoef, E)]
            ok &= [sum(w * p_[i] for (w, _), p_ in zip(S.leaves, pk)) for i in range(3)] == ek
            ok &= sum(w * dot(p_, p_) / a_ for (w, _), a_, p_ in zip(S.leaves, Acoef, pk)) == dot(ek, mv(Ki, ek))
        n += 1
    return ok, f"exact symbolic, exact rational on {n} trees, 3 random trial gradients and 3 random solenoidal trial fields each"


@item("53")
def item_53():
    """Proposition 19: the set {0 < x3 < x2 < x1 < 1/2} and its images under the 48 signed permutation matrices are disjoint and fill
    the torus up to a null set (volume 1/48 each), the mean of g M g^T over the 48 matrices is (tr M/3) I, so the constant trials give
    3/tr(K_A^{-1}) <= s <= tr K_A/3, rotating every normal of a laminate by g turns K into g K g^T, the slabs k.x in (0, theta) mod 1,
    k in Z^3 nonzero, have volume theta."""
    Gs = signed_perms()
    Ms = sp.Matrix(3, 3, sp.symbols("m0:9"))
    mean = sum((g_ * Ms * g_.T for g_ in Gs), sp.zeros(3)) / 48
    ok = sp.simplify(mean - Ms.trace() / 3 * sp.eye(3)) == sp.zeros(3)
    ok &= R(1, 2) ** 3 / 6 == R(1, 48)
    nr = np.random.default_rng(SEED)
    pts = nr.uniform(-0.5, 0.5, size=(200000, 3))
    Gn = [np.array(g_.tolist(), dtype=float) for g_ in Gs]
    cnt = np.zeros(len(pts), dtype=int)
    for g_ in Gn:
        y = pts @ g_            # g^{-1} x = g^T x, as rows
        cnt += (0 < y[:, 2]) & (y[:, 2] < y[:, 1]) & (y[:, 1] < y[:, 0]) & (y[:, 0] < 0.5)
    ok &= (cnt == 1).all()
    Kq = nr.normal(size=(3, 3)); Kq = Kq @ Kq.T + np.eye(3)
    ok &= 3 / np.trace(np.linalg.inv(Kq)) <= np.trace(Kq) / 3
    rng = rng_for("53")
    for T in exact_trees(rng, 20, 3):
        gm = [[mpq(int(x)) for x in row] for row in rng.choice(Gs).tolist()]
        def rot(Tt):
            if not isinstance(Tt, tuple):
                return Tt
            return (tuple(mv(gm, Tt[0])), Tt[1], rot(Tt[2]), rot(Tt[3]))
        h = mpq(rng.randint(1, 100), 7)
        ok &= mequal(K_lam(rot(T), 1 + h), mm(mm(gm, K_lam(T, 1 + h)), tp(gm)))
    worst = 0.0
    for _ in range(20):
        k = nr.integers(-5, 6, size=3)
        if not k.any():
            continue
        th = nr.uniform()
        frac = np.mod(pts @ k, 1.0)
        vol = ((0 < frac) & (frac < th)).mean()
        worst = max(worst, abs(vol - th) / math.sqrt(th * (1 - th) / len(pts)))
    ok &= worst < 5
    return ok, f"exact symbolic, 200000 random points each in exactly one of the 48 pieces, exact rational on 20 rotated trees, slab volumes within {worst:.2f} standard errors"


@item("54")
def item_54():
    """Proof of Theorem 3: with eta = (L - beta)/4 and C b <= eta, beta + C b <= L - 3 eta < L - eta, by (2.6) the slope of a
    conductivity function on [1, inf) is at most f <= 1, so the conductivities at 1 + c/b_eps and 1 + c/b differ by at most
    c |1/b_eps - 1/b|."""
    L, beta, C, b = sp.symbols("L beta C b", positive=True)
    eta = (L - beta) / 4
    ok = sp.simplify(beta + eta - (L - 3 * eta)) == 0
    rng = rng_for("54")
    worst = 0.0
    for T in exact_trees(rng, 40, 4):
        f = volume_fraction(T)
        s1, s2 = 1 + mpq(rng.randint(0, 10 ** 4), rng.randint(1, 100)), 1 + mpq(rng.randint(0, 10 ** 4), rng.randint(1, 100))
        if s1 == s2:
            continue
        r = abs(reading(T, s1) - reading(T, s2)) / abs(s1 - s2)
        ok &= r <= f <= 1
        worst = max(worst, float(r))
    return ok, f"exact symbolic, exact rational on 40 trees: largest difference quotient on [1, inf) = {g(worst, 4)}"


# =========================================================================== Section 6

@item("55")
def item_55():
    """Section 6, The fraction: sigma_0 = 1 + omega, if A in [f/(1+omega), f], A' in [p/(1+omega), p], |A - A'| < eps/omega and 0 < omega <= 1,
    then |p - f| <= omega + 2 eps/omega = tau, (sigma_L(1+h) - 1)/h lies in [p/(1+h), p] on laminates, = p for a pure phase."""
    rng = rng_for("55")
    ok, worst = True, 0.0
    for _ in range(50000):
        om = mpq(rng.randint(1, 1000), 1000)
        ep = om * mpq(rng.randint(0, 1000), 10 ** rng.randint(3, 6))
        f, p = mpq(rng.randint(0, 1000), 1000), mpq(rng.randint(0, 1000), 1000)
        A = f / (1 + om) + (f - f / (1 + om)) * mpq(rng.randint(0, 100), 100)
        Ap = p / (1 + om) + (p - p / (1 + om)) * mpq(rng.randint(0, 100), 100)
        if not abs(A - Ap) < ep / om:
            continue
        tau = om + 2 * ep / om
        ok &= abs(p - f) <= tau
        worst = max(worst, float(abs(p - f) / tau))
    # the extreme cases, exactly
    om, ep = sp.symbols("omega epsilon", positive=True)
    fs = sp.symbols("f", positive=True)
    hi = (1 + om) * (fs + ep / om) - fs          # largest p - f
    lo = fs - (fs / (1 + om) - ep / om)          # largest f - p
    ok &= sp.simplify(om + 2 * ep / om - hi - (om * (1 - fs) + ep * (1 - om) / om)) == 0
    ok &= sp.simplify(om + 2 * ep / om - lo - (om - fs * om / (1 + om) + ep / om)) == 0
    for T in exact_trees(rng, 30, 4) + [1, 0]:
        p = volume_fraction(T)
        h = mpq(rng.randint(1, 1000), 10 ** rng.randint(3, 6))
        sq = (reading(T, 1 + h) - 1) / h
        ok &= p / (1 + h) <= sq <= p and (sq == p if not isinstance(T, tuple) else True)
    return ok, f"exact symbolic for the extremes (both margins are >= 0 for 0 < omega <= 1, 0 <= f <= 1), exact rational on random cases: largest |p - f|/tau = {g(worst, 4)}, on 30 trees and the pure phases"


def wiener_cases(rng, n):
    for k in range(n):
        sig = rng.choice([mpq(rng.randint(101, 1000), 100), mpq(100), mpq(1000), mpq(10000), mpq(20000)])
        if k % 2 == 0:
            K = K_lam(random_tree(rng, rng.randint(1, 5), exact=True), sig)
        else:
            Rm = rational_rotation(rng)
            ev = [1 + (sig - 1) * mpq(rng.randint(0, 1000), 1000) for _ in range(3)]
            K = mm(mm(Rm, diag3(ev)), tp(Rm))
        yield sig, K


@item("56")
def item_56():
    """Section 6, A correcting layer: theta = (p - f)/p with the phase 1, or (f - p)/(1 - p) with the phase sigma, gives fraction f, and
    theta <= tau/b when |p - f| <= tau, f = 1 - b, b <= 1/2, for sigma > 1 and K with eigenvalues in [1, sigma], tr K' <= tr K + 3 theta
    (sigma - 1) and tr K' >= tr K - 3 theta sigma (sigma - 1), so |sigma_L' - sigma_L| <= theta sigma_c(sigma_c - 1) <= 6 tau/b^3 (c = 1, 2)."""
    rng = rng_for("56")
    ok, n, worst = True, 0, 0.0
    for _ in range(20000):
        bq = mpq(rng.randint(1, 500), 1000)
        f = 1 - bq
        p = mpq(rng.randint(0, 1000), 1000)
        if p == f:
            continue
        tau = abs(p - f) * (1 + mpq(rng.randint(0, 10), 10))
        th = (p - f) / p if p > f else (f - p) / (1 - p)
        newf = (1 - th) * p if p > f else (1 - th) * p + th
        ok &= newf == f and 0 < th <= tau / bq
    for sig, K in wiener_cases(rng, 600):
        th = rng.choice([mpq(rng.randint(1, 999), 1000), mpq(1, 10 ** rng.randint(2, 6))])
        k0 = rng.choice([mpq(1), sig])
        Kn = laminate(K, msc(k0, eye(mpq(1))), rational_unit(rng), 1 - th)
        ok &= tr(Kn) <= tr(K) + 3 * th * (sig - 1) and tr(Kn) >= tr(K) - 3 * th * sig * (sig - 1)
        worst = max(worst, float(abs(tr(Kn) - tr(K)) / 3 / (th * sig * (sig - 1))))
        n += 1
    b, c, tau = sp.symbols("b c tau", positive=True)
    lhs = (tau / b) * (1 + 2 / b) * (2 / b)
    ok &= sp.simplify(6 * tau / b ** 3 - lhs - 2 * tau * (1 - b) / b ** 3) == 0
    return ok, f"exact rational on 20000 random fractions and {n} laminations (sigma up to 2e4, theta down to 1e-6): largest |Delta tr K|/(3 theta sigma(sigma-1)) = {g(worst, 4)}, exact symbolic for 6 tau/b^3 (margin 2 tau (1-b)/b^3)"


@item("57")
def item_57():
    """Section 6, The contradiction: B_t is affine in the two conductivities with coefficients 6(1+t)^2/(1-b) and -(3/4)(1+2t)^2/(1-b),
    of total size at most 33 for 1/3 < t < 1/2, b < 1/2, 33 * 6 tau/b^3 = 198 omega/b^3 + 396 eps/(omega b^3), and with omega = eta b^3/1600,
    eps = eta omega b^3/3200: 33 eps + 198 omega/b^3 + 396 eps/(omega b^3) < eta/2."""
    s1, s2, b, t = sp.symbols("s1 s2 b t", positive=True)
    f = 1 - b
    M1, M2 = b * (s1 - 1) / f, b * (s2 - 1) / (2 * f)
    Bt = (1 - 6 * (1 + t) ** 2 * (1 - M1) + R(3, 2) * (1 + 2 * t) ** 2 * (1 - M2)) / b
    ok = sp.simplify(sp.diff(Bt, s1) - 6 * (1 + t) ** 2 / f) == 0 and sp.simplify(sp.diff(Bt, s2) + R(3, 4) * (1 + 2 * t) ** 2 / f) == 0
    tot = (6 * (1 + t) ** 2 + R(3, 4) * (1 + 2 * t) ** 2) / f
    ok &= tot.subs({t: R(1, 2), b: R(1, 2)}) == 33 and sp.diff(tot, t).subs({t: R(1, 3), b: R(1, 2)}) > 0
    eta, om, ep, tau = sp.symbols("eta omega epsilon tau", positive=True)
    ok &= sp.simplify(33 * 6 * (om + 2 * ep / om) / b ** 3 - (198 * om / b ** 3 + 396 * ep / (om * b ** 3))) == 0
    omv = eta * b ** 3 / 1600
    epv = eta * omv * b ** 3 / 3200
    total = sp.simplify((33 * ep + 198 * om / b ** 3 + 396 * ep / (om * b ** 3)).subs(ep, epv).subs(om, omv))
    ok &= sp.simplify(total - (R(99, 400) * eta + 33 * eta ** 2 * b ** 6 / 5120000)) == 0
    ok &= (R(99, 400) + R(33, 5120000) * R(1, 64)) < R(1, 2)        # at eta <= 1, b < 1/2
    return ok, "exact symbolic: total = (99/400) eta + 33 eta^2 b^6/5120000 < eta/2 for 0 < eta <= 1, 0 < b < 1/2 (best constant at t = 1/2, b = 1/2)"


# =========================================================================== Section 7

@item("58")
def item_58():
    """Section 7, the search: read from search/results, the lowest values of B_t found lie below L(t) by between 0.02 b^{1/2} and
    0.12 b^{1/2} for 1e-5 <= b <= 1e-2 and t = 0.36, 0.40, 0.45, for laminates of up to 73 forks, the best trees stored at b = 1e-2,
    1e-3, 1e-4 are recomputed in 50-digit arithmetic and agree with the recorded values."""
    import sys
    sys.path.insert(0, os.path.join(HERE, "search"))
    from search import B_mp
    res = os.path.join(HERE, "search", "results")
    with open(os.path.join(res, "rate.json")) as fh:
        rate = json.load(fh)
    with open(os.path.join(res, "summary.json")) as fh:
        summ = json.load(fh)
    ts = sorted(float(k) for k in rate)
    ok = ts == [0.36, 0.40, 0.45]
    ratios, bs = [], set()
    for tk, rep in rate.items():
        L = Lq(mpq(tk))
        for row in rep["rows"]:
            bs.add(row["b"])
            ok &= abs(row["L_minus_B"] - (float(L) - row["B"])) < 1e-12
            ratios.append((row["L_minus_B"] / math.sqrt(row["b"]), row["b"], float(tk)))
    ok &= min(bs) == 1e-5 and max(bs) == 1e-2 and len(bs) == 13
    lo, hi = min(ratios), max(ratios)
    ok &= 0.02 <= lo[0] and hi[0] <= 0.12
    forks = []
    worst = 0.0
    for fn in sorted(os.listdir(res)):
        if not fn.startswith("case_"):
            continue
        with open(os.path.join(res, fn)) as fh:
            d = json.load(fh)
        forks += [int(k) for k in d["deepen"]["B_min_by_forks"]]
        e = d["best"]
        nodes = [tuple(nd) for nd in e["nodes"]]
        forks.append(sum(1 for nd in nodes if nd[0] == "F") + 1)
        Bm = float(B_mp(nodes, np.array(e["x"]), d["b"], d["t"])[0])
        rec = [r["B"] for r in rate[f"{d['t']:g}"]["rows"] if r["b"] == d["b"]][0]
        srec = [s["B_min"] for s in summ if s["b"] == d["b"] and s["t"] == d["t"]][0]
        worst = max(worst, abs(Bm - rec), abs(Bm - srec), abs(Bm - e["B_mp50"]))
    ok &= max(forks) == 73 and worst < 1e-12
    return ok, (f"read from search/results: (L - B_t)/b^(1/2) ranges over [{lo[0]:.4f} (b = {lo[1]:g}, t = {lo[2]:g}), {hi[0]:.4f} "
                f"(b = {hi[1]:g}, t = {hi[2]:g})] at 13 values of b from 1e-5 to 1e-2, largest tree {max(forks)} forks, the 9 stored best "
                f"trees (b = 1e-2, 1e-3, 1e-4) recomputed at 50 digits within {g(worst)} of the records. The other 30 values of b have no stored tree")


@item("59")
def item_59():
    """Section 7, the search: its best laminates at b = 1e-3 and 1e-4 made exact (exact rational unit normals and shares, fraction exactly
    1 - b), with B_t recomputed exactly: B_t < L(t), the gap a multiple of b^{1/2} between 0.04 and 0.12."""
    ok, rows = True, []
    for T, bq, tq, w in witnesses():
        ok &= volume_fraction(T) == 1 - bq and all(dot(nv, nv) == 1 for nv in normals_of(T))
        B = tree_B(T, bq, tq)
        ok &= B == mpq(w["B"]) and B < Lq(tq)
        r = float(Lq(tq) - B) / math.sqrt(float(bq))
        ok &= 0.04 <= r <= 0.12
        rows.append(f"(b={g(bq)}, t={g(tq)}): (L - B_t)/b^(1/2) = {r:.4f}, {tree_size(T) - 1} forks")
    return ok, "exact rational, 6 laminates from witnesses.json: " + ", ".join(rows)


@item("60")
def item_60():
    """Short steps printed beside the main ones. Lemma 5: the denominator n.((1-theta)K_1 + theta K_2)n of the lamination formula is not
    zero off the negative axis. Lemma 14, Step 2: p_2 >= nu/eta - eta > 2 sqrt3 eta when eta <= nu/4 and nu <= 1/2, and
    p_1(p_2 - 2 sqrt3 eta) - eta^2 increases with p_1. Section 4.6: |e2(E)| <= sqrt3 |cof E|, |tr E| <= sqrt3 |E|,
    |Y| <= (1+t)|E| + sqrt3 for Y = (1+t)E - I. After (5.13), on finite models (a weighted finite set, a space of mean-zero fields, a
    symmetric coefficient with c I <= A <= I/c): c I <= A^eff <= I/c, v.(A^eff - A'^eff)v <= c^{-2} max|A - A'| |v|^2, and the currents
    p^k of mean e_k have <p^k . A^{-1} p^l> = ((A^eff)^{-1})_kl."""
    rng = rng_for("60")
    ok, nden = True, 0
    trees = exact_trees(rng, 20, 4)
    for T in trees:
        S = Struct(T, mpq(1))
        for h in (h_real(rng), h_complex(rng)):
            for k in S.forks:
                nd = S.nodes[k]
                sub, th, nv = nd["tree"], nd["th"], nd["n"]
                K1, K2 = K_lam(sub[2], 1 + h), K_lam(sub[3], 1 + h)
                den = dot(nv, mv(madd(msc(1 - th, K1), msc(th, K2)), nv))
                ok &= not (den == 0)
                nden += 1
    nu, eta = sp.symbols("nu eta", positive=True)
    # worst case eta = nu/4: nu/eta - eta - 2 sqrt3 eta = 4 - (1 + 2 sqrt3) nu/4 > 0 for nu <= 1/2, and it decreases in eta
    ok &= bool(4 - (1 + 2 * sp.sqrt(3)) * sp.Rational(1, 8) > 0)
    ok &= sp.simplify(sp.diff(nu / eta - eta - 2 * sp.sqrt(3) * eta, eta) + nu / eta ** 2 + 1 + 2 * sp.sqrt(3)) == 0
    r = np.random.default_rng(SEED + 60)
    E = r.normal(size=(200000, 3, 3)) * r.lognormal(size=(200000, 1, 1))
    cof = np.linalg.det(E)[:, None, None] * np.swapaxes(np.linalg.inv(E), 1, 2)
    nE, ncof = np.linalg.norm(E, axis=(1, 2)), np.linalg.norm(cof, axis=(1, 2))
    m1 = float(np.max(np.abs(e2n(E)) / (math.sqrt(3) * ncof)))
    m2 = float(np.max(np.abs(np.trace(E, axis1=1, axis2=2)) / (math.sqrt(3) * nE)))
    tt = r.uniform(1 / 3, 1 / 2, size=200000)
    Y = (1 + tt)[:, None, None] * E - np.eye(3)
    m3 = float(np.max(np.linalg.norm(Y, axis=(1, 2)) / ((1 + tt) * nE + math.sqrt(3))))
    ok &= m1 <= 1 + 1e-12 and m2 <= 1 + 1e-12 and m3 <= 1 + 1e-12

    def model(N, Kdim, c):
        w = r.dirichlet(np.ones(N))
        Gb = r.normal(size=(Kdim, N, 3))
        Gb -= np.einsum("n,knj->kj", w, Gb)[:, None, :]
        def coeff():
            Q = np.linalg.qr(r.normal(size=(N, 3, 3)))[0]
            lam = r.uniform(c, 1 / c, size=(N, 3))
            return np.einsum("nij,nj,nkj->nik", Q, lam, Q)
        def eff(A):
            M = np.einsum("n,kni,nij,lnj->kl", w, Gb, A, Gb)
            rhs = -np.einsum("n,kni,nij->kj", w, Gb, A)
            coef = np.linalg.solve(M, rhs)
            Efield = np.eye(3)[None] + np.einsum("kj,kni->nij", coef, Gb)
            return np.einsum("n,nij,njk->ik", w, A, Efield), Efield
        return w, coeff, eff

    worst_b, worst_c, worst_p = 0.0, 0.0, 0.0
    for _ in range(60):
        c = float(r.uniform(0.1, 0.9))
        w, coeff, eff = model(int(r.integers(6, 30)), int(r.integers(1, 5)), c)
        A, A2 = coeff(), coeff()
        A2 = A + float(r.uniform(0, 1)) * (A2 - A)
        Ae, Ef = eff(A)
        A2e, _ = eff(A2)
        ev = np.linalg.eigvalsh((Ae + Ae.T) / 2)
        worst_b = max(worst_b, c / ev[0], ev[-1] * c)
        dA = max(np.linalg.norm(A - A2, ord=2, axis=(1, 2)))
        worst_c = max(worst_c, float(np.max(np.abs(np.linalg.eigvalsh((Ae - A2e + (Ae - A2e).T) / 2)))) / (dA / c ** 2))
        Pcur = np.einsum("nij,njk,kl->nil", A, Ef, np.linalg.inv(Ae))
        Mmix = np.einsum("n,nik,nij,njl->kl", w, Pcur, np.linalg.inv(A), Pcur)
        worst_p = max(worst_p, float(np.max(np.abs(Mmix - np.linalg.inv(Ae)))))
    ok &= worst_b <= 1 + 1e-9 and worst_c <= 1 + 1e-9 and worst_p < 1e-9
    return ok, (f"exact rational: {nden} denominators non-zero (half complex h), exact symbolic for p_2 > 2 sqrt3 eta, numerical on 200000 "
                f"matrices: max ratios {m1:.4f}, {m2:.4f}, {m3:.4f}, on 60 finite models: bounds ratio {worst_b:.4f}, continuity ratio "
                f"{worst_c:.4f}, mixed means within {g(worst_p)}")
