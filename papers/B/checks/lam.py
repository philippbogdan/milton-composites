"""Laminates as finite binary trees, in arithmetic that is generic over the number type.

The same code runs on exact rationals (gmpy2.mpq), exact Gaussian rationals (QI below),
mpmath numbers and Python floats or complex numbers. Nothing here asserts anything: the
items in items.py do.

A tree is a leaf, 1 (the sigma phase, chi = 1) or 0 (the unit phase), or a fork
(n, theta, first, second): unit normal n (a 3-tuple), share theta of the first child.
"""

from fractions import Fraction
import random

from gmpy2 import mpq

# ---------------------------------------------------------------- numbers

class QI:
    """Exact Gaussian rational re + i*im."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = mpq(re), mpq(im)

    @staticmethod
    def _c(o):
        return o if isinstance(o, QI) else QI(o, 0)

    def __add__(s, o): o = QI._c(o); return QI(s.re + o.re, s.im + o.im)
    __radd__ = __add__
    def __sub__(s, o): o = QI._c(o); return QI(s.re - o.re, s.im - o.im)
    def __rsub__(s, o): return QI._c(o) - s
    def __neg__(s): return QI(-s.re, -s.im)
    def __mul__(s, o):
        o = QI._c(o)
        return QI(s.re * o.re - s.im * o.im, s.re * o.im + s.im * o.re)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = QI._c(o); d = o.re * o.re + o.im * o.im
        return QI((s.re * o.re + s.im * o.im) / d, (s.im * o.re - s.re * o.im) / d)
    def __rtruediv__(s, o): return QI._c(o) / s
    def __eq__(s, o): o = QI._c(o); return s.re == o.re and s.im == o.im
    def __hash__(s): return hash((s.re, s.im))
    def conj(s): return QI(s.re, -s.im)
    def abs2(s): return s.re * s.re + s.im * s.im
    def __complex__(s): return complex(float(s.re), float(s.im))
    def __repr__(s): return f"({s.re}+{s.im}i)"


def is_zero(x):
    return x == 0


def absval(x):
    """|x| as a float, for any of the number types."""
    return abs(complex(x))

# ---------------------------------------------------------------- 3x3 matrices as lists

def eye(one=1):
    z = one * 0
    return [[one if i == j else z for j in range(3)] for i in range(3)]

def zeros(one=1):
    z = one * 0
    return [[z] * 3 for _ in range(3)]

def madd(A, B): return [[A[i][j] + B[i][j] for j in range(3)] for i in range(3)]
def msub(A, B): return [[A[i][j] - B[i][j] for j in range(3)] for i in range(3)]
def msc(c, A): return [[c * A[i][j] for j in range(3)] for i in range(3)]
def mm(A, B): return [[sum((A[i][k] * B[k][j] for k in range(1, 3)), A[i][0] * B[0][j]) for j in range(3)] for i in range(3)]
def tr(A): return A[0][0] + A[1][1] + A[2][2]
def tp(A): return [[A[j][i] for j in range(3)] for i in range(3)]
def mv(A, v): return [A[i][0] * v[0] + A[i][1] * v[1] + A[i][2] * v[2] for i in range(3)]
def dot(u, v): return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
def outer(u, v): return [[u[i] * v[j] for j in range(3)] for i in range(3)]
def frob2(A): return sum(A[i][j] * A[i][j] for i in range(3) for j in range(3))
def e2(A):
    """Second invariant: tr cof A = ((tr A)^2 - tr(A^2)) / 2, the sum of principal 2x2 minors."""
    return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) + (A[0][0] * A[2][2] - A[0][2] * A[2][0]) \
        + (A[1][1] * A[2][2] - A[1][2] * A[2][1])
def det(A):
    return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
def inv(A):
    d = det(A)
    c = [[A[(j + 1) % 3][(i + 1) % 3] * A[(j + 2) % 3][(i + 2) % 3]
          - A[(j + 1) % 3][(i + 2) % 3] * A[(j + 2) % 3][(i + 1) % 3] for j in range(3)] for i in range(3)]
    return [[c[i][j] / d for j in range(3)] for i in range(3)]
def mdev(A, B):
    """Largest entrywise |A - B| as a float."""
    return max(absval(A[i][j] - B[i][j]) for i in range(3) for j in range(3))
def mscale(A):
    return max(absval(A[i][j]) for i in range(3) for j in range(3))

# ---------------------------------------------------------------- trees

def is_leaf(T):
    return not isinstance(T, tuple)

def K_lam(T, sigma):
    """Effective tensor by the lamination formula, recursively."""
    one = sigma * 0 + 1
    if is_leaf(T):
        return msc(sigma if T == 1 else one, eye(one))
    n, th, A, B = T
    K1, K2 = K_lam(A, sigma), K_lam(B, sigma)
    return laminate(K1, K2, n, th)

def laminate(K1, K2, n, th):
    """theta*K1 + (1-theta)*K2 - theta(1-theta) (K1-K2) n n^T (K1-K2) / n^T((1-theta)K1 + theta K2) n."""
    D = msub(K1, K2)
    den = dot(n, mv(madd(msc(1 - th, K1), msc(th, K2)), n))
    Dn = mv(D, n)
    nD = mv(tp(D), n)
    return msub(madd(msc(th, K1), msc(1 - th, K2)), msc(th * (1 - th) / den, outer(Dn, nD)))

def volume_fraction(T):
    if is_leaf(T):
        return T
    n, th, A, B = T
    return th * volume_fraction(A) + (1 - th) * volume_fraction(B)

def reading(T, sigma):
    """sigma_L(sigma) = tr K(sigma) / 3."""
    return tr(K_lam(T, sigma)) / 3


class Struct:
    """The finite probability space of leaves of a tree, and its forks.

    leaves[i] = (weight, chi), nodes[k] = dict(leaves=[...], w=weight, tree=subtree,
    kids=(k1, k2) or None, n=normal, th=share, parent=k or None). Node 0 is the root.
    forks lists the node ids of the forks."""

    def __init__(self, T, one=1):
        self.leaves, self.nodes = [], []
        self._walk(T, one * 0 + 1, None)
        self.forks = [k for k, nd in enumerate(self.nodes) if nd["kids"] is not None]
        self.N = len(self.leaves)
        self.f = sum((w for w, c in self.leaves if c == 1), one * 0)

    def _walk(self, T, w, parent):
        k = len(self.nodes)
        nd = dict(w=w, tree=T, parent=parent, kids=None, leaves=[])
        self.nodes.append(nd)
        if is_leaf(T):
            nd["leaves"] = [len(self.leaves)]
            self.leaves.append((w, T))
            return k
        n, th, A, B = T
        k1 = self._walk(A, w * th, k)
        k2 = self._walk(B, w * (1 - th), k)
        nd.update(kids=(k1, k2), n=n, th=th,
                  leaves=self.nodes[k1]["leaves"] + self.nodes[k2]["leaves"])
        return k

    def psi(self, k):
        """phi_v of the fork k, unnormalised: 1/w1 on the first child, -1/w2 on the second, 0 off the
        subtree. Its squared L2 norm is 1/w1 + 1/w2. Returns (dict leaf -> value, squared norm)."""
        nd = self.nodes[k]
        k1, k2 = nd["kids"]
        w1, w2 = self.nodes[k1]["w"], self.nodes[k2]["w"]
        val = {i: 1 / w1 for i in self.nodes[k1]["leaves"]}
        val.update({i: -1 / w2 for i in self.nodes[k2]["leaves"]})
        return val, 1 / w1 + 1 / w2

    def mean(self, vals, node=0):
        """Conditional mean over the leaves below a node of a list of matrices (or scalars)."""
        nd = self.nodes[node]
        idx = nd["leaves"]
        if isinstance(vals[idx[0]], list):
            acc = msc(self.leaves[idx[0]][0], vals[idx[0]])
            for i in idx[1:]:
                acc = madd(acc, msc(self.leaves[i][0], vals[i]))
            return msc(1 / nd["w"], acc)
        acc = self.leaves[idx[0]][0] * vals[idx[0]]
        for i in idx[1:]:
            acc = acc + self.leaves[i][0] * vals[i]
        return acc / nd["w"]

    def gamma(self, F):
        """Gamma applied columnwise to a matrix field F (list of 3x3, one per leaf): the orthogonal
        projection onto span{phi_v n_v} in L2 of the leaves."""
        out = [zeros(F[0][0][0] * 0 + 1) for _ in range(self.N)]
        for k in self.forks:
            n = self.nodes[k]["n"]
            val, nrm = self.psi(k)
            # coefficient row vector c^T = mean(psi n^T F) / |psi|^2
            c = None
            for i, p in val.items():
                w = self.leaves[i][0]
                row = mv(tp(F[i]), n)
                row = [w * p * x for x in row]
                c = row if c is None else [c[j] + row[j] for j in range(3)]
            c = [x / nrm for x in c]
            for i, p in val.items():
                out[i] = madd(out[i], outer([p * x for x in n], c))
        return out

    def gamma_matrix(self):
        """Gamma as a dense 3N x 3N matrix acting on stacked vector fields (u_0, ..., u_{N-1})."""
        N = self.N
        one = self.leaves[0][0] * 0 + 1
        G = [[one * 0] * (3 * N) for _ in range(3 * N)]
        for k in self.forks:
            n = self.nodes[k]["n"]
            val, nrm = self.psi(k)
            nn = outer(n, n)
            for i, pi in val.items():
                for j, pj in val.items():
                    c = pi * pj * self.leaves[j][0] / nrm
                    for a in range(3):
                        for bb in range(3):
                            G[3 * i + a][3 * j + bb] += c * nn[a][bb]
        return G

    def fields(self, h, exact=True):
        """Solve E = I - h Gamma(chi E). Returns the list of leaf fields E_i (3x3)."""
        N = self.N
        G = self.gamma_matrix()
        one = h * 0 + 1
        A = [[(one if r == s else one * 0) + (h * G[r][s] if self.leaves[s // 3][1] == 1 else one * 0)
              for s in range(3 * N)] for r in range(3 * N)]
        R = [[one if (r % 3) == c else one * 0 for c in range(3)] for r in range(3 * N)]
        X = solve(A, R, exact)
        return [[[X[3 * i + a][c] for c in range(3)] for a in range(3)] for i in range(N)]

    def K_gamma(self, h, E):
        acc = zeros(h * 0 + 1)
        for (w, chi), Ei in zip(self.leaves, E):
            if chi == 1:
                acc = madd(acc, msc(w, Ei))
        return madd(eye(h * 0 + 1), msc(h, acc))


def gamma_np(S):
    """Gamma as a dense numpy matrix (floats), for larger trees."""
    import numpy as np
    N = S.N
    w = np.array([float(l[0]) for l in S.leaves])
    cols, norms = [], []
    for k in S.forks:
        n = np.array([float(x) for x in S.nodes[k]["n"]])
        val, nrm = S.psi(k)
        g = np.zeros(3 * N)
        for i, p in val.items():
            g[3 * i:3 * i + 3] = float(p) * n
        cols.append(g); norms.append(float(nrm))
    Gv = np.array(cols).T
    return (Gv / np.array(norms)) @ Gv.T * np.repeat(w, 3)[None, :]


def fields_np(S, h):
    """Solve E = I - h Gamma(chi E) in floating point. Returns an array N x 3 x 3."""
    import numpy as np
    N = S.N
    G = gamma_np(S)
    chi = np.repeat(np.array([1.0 if c == 1 else 0.0 for _, c in S.leaves]), 3)
    A = np.eye(3 * N) + h * G * chi[None, :]
    R = np.tile(np.eye(3), (N, 1)).astype(complex if isinstance(h, complex) else float)
    X = np.linalg.solve(A, R)
    return X.reshape(N, 3, 3)


class Dual:
    """a + d*eps with eps^2 = 0, for exact derivatives of rational functions."""
    __slots__ = ("a", "d")

    def __init__(self, a, d=0):
        self.a, self.d = a, d

    @staticmethod
    def _c(o):
        return o if isinstance(o, Dual) else Dual(o, 0)

    def __add__(s, o): o = Dual._c(o); return Dual(s.a + o.a, s.d + o.d)
    __radd__ = __add__
    def __sub__(s, o): o = Dual._c(o); return Dual(s.a - o.a, s.d - o.d)
    def __rsub__(s, o): return Dual._c(o) - s
    def __neg__(s): return Dual(-s.a, -s.d)
    def __mul__(s, o): o = Dual._c(o); return Dual(s.a * o.a, s.a * o.d + s.d * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o): o = Dual._c(o); return Dual(s.a / o.a, (s.d * o.a - s.a * o.d) / (o.a * o.a))
    def __rtruediv__(s, o): return Dual._c(o) / s


def solve(A, R, exact=True):
    """Gaussian elimination, generic. A is n x n, R is n x m (lists), returns X with A X = R."""
    n, m = len(A), len(R[0])
    M = [A[i][:] + R[i][:] for i in range(n)]
    for c in range(n):
        if exact:
            p = next(r for r in range(c, n) if not is_zero(M[r][c]))
        else:
            p = max(range(c, n), key=lambda r: absval(M[r][c]))
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        rowc = [x / piv for x in M[c]]
        M[c] = rowc
        for r in range(n):
            if r != c and not is_zero(M[r][c]):
                fac = M[r][c]
                Mr = M[r]
                M[r] = [Mr[j] - fac * rowc[j] if j >= c else Mr[j] for j in range(n + m)]
    return [M[i][n:] for i in range(n)]

# ---------------------------------------------------------------- random trees

def rational_unit(rng, axis_prob=0.2):
    """A random exact unit vector: inverse stereographic image of a random rational point,
    randomly permuted and signed. With probability axis_prob a coordinate axis."""
    if rng.random() < axis_prob:
        v = [mpq(0)] * 3
        v[rng.randrange(3)] = mpq(rng.choice((-1, 1)))
        return tuple(v)
    u = mpq(rng.randint(-40, 40), rng.randint(1, 25))
    w = mpq(rng.randint(-40, 40), rng.randint(1, 25))
    d = 1 + u * u + w * w
    v = [2 * u / d, 2 * w / d, (1 - u * u - w * w) / d]
    rng.shuffle(v)
    return tuple(v)


def float_unit(rng):
    import math
    while True:
        v = [rng.gauss(0, 1) for _ in range(3)]
        r = math.sqrt(sum(x * x for x in v))
        if r > 1e-3:
            return tuple(x / r for x in v)


def rational_share(rng):
    """Shares from moderate to extreme (down to 1/10000), exact."""
    r = rng.random()
    if r < 0.15:
        return mpq(1, rng.choice((100, 1000, 10000)))
    if r < 0.3:
        return 1 - mpq(1, rng.choice((100, 1000, 10000)))
    return mpq(rng.randint(1, 99), 100)


def float_share(rng):
    import math
    r = rng.random()
    if r < 0.3:
        return 10 ** rng.uniform(-4, -0.3) if rng.random() < 0.5 else 1 - 10 ** rng.uniform(-4, -0.3)
    return rng.uniform(0.02, 0.98)


def random_tree(rng, depth, exact=True, leaf_prob=0.3):
    """A random tree of depth at most depth, with both phases present."""
    unit = rational_unit if exact else float_unit
    share = rational_share if exact else float_share

    def grow(d):
        if d == 0 or (d < depth and rng.random() < leaf_prob):
            return rng.choice((0, 1))
        return (unit(rng), share(rng), grow(d - 1), grow(d - 1))

    while True:
        T = grow(depth)
        labs = set()
        _labels(T, labs)
        if labs == {0, 1}:
            return T


def _labels(T, out):
    if is_leaf(T):
        out.add(T)
    else:
        _labels(T[2], out); _labels(T[3], out)


def tree_size(T):
    return 1 if is_leaf(T) else tree_size(T[2]) + tree_size(T[3])

def fix_fraction(T, b, n):
    """Laminate T with one pure phase, normal n, so that the sigma fraction is exactly 1 - b.
    Every laminate of fraction 1 - b is of this form (with share 0), so this loses nothing."""
    fT = volume_fraction(T)
    one = b * 0 + 1
    if fT == one - b:
        return T
    if fT < one - b:                       # add sigma
        s = (one - b - fT) / (one - fT)
        return (n, s, 1, T)
    s = one - (one - b) / fT                 # add unit phase
    return (n, s, 0, T)


# ---------------------------------------------------------------- the score

def score_B(r1, r2, b, t):
    """B from the readings r_c = sigma_*(1 + c/b), for a composite of sigma fraction f = 1 - b."""
    one = b * 0 + 1
    f = one - b
    M1 = b * (r1 - 1) / f
    M2 = b * (r2 - 1) / (2 * f)
    D1, D2 = one + t, one + 2 * t
    return (one - 6 * D1 ** 2 * (one - M1) + (3 * one / 2) * D2 ** 2 * (one - M2)) / b


def tree_B(T, b, t):
    """B of a tree, which must have sigma fraction exactly 1 - b (checked by the caller)."""
    one = b * 0 + 1
    return score_B(reading(T, one + 1 / b), reading(T, one + 2 / b), b, t)

# ---------------------------------------------------------------- the three-layer state of Section 5.1

def three_layer(P_eigs, b, t, order=(0, 1, 2), axes=None):
    """Pure sigma, then unit-phase layers with normals the principal directions of P (axes, default
    the coordinate axes), the i-th layer lowering the sigma fraction by b t pi_i. Returns the tree.
    In the i-th lamination the unit phase takes share theta_i = b t pi_i / F, F the sigma fraction
    so far, so that F drops by exactly b t pi_i."""
    if axes is None:
        one = b * 0 + 1
        axes = [tuple(one if j == i else one * 0 for j in range(3)) for i in range(3)]
    T, F = 1, b * 0 + 1
    for i in order:
        s = b * t * P_eigs[i]
        if s == 0:
            continue
        th = s / F
        T = (axes[i], th, 0, T)      # unit phase, share th, first
        F = F - s
    return T


# ---------------------------------------------------------------- points and stopping (Section 4.4)

def node_law(S, k):
    """The law of the node k on the leaves: leaf index -> weight relative to the node."""
    w = S.nodes[k]["w"]
    return {i: S.leaves[i][0] / w for i in S.nodes[k]["leaves"]}


def mix(law1, law2, lam):
    """The law of v(lambda) = lambda * law1 + (1 - lambda) * law2."""
    out = {}
    for i, p in law1.items():
        out[i] = out.get(i, 0) + lam * p
    for i, p in law2.items():
        out[i] = out.get(i, 0) + (1 - lam) * p
    return {i: p for i, p in out.items() if p != 0}


def law_mean(law, vals):
    """The mean of a per-leaf list of scalars or 3x3 matrices under a law."""
    items = list(law.items())
    i0, p0 = items[0]
    if isinstance(vals[i0], list):
        acc = msc(p0, vals[i0])
        for i, p in items[1:]:
            acc = madd(acc, msc(p, vals[i]))
        return acc
    acc = p0 * vals[i0]
    for i, p in items[1:]:
        acc = acc + p * vals[i]
    return acc


def stop_laminate(S, conds):
    """Stop the laminate of S (Section 4.4) by the rule: some condition (a, c) has mean_w(a) >= c, where a is a
    per-leaf list of numbers, so that the rule is closed along each fork. Returns the visited points as dicts
    with keys law, pi, parent, kind ('fork', 'leaf' or 'stop'), node (the node id, or None for v(lambda)),
    lam (for a new child: its lambda at the parent fork)."""
    def holds(law):
        return any(law_mean(law, a) >= c for a, c in conds)

    pts = []

    def visit(k, law, pi, parent, lam):
        idx = len(pts)
        nd = S.nodes[k]
        pts.append(dict(law=law, pi=pi, parent=parent, node=k, lam=lam,
                        kind="leaf" if nd["kids"] is None else "fork"))
        if nd["kids"] is None:
            return
        k1, k2 = nd["kids"]
        th = nd["th"]
        L1, L2 = node_law(S, k1), node_law(S, k2)
        lp, lm = th * 0 + 1, th * 0
        for a, c in conds:
            A1, A2 = law_mean(L1, a), law_mean(L2, a)
            if A1 >= c:                      # the condition holds near lambda = 1
                lp = min(lp, (c - A2) / (A1 - A2))
            if A2 >= c:                      # and near lambda = 0
                lm = max(lm, (c - A2) / (A1 - A2))
        for lam_c, share in ((lp, (th - lm) / (lp - lm)), (lm, (lp - th) / (lp - lm))):
            law_c = mix(L1, L2, lam_c)
            if holds(law_c):
                pts.append(dict(law=law_c, pi=pi * share, parent=idx, node=None, lam=lam_c, kind="stop", fork=k))
            else:
                assert lam_c in (0, 1)
                visit(k1 if lam_c == 1 else k2, law_c, pi * share, idx, lam_c)

    root = node_law(S, 0)
    assert not holds(root)
    visit(0, root, S.leaves[0][0] * 0 + 1, None, None)
    return pts
