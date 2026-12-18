"""Laminates as in Section 2 of the paper.

A laminate is a finite binary tree. A leaf carries a label chi in {0,1}; an internal node j carries
a unit normal n_j and the share theta_j of its first child. A leaf weighs the product of the shares
along its branch. For a function phi on the leaves, Pi_j phi is, on the leaves below a child of j,
the mean of phi below that child minus its mean below j, and 0 elsewhere.

Two independent routes to the effective tensor L_* are given:
  layered(...)  iterates the classical layering formula from the leaves up;
  minimised(...) minimises (eq:min) directly over the fields of E, written as sums of Pi_j-pieces.
Everything is generic in the number type: with Fraction inputs every output is exact.
"""
import random
from fractions import Fraction as Fr

import linalg as la


class Leaf:
    def __init__(self, label):
        self.label = label


class Node:
    def __init__(self, n, theta, first, second):
        self.n, self.theta, self.first, self.second = n, theta, first, second


def depth(x):
    return 0 if isinstance(x, Leaf) else 1 + max(depth(x.first), depth(x.second))


class Laminate:
    def __init__(self, root):
        self.root = root
        self.nodes = []      # internal nodes j = 0, 1, ... in preorder
        self.leaves = []     # (label, weight, path), path = ((j, side), ...) from the root
        self._walk(root, 1, ())
        self.chi = [lab for lab, _, _ in self.leaves]
        self.w = [wt for _, wt, _ in self.leaves]
        self.f = sum(c * w for c, w in zip(self.chi, self.w))
        self.Pchi = self.proj(self.chi)
        self.normals = [x.n for x in self.nodes]

    def _walk(self, x, wt, path):
        if isinstance(x, Leaf):
            self.leaves.append((x.label, wt, path))
            return
        j = len(self.nodes)
        self.nodes.append(x)
        self._walk(x.first, wt * x.theta, path + ((j, 0),))
        self._walk(x.second, wt * (1 - x.theta), path + ((j, 1),))

    def mean(self, phi):
        return sum(p * w for p, w in zip(phi, self.w))

    def proj(self, phi):
        """P[j][i] = (Pi_j phi)(leaf i)."""
        J = len(self.nodes)
        mass = [[0, 0] for _ in range(J)]
        tot = [[0, 0] for _ in range(J)]
        for phi_i, w, path in zip(phi, self.w, (l[2] for l in self.leaves)):
            for j, s in path:
                mass[j][s] += w
                tot[j][s] += w * phi_i
        P = []
        for j in range(J):
            mj = (tot[j][0] + tot[j][1]) / (mass[j][0] + mass[j][1])
            mc = [tot[j][s] / mass[j][s] for s in (0, 1)]
            row = []
            for (_, _, path) in self.leaves:
                s = dict(path).get(j)
                row.append(0 * mj if s is None else mc[s] - mj)
            P.append(row)
        return P

    # Directional moments (eq:moments). a, b are functions of the normal n = (n1, n2).
    def Ta(self, a, phi=None):
        P = self.Pchi if phi is None else self.proj(phi)
        out = [0] * len(self.w)
        for j, n in enumerate(self.normals):
            aj = a(n)
            out = [o + aj * x for o, x in zip(out, P[j])]
        return out

    def norm2(self, phi):
        return sum(w * x * x for w, x in zip(self.w, phi))

    def mu(self, a):
        return sum(a(n) * self.norm2(self.Pchi[j]) for j, n in enumerate(self.normals))

    def K(self, a, b):
        A, B = self.Ta(a), self.Ta(b)
        return sum(w * c * x * y for w, c, x, y in zip(self.w, self.chi, A, B))

    def Kclass(self, Ys, Zs):
        """K_{YZ} of Lemma lem:res: sum over j in Ys, k in Zs of <chi Pi_j chi Pi_k chi>."""
        Y = [sum(self.Pchi[j][i] for j in Ys) for i in range(len(self.w))]
        Z = [sum(self.Pchi[k][i] for k in Zs) for i in range(len(self.w))]
        return sum(w * c * y * z for w, c, y, z in zip(self.w, self.chi, Y, Z))

    # Effective tensors.
    def layered(self, L0, L1):
        return _layer_tree(self.root, L0, L1)

    def field_basis(self, npot):
        """The fields of E^npot: for node j and potential i, the field equal to (1-theta_j) n_j in
        the slot of potential i below the first child of j, -theta_j n_j below the second, 0 else.
        Returns B[leaf], a 2 npot x (number of nodes * npot) matrix, one column per (j, i)."""
        J = len(self.nodes)
        cols = []
        for j in range(J):
            th, n = self.nodes[j].theta, self.nodes[j].n
            for i in range(npot):
                c = []
                for (_, _, path) in self.leaves:
                    s = dict(path).get(j)
                    v = [0 * th] * (2 * npot)
                    if s is not None:
                        sc = (1 - th) if s == 0 else -th
                        v[2 * i], v[2 * i + 1] = sc * n[0], sc * n[1]
                    c.append(v)
                cols.append(c)
        return [la.T([cols[k][leaf] for k in range(len(cols))]) for leaf in range(len(self.w))]

    def minimised(self, L0, L1, npot):
        """L_* from the minimum (eq:min) over E^npot, solved exactly (normal equations)."""
        d = 2 * npot
        Bs = self.field_basis(npot)
        nb = len(Bs[0][0])
        Ls = [L1 if c == 1 else L0 for c in self.chi]
        Q = la.zeros(nb, nb, 0 * self.f)
        for w, B, L in zip(self.w, Bs, Ls):
            Q = la.add(Q, la.scal(w, la.mul(la.T(B), la.mul(L, B))))
        Lstar = la.zeros(d, d, 0 * self.f)
        for a in range(d):
            e = [1 if b == a else 0 for b in range(d)]
            rhs = [0 * self.f] * nb
            for w, B, L in zip(self.w, Bs, Ls):
                Le = la.matvec(L, e)
                rhs = [r - w * la.dot([B[k][m] for k in range(d)], Le) for m, r in enumerate(rhs)]
            c = [x[0] for x in la.solve(Q, [[r] for r in rhs])] if nb else []
            cur = [0 * self.f] * d
            for w, B, L in zip(self.w, Bs, Ls):
                E = [e[k] + sum(B[k][m] * c[m] for m in range(nb)) for k in range(d)]
                cur = [x + w * y for x, y in zip(cur, la.matvec(L, E))]
            for b in range(d):
                Lstar[b][a] = cur[b]
        return Lstar

    def fields(self, L0, L1, npot, e):
        """The minimising field E = e + w of (eq:min) on each leaf, for the mean e."""
        d = 2 * npot
        Bs = self.field_basis(npot)
        nb = len(Bs[0][0])
        Ls = [L1 if c == 1 else L0 for c in self.chi]
        Q = la.zeros(nb, nb, 0 * self.f)
        rhs = [0 * self.f] * nb
        for w, B, L in zip(self.w, Bs, Ls):
            Q = la.add(Q, la.scal(w, la.mul(la.T(B), la.mul(L, B))))
            Le = la.matvec(L, e)
            rhs = [r - w * la.dot([B[k][m] for k in range(d)], Le) for m, r in enumerate(rhs)]
        c = [x[0] for x in la.solve(Q, [[r] for r in rhs])] if nb else []
        return [[e[k] + sum(B[k][m] * c[m] for m in range(nb)) for k in range(d)] for B in Bs]

    def Ydef(self, s0, s1):
        """The matrix Y of (eq:Ydef), from its definition: fg z.Yz = min <w°.sigma w°> over w in E with
        zeta(w) = z, solved exactly by the Lagrange (KKT) system."""
        f = self.f
        g = 1 - f
        Bs = self.field_basis(1)
        nb = len(Bs[0][0])
        # zeta of each basis field, and w° = w - (chi - f) zeta(w)
        Z = [[sum(w * c * B[k][m] for w, c, B in zip(self.w, self.chi, Bs)) / (f * g) for m in range(nb)]
             for k in range(2)]
        Q = la.zeros(nb, nb, 0 * f)
        for w, c, B in zip(self.w, self.chi, Bs):
            Bo = [[B[k][m] - (c - f) * Z[k][m] for m in range(nb)] for k in range(2)]
            S = s1 if c == 1 else s0
            Q = la.add(Q, la.scal(w, la.mul(la.T(Bo), la.mul(S, Bo))))
        KKT = [Q[m] + [Z[0][m], Z[1][m]] for m in range(nb)] + [Z[0] + [0 * f, 0 * f], Z[1] + [0 * f, 0 * f]]
        rhs = [[0 * f, 0 * f] for _ in range(nb)] + [[1 + 0 * f, 0 * f], [0 * f, 1 + 0 * f]]
        sol = la.solve(KKT, rhs)
        Cz = [r for r in sol[:nb]]                      # nb x 2, the minimisers at z = e1, e2
        return la.scal(1 / (f * g), la.mul(la.T(Cz), la.mul(Q, Cz)))

    def stratified(self):
        dirs = set()
        for j, n in enumerate(self.normals):
            if any(x != 0 for x in self.Pchi[j]):
                dirs.add(_line(n))
        return len(dirs) <= 1


def _line(n):
    a, b = n
    if a < 0 or (a == 0 and b < 0):
        a, b = -a, -b
    return (a, b)


def Nmat(n, npot):
    """The 2 npot x npot matrix whose column i puts n in the slot of potential i."""
    z = 0 * n[0]
    M = [[z] * npot for _ in range(2 * npot)]
    for i in range(npot):
        M[2 * i][i], M[2 * i + 1][i] = n[0], n[1]
    return M


def layer(LA, LB, n, theta):
    """The classical layering formula: phases LA (share theta) and LB (share 1 - theta), normal n.
    Fields E_A = e + (1-theta) N a, E_B = e - theta N a, normal current continuous:
    L_* = Lbar - theta (1-theta) Delta N (N^T L' N)^{-1} N^T Delta."""
    npot = len(LA) // 2
    N = Nmat(n, npot)
    Lbar = la.add(la.scal(theta, LA), la.scal(1 - theta, LB))
    Lp = la.add(la.scal(1 - theta, LA), la.scal(theta, LB))
    D = la.sub(LA, LB)
    G = la.inv(la.mul(la.T(N), la.mul(Lp, N)))
    corr = la.mul(la.mul(D, N), la.mul(G, la.mul(la.T(N), D)))
    return la.sub(Lbar, la.scal(theta * (1 - theta), corr))


def _layer_tree(x, L0, L1):
    if isinstance(x, Leaf):
        return L1 if x.label == 1 else L0
    return layer(_layer_tree(x.first, L0, L1), _layer_tree(x.second, L0, L1), x.n, x.theta)


# Random laminates with rational data (so that all moments and tensors are exact).

def rational_normal(rng, h=7):
    """A rational unit vector ((1-s^2)/(1+s^2), 2s/(1+s^2)); the axes e1, e2 come up often."""
    u = rng.random()
    if u < 0.15:
        return (Fr(1), Fr(0))
    if u < 0.3:
        return (Fr(0), Fr(1))
    s = Fr(rng.randint(-h, h), rng.randint(1, h))
    return ((1 - s * s) / (1 + s * s), 2 * s / (1 + s * s))


def rational_share(rng):
    q = rng.randint(2, 9)
    return Fr(rng.randint(1, q - 1), q)


def random_tree(rng, d, normals=None, full=0.6):
    """A tree of depth exactly d; normals drawn from the list normals if given."""
    if d == 0:
        return Leaf(rng.randint(0, 1))
    n = rng.choice(normals) if normals else rational_normal(rng)
    a = random_tree(rng, d - 1, normals, full)
    b = random_tree(rng, d - 1 if rng.random() < full else rng.randint(0, d - 1), normals, full)
    if rng.random() < 0.5:
        a, b = b, a
    return Node(n, rational_share(rng), a, b)


def random_laminate_at(rng, f, dmin=1, dmax=4, normals=None):
    """A random laminate whose fraction is exactly f: two random subtrees, one richer and one poorer
    in phase 1 than f, joined by the share that gives f."""
    while True:
        d = rng.randint(max(dmin, 1), dmax)
        a, b = random_tree(rng, d - 1, normals), random_tree(rng, rng.randint(0, d - 1), normals)
        fa, fb = Laminate(a).f, Laminate(b).f
        if (fa - f) * (fb - f) < 0:
            n = rng.choice(normals) if normals else rational_normal(rng)
            return Laminate(Node(n, (f - fb) / (fa - fb), a, b))


def random_laminate(rng, dmin=1, dmax=4, normals=None, need_both=True):
    while True:
        lam = Laminate(random_tree(rng, rng.randint(dmin, dmax), normals))
        if not need_both or 0 < lam.f < 1:
            return lam
