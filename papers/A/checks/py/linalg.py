"""Small dense linear algebra over any field: Fraction, mpmath numbers, floats or sympy.

Matrices are lists of rows. Nothing here rounds, so with Fraction entries every result is exact.
"""


class QC:
    """A complex number with Fraction parts (exact complex arithmetic)."""

    def __init__(self, re, im=0):
        self.re, self.im = re, im

    @staticmethod
    def _c(x):
        return x if isinstance(x, QC) else QC(x, 0)

    def __add__(self, o):
        o = QC._c(o)
        return QC(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return QC(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-QC._c(o))

    def __rsub__(self, o):
        return QC._c(o) - self

    def __mul__(self, o):
        o = QC._c(o)
        return QC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = QC._c(o)
        d = o.re * o.re + o.im * o.im
        return self * QC(o.re / d, -o.im / d)

    def __rtruediv__(self, o):
        return QC._c(o) / self

    def abs2(self):
        return self.re * self.re + self.im * self.im


def zeros(m, n, z=0):
    return [[z for _ in range(n)] for _ in range(m)]


def eye(n, one=1):
    return [[one if i == j else 0 * one for j in range(n)] for i in range(n)]


def T(A):
    return [list(r) for r in zip(*A)]


def mul(A, B):
    Bt = T(B)
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]


def add(A, B):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def sub(A, B):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(A, B)]


def scal(c, A):
    return [[c * a for a in r] for r in A]


def matvec(A, x):
    return [sum(a * b for a, b in zip(r, x)) for r in A]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def quad(x, A, y=None):
    """x . A y"""
    return dot(x, matvec(A, x if y is None else y))


def col(A, j):
    return [r[j] for r in A]


def solve(A, B):
    """Solve A X = B by Gauss-Jordan elimination with the largest pivot (exact for Fraction)."""
    n = len(A)
    M = [list(A[i]) + list(B[i]) for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M[i][c]))
        if M[p][c] == 0:
            raise ZeroDivisionError("singular matrix")
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        M[c] = [x / piv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [a - fac * b for a, b in zip(M[i], M[c])]
    return [r[n:] for r in M]


def inv(A):
    one = A[0][0] ** 0 if not isinstance(A[0][0], int) else 1
    return solve(A, eye(len(A), one))


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def psd2(A):
    """A symmetric 2x2 matrix is positive semidefinite."""
    return A[0][0] >= 0 and A[1][1] >= 0 and det2(A) >= 0


def pd2(A):
    return A[0][0] > 0 and det2(A) > 0


def norm_le_sym2(D, c):
    """||D|| <= c for a symmetric 2x2 D, decided exactly: c I - D and c I + D are both PSD."""
    I = eye(2, c ** 0 if not isinstance(c, int) else 1)
    return psd2(sub(scal(c, I), D)) and psd2(add(scal(c, I), D))


def is_zero(A):
    return all(a == 0 for r in A for a in r)


def maxabs(A):
    return max(abs(a) for r in A for a in r)
