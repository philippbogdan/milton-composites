"""Exact soft-strain trials and isotropic root bounds for cubic crystals."""

import sympy as sp

R = sp.Rational
BASIS = [sp.diag(1, -1, 0), sp.diag(1, 1, -2)]
for i, j in ((0, 1), (0, 2), (1, 2)):
    b = sp.zeros(3)
    b[i, j] = b[j, i] = 1
    BASIS.append(b)
METRIC = sp.diag(*[(b*b).trace() for b in BASIS])


def coords(tensor):
    return METRIC.inv()*sp.Matrix([(b*tensor).trace() for b in BASIS])


def off_diagonal_soft(h):
    """Use crystal axes diagonalizing h. The two diagonal hard strains span h and dev(h^2)."""
    cols = sp.Matrix.hstack(coords(h), coords(h*h))
    gram = cols.T*METRIC*cols
    assert h.trace() == 0 and gram.det() > 0
    return sp.eye(5)-cols*gram.inv()*cols.T*METRIC


def stress_space(normal):
    n = sp.Matrix(normal)
    return sp.Matrix.hstack(*sp.Matrix.hstack(*(n.cross(b*n) for b in BASIS)).nullspace())


def rotated(s, r):
    assert r.T*r == sp.eye(3) and r.det() == 1
    t = sp.Matrix.hstack(*(coords(r*b*r.T) for b in BASIS))
    return t*s*t.inv()


def quaternion(q):
    w, x, y, z = q
    return sp.Matrix([[w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)],
                      [2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)],
                      [2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z]])/sum(v*v for v in q)


def laminate(s, t, n, f):
    """Compliance of the constrained strain trials; null Gram directions contribute zero."""
    assert 0 < f < 1
    z = stress_space(n)
    gram = z.T*METRIC*((1-f)*s+f*t)*z
    _, pivots = gram.rref()
    active = z[:, list(pivots)]
    correction = (s-t)*active*gram.extract(pivots, pivots).inv()*active.T*METRIC*(s-t)
    return f*s+(1-f)*t-f*(1-f)*correction


def root_terms(s, normal):
    z = stress_space(normal)
    inv = (z.T*METRIC*s*z).inv()
    constant = (inv*z.T*METRIC*z).trace()
    quadratic = (s-s*z*inv*z.T*METRIC*s).trace()
    assert constant > 0 and quadratic >= 0
    return constant, quadratic


def matched_pair(h, v, n, f):
    n = sp.Matrix(n)
    p = n*n.T/n.dot(n)
    jump = v-p*v-v*p+2*p*v*p
    assert n.cross(jump*n).is_zero_matrix
    first = off_diagonal_soft(h+(1-f)*jump)
    second = off_diagonal_soft(h-f*jump)
    s = laminate(first, second, n, f)
    assert s.rank() == 3 and (s*coords(h)).is_zero_matrix
    return s


def initial_example():
    h = sp.diag(0, 1, -1)
    v = sp.Matrix([[6, 3, 1], [3, -2, 4], [1, 4, -4]])/4
    s = matched_pair(h, v, (0, 1, 1), R(1, 2))
    s = laminate(s, rotated(s, sp.diag(-1, 1, -1)), (1, 0, 0), R(1, 2))
    assert s.rank() == 4 and (s*coords(h)).is_zero_matrix
    s = laminate(s, rotated(s, quaternion((-3, -2, 4, 3))), (4, 3, 4), R(1, 2))
    assert s.rank() == 5
    a, c = root_terms(s, (1, -3, 4))
    cap = R(2584771, 10**6)
    assert a-cap-c*cap**2 < 0
    print('off-diagonal soft strain trial: 2*mu_min/delta <', cap)


if __name__ == '__main__':
    initial_example()
