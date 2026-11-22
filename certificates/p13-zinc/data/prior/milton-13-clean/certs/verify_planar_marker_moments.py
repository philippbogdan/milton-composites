"""Certify the optimum of the complete planar weak-cubic marker moment relaxation."""

import argparse
import itertools
import math
from decimal import Decimal as D, localcontext
from functools import lru_cache

import numpy as np
import sympy as sp

from verify_planar_cubic_ceiling import FREE, positive, row, symbol_matrices


R = sp.Rational
PARITIES = ((0, 3, 7), (4, 8), (1, 5), (2, 6))
OFF = tuple(pair for ix in PARITIES for pair in itertools.combinations(ix, 2))
COUNT = 18


@lru_cache(None)
def angular_basis():
    """Angular harmonics about z in the raw Cartesian coordinates of (P10)."""
    x, y, z = sp.symbols('x y z')
    h = x*x+y*y+z*z
    harmonics = (35*z**4-30*z*z*h+3*h*h,
                 x*z*(7*z*z-3*h), y*z*(7*z*z-3*h),
                 (x*x-y*y)*(7*z*z-h), 2*x*y*(7*z*z-h),
                 z*x*(x*x-3*y*y), z*y*(3*x*x-y*y),
                 x**4-6*x*x*y*y+y**4, 4*x*y*(x*x-y*y))
    G, X1, X2, _, Z2 = map(sp.Matrix, symbol_matrices())
    columns = []
    for h_ in harmonics:
        poly = sp.Poly(h_, x, y, z)
        entries = []
        for k in FREE:
            a = tuple(k.count(i) for i in range(3))
            multiplicity = 24//math.prod(math.factorial(n) for n in a)
            entries.append(12*poly.coeff_monomial(a)/multiplicity)
        col = sp.Matrix(entries)
        size = math.isqrt(int((col.T*G*col)[0]))
        columns.append(col/size)
    b = sp.Matrix.hstack(*columns)
    metric = b.T*G*b
    assert metric.is_diagonal() and all(v >= 1 for v in metric.diagonal())
    eigen_z2 = sp.diag(R(12, 35), R(2, 7), R(2, 7), R(1, 7), R(1, 7), 0, 0, 0, 0)
    assert b.T*Z2*b == metric*eigen_z2
    x1, x2 = b.T*X1*b, b.T*X2*b
    for left, right in itertools.combinations(PARITIES, 2):
        assert x1.extract(left, right).is_zero_matrix and x2.extract(left, right).is_zero_matrix
    return list(metric.diagonal()), x1, x2


def check_material_identities():
    a, b = sp.symbols('a b')
    s = (a, b, 1-a-b)
    z = sum(x*y for x, y in itertools.combinations(s, 2))
    w = sp.prod(s)
    t = R(2, 5)-2*z
    k2 = R(6, 5)
    # C = K:(uu) = diag(s) - (I + 2uu^T)/5 in the grain axes.
    norm_c = sum(x*x for x in s)/5+R(1, 25)
    norm_cu = sum(x*(x-R(3, 5))**2 for x in s)
    assert sp.expand(norm_c/k2-R(2, 15)-t/6) == 0
    p2 = (7/k2)*(norm_c-2*norm_cu+t*t/2)
    assert sp.expand(p2-R(35, 3)*(z*z-3*w)) == 0
    # Fourth powers of the entries of the half-turn 2uu^T - I.
    fourth = sum((2*x-1)**4 for x in s)+32*sum(x*x*y*y for x, y in itertools.combinations(s, 2))
    odd = R(5, 12)*(3-fourth)
    assert sp.expand(odd-R(20, 3)*(z-4*z*z+6*w)) == 0


def material(y):
    m, b1, b2 = y[:5], y[5], y[6]
    z = m[1]-3*m[2]/4+b1/4
    z2 = m[2]-3*m[3]/2+9*m[4]/16+b2/16
    w = (m[2]-m[3])/4
    t = R(2, 5)-2*z
    p0 = R(175, 48)*(R(4, 25)-8*z/5+4*z2)
    p2 = R(35, 3)*(z2-3*w)
    odd = R(20, 3)*(z-4*z2+6*w)
    p1 = R(7, 2)*(R(2, 15)+t/6-R(12, 35)*p0-p2/7)
    return t, (p0, p1, p2, odd-p1, 1-p0-p2-odd)


def data(r, y):
    m, b1, b2, v = y[:5], y[5], y[6], y[7]
    t, powers = material(y)
    H = sp.Matrix(3, 3, lambda i, j: m[i+j])
    Hloc = sp.Matrix(2, 2, lambda i, j: m[i+j+1]-m[i+j+2])
    B = sp.Matrix([[1-m[0], b1], [b1, b2]])
    Bdet = sp.Matrix([[b1-b2]])
    mean = sp.Matrix([[v, t], [t, R(48, 175)]])
    metric, X1, X2 = angular_basis()
    diag = [powers[0]-v]
    for order in range(1, 5):
        share = y[7+order]
        diag.extend((share, powers[order]-share))
    wave = sp.diag(*(a/g for a, g in zip(diag, metric)))
    for (i, j), value in zip(OFF, y[12:], strict=True):
        wave[i, j] = wave[j, i] = value
    q = 2*X1+(3*r-2)*X2
    cost = sum(a*b for a, b in zip(q, wave))
    return [H, Hloc, B, Bdet, mean, *(wave.extract(ix, ix) for ix in PARITIES)], cost


def interior():
    y = [R(1, 2*(j+1)) for j in range(5)] + [R(1, 4), R(1, 6)] + [R(0)]*11
    t, p = material(y)
    y[7] = (p[0]+R(175, 48)*t*t)/2
    y[8:12] = [pj/2 for pj in p[1:]]
    return y


@lru_cache(None)
def program(r):
    zero = [R(0)]*COUNT
    base, const = data(r, zero)
    directions = [[] for _ in base]
    c = []
    for i in range(COUNT):
        e = zero.copy()
        e[i] = R(1)
        blocks, ci = data(r, e)
        c.append(ci-const)
        for dest, b, a in zip(directions, blocks, base):
            dest.append(b-a)
    return base, directions, const, sp.Matrix(c)


def traced(a, b):
    return sum(v*a[j, i] for (i, j), v in b.todok().items())


def certify(r, y, alpha):
    assert alpha > 0
    _, directions, _, c = program(r)
    slacks, lower = data(r, y)
    if max(map(abs, y)) > 1 or not all(positive(s.tolist()) for s in slacks):
        raise ArithmeticError('candidate failed exact feasibility')
    dim = sum(m.rows for m in slacks)
    residual = c.copy()
    for s, deriv in zip(slacks, directions):
        inv = s.inv()
        residual += alpha*sp.Matrix([traced(inv, v) for v in deriv])
    # All feasible coordinates are in [-1,1], including the wave covariance entries.
    upper = lower+dim*alpha+2*sum(abs(v) for v in residual)
    return lower, upper


def check_two_multiplier_witness():
    """A datum satisfying the two contractions (P9) at r=1/5."""
    metric, x1, x2, z1, z2 = map(sp.Matrix, symbol_matrices())
    waves = [sp.Matrix(v) for v in ((0, 4, 0, 0, 0, -3, 0, 0, 0),
                                     (0, 0, 30, 0, 0, 0, -7, 0, 0),
                                     (0, 0, 1, 0, 0, 0, 0, 0, 0))]
    norms = [v.dot(metric*v) for v in waves]
    forms = (metric, z1, z2, 2*x1-R(7, 5)*x2)
    features = sp.Matrix([[v.dot(a*v)/n for v, n in zip(waves, norms)] for a in forms])
    t = -R(1, 600)
    mean_power = R(175, 48)*t*t
    weights = features[:3, :].inv()*sp.Matrix([1-mean_power, R(1, 3)-4*mean_power/7,
                                                R(2, 15)+t/6-12*mean_power/35])
    energy = (features[3, :]*weights)[0]
    assert min(weights) > 0 and energy == R(3433784099, 5114880000)
    slope = sum(3*a*v.dot(x2*v)/n for a, v, n in zip(weights, waves, norms))
    assert slope == R(292123333, 340992000)
    # Every wave has zero zonal component, so t must be constant on the grains.
    assert all(v.dot(sp.Matrix(row((2, 2, 2, 2)))) == 0 for v in waves)
    diff = sp.Matrix(row((0, 0, 2, 2)))-sp.Matrix(row((1, 1, 2, 2)))
    cross = sp.Matrix(row((0, 1, 2, 2)))
    p2 = sum(a*R(7, 2)*(diff.dot(v)**2+4*cross.dot(v)**2)/n
             for a, v, n in zip(weights, waves, norms))
    z = R(1, 5)-t/2
    w = (z*z-3*p2/35)/3
    disc = z*z-4*z**3-4*w+18*z*w-27*w*w
    assert disc == -R(5126231179, 4194304000000)
    return energy


def check_chords(upper):
    center = R(1, 5)
    energy, slope = R(3433784099, 5114880000), R(292123333, 340992000)
    assert energy-upper > R(48213, 10**8)
    for end, crossing, test in ((R(1, 6), R(9, 14), R(172, 1000)),
                                (R(1, 4), R(5, 7), R(24, 100))):
        chord = upper+(crossing-upper)*(test-center)/(end-center)
        assert energy+slope*(test-center) > chord


def check_dual_caps():
    """Fixed rational multipliers. Only Gram positivity and two univariate root counts are needed."""
    caps = [
        (R(0), (55479403758206, 55644707559042, 56206677519233, 57363489311817, 59445435725196),
         95254892021, 569779639716),
        (R(1, 5), (66210420262587, 66889793126971, 65904132088541, 67479587059964, 67335747034323),
         -50947774466, 670850150435),
    ]
    metric, x1, x2 = angular_basis()
    x = sp.symbols('x')
    # Dirac material moments on the repeated-coordinate curve and the edge.
    curves = ([x**j for j in range(5)]+[R(0), R(0)], [R(0)]*5+[x, x*x])
    for r, numerators, tangent, target in caps:
        d = [R(z, 10**14) for z in numerators]
        tau, upper = R(tangent, 10**14), R(target, 10**12)
        majorant = sp.diag(*(g*d[(i+1)//2] for i, g in enumerate(metric)))
        slack = majorant-2*x1-(3*r-2)*x2
        assert d[0] > 0 and all(positive(slack.extract(ix, ix).tolist()) for ix in PARITIES)
        for curve in curves:
            t, powers = material(curve)
            value = sum(a*p for a, p in zip(d, powers))+R(175, 48)*d[0]*(tau*tau-2*tau*t)
            poly = sp.Poly(upper-value, x)
            assert poly.eval(0) > 0 and poly.eval(1) > 0 and poly.count_roots(0, 1) == 0
        print(f'r={r}  fixed rational upper certificate {target}/1000000000000', flush=True)


def decimal(q):
    return D(int(q.p))/D(int(q.q))


def array(matrix):
    return np.array([decimal(x) for x in matrix], dtype=object).reshape(matrix.shape)


def inverse_pd(a):
    """Return determinant and inverse when the leading minors are positive."""
    x = a[0, 0]
    if x <= 0:
        return None
    if len(a) == 1:
        return x, np.array([[1/x]])
    y, z = a[0, 1], a[1, 1]
    minor = x*z-y*y
    if minor <= 0:
        return None
    if len(a) == 2:
        return minor, np.array([[z, -y], [-y, x]])/minor
    u, v, w = a[0, 2], a[1, 2], a[2, 2]
    p, q, s = z*w-v*v, u*v-y*w, y*v-z*u
    det = x*p+y*q+u*s
    if det <= 0:
        return None
    t = y*u-x*v
    return det, np.array([[p, q, s], [q, x*w-u*u, t], [s, t, minor]])/det


def barrier(blocks, point, derivatives):
    """Use the block determinant product for the logarithmic line search."""
    det = D(1)
    g = np.full(COUNT, D(0))
    h = np.full((COUNT, COUNT), D(0))
    for base, indices, coeff in blocks:
        slack = base+np.tensordot(point[indices], coeff, axes=1)
        pair = inverse_pd(slack)
        if pair is None:
            return None
        det *= pair[0]
        if derivatives:
            v = pair[1] @ coeff
            g[indices] += v.trace(axis1=1, axis2=2)
            flat = v.reshape(len(indices), -1)
            h[np.ix_(indices, indices)] += flat @ v.transpose(0, 2, 1).reshape(flat.shape).T
    return det, g, h


def newton_direction(h, g):
    """Solve the positive definite Newton system by elimination."""
    h, g = h.copy(), g.copy()
    for i in range(COUNT-1):
        factor = h[i+1:, i]/h[i, i]
        h[i+1:, i+1:] -= np.outer(factor, h[i, i+1:])
        g[i+1:] -= factor*g[i]
    for i in range(COUNT-1, -1, -1):
        g[i] = (g[i]-sum(h[i, i+1:]*g[i+1:]))/h[i, i]
    return g


def numerical_enclosure(r, digits):
    """A numerical search supplies witnesses. Only exact verification sets the bounds."""
    base, directions, _, c = program(r)
    with localcontext() as ctx:
        ctx.prec = max(50, 3*digits+30)
        blocks = []
        for b, ds in zip(base, directions):
            indices = np.array([i for i, e in enumerate(ds) if e.todok()])
            blocks.append((array(b), indices, np.stack([array(ds[i]) for i in indices])))
        cost = array(c).ravel()
        point = np.array([decimal(q) for q in interior()])
        alpha = D(1)
        tolerance = D(10)**-digits
        while True:
            final = 19*alpha <= tolerance/2
            for _ in range(100):
                determinant, gradient, hessian = barrier(blocks, point, True)
                gradient += cost/alpha
                if final and max(abs(gradient))*alpha <= tolerance/(8*COUNT):
                    exact = [R(str(v)) for v in point]
                    lo, hi = certify(r, exact, R(str(alpha)))
                    if hi-lo <= R(4, 5*10**digits):
                        return lo, hi
                direction = newton_direction(hessian, gradient)
                decrement = gradient @ direction
                if not final and decrement < D('0.00001'):
                    break
                step = D(1)
                slope = (cost @ direction)/alpha
                for _ in range(ctx.prec*4):
                    trial = point+step*direction
                    result = barrier(blocks, trial, False)
                    if result is not None and (result[0]/determinant).ln()+step*slope >= step*decrement/4:
                        point = trial
                        break
                    step /= 2
                else:
                    raise ArithmeticError('line search lost precision')
            else:
                raise ArithmeticError('Newton iteration did not converge')
            alpha /= 5


def enclose(r, digits):
    try:
        return numerical_enclosure(r, digits)
    except ArithmeticError:
        # Strict feasibility and the interior log-barrier maximizer guarantee
        # termination of this exact fallback even when Newton loses precision.
        width = R(1, 10**digits)
        alpha = width/40
        grid = 1
        while True:
            values = [R(i, grid) for i in range(-grid, grid+1)]
            for point in itertools.product(values, repeat=COUNT):
                blocks, _ = data(r, point)
                if all(positive(s.tolist()) for s in blocks):
                    lo, hi = certify(r, point, alpha)
                    if hi-lo <= 4*width/5:
                        return lo, hi
            grid *= 2


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('ratio', type=R, nargs='*', default=[])
    ap.add_argument('--digits', type=int, default=10, help='absolute enclosure width 10^(-digits)')
    ap.add_argument('--caps', action='store_true', help='only check the two fixed upper certificates')
    args = ap.parse_args()
    if args.digits < 1:
        ap.error('--digits must be positive')
    if any(not 0 <= r <= R(1, 2) for r in args.ratio):
        ap.error('ratios must be in [0,1/2]')
    check_material_identities()
    check_dual_caps()
    if args.caps:
        raise SystemExit(0)
    print('two-multiplier relaxation at 1/5 admits', check_two_multiplier_witness(), flush=True)
    for r in args.ratio or [R(0), R(1, 12), R(1, 5), R(7, 24), R(9, 20), R(1, 2)]:
        lo, hi = enclose(r, args.digits)
        if r == R(1, 5) and args.digits >= 10:
            check_chords(hi)
        if r == R(1, 12) and args.digits >= 10:
            g, rho = R(17, 28), R(3, 10000)
            finite_contrast = g*(1-rho)/(1+rho)
            assert hi < finite_contrast < g
            assert (g-hi)**2/(32*g*g) > R(75, 10**9)
            assert (finite_contrast-hi)**2/(32*g*g) > R(28, 10**9)
        if r in (0, R(1, 12)) and args.digits >= 10:
            d = R(94, 100000)
            assert R(4, 7)+3*r/7-hi > d
            assert R(3, 25)*(d-(R(17, 14)-d)*R(3, 5000)) > R(1, 40000)
        scale = 10**(args.digits+1)
        left, right = int(sp.floor(scale*lo)), int(sp.ceiling(scale*hi))
        assert right-left <= scale//10**args.digits
        print(f'r={r}  [{left}/{scale}, {right}/{scale}]', flush=True)
