"""Verify the spectral enclosure and dilute limits on exact planar bulk edges."""

import sympy as sp

from verify_planar_branch_laminates import bulk_edge_grain


def verify_planar_dilute_edge():
    f, k, m, n = sp.symbols("f k m n", positive=True)
    p, delta = 1-f, n-m
    a, b = 1/(k+m), 1/m
    g, c = (a+b)/2, (b-a)/2
    h = p*g
    v = sp.Symbol("v")
    polynomial = v**2 - (1+p)*g*v + p*a*b
    q = 1+(1+p)*g*delta+p*a*b*delta**2
    transform = (1+g*delta)/q
    outer = m+f*delta*transform
    inner = m+f*delta/(1+h*delta)
    assert sp.factor(polynomial.subs(v, h)+p*c**2) == 0
    assert sp.factor(polynomial.subs(v, b)-f*b*c) == 0
    assert sp.factor(q-p*(1+a*delta)*(1+b*delta)-f*(1+g*delta)) == 0
    assert sp.factor(outer-inner-f*p*c**2*delta**3/(q*(1+h*delta))) == 0
    closed = n*(2*m*(k+n)-f*k*(m-n))/(2*n*(k+n)+f*(m-n)*(k+2*n))
    assert sp.factor(outer-closed) == 0
    l = sp.Symbol("l", positive=True)
    def edge_terms(volume, matrix_bulk, matrix_shear, core_shear):
        change = matrix_shear-core_shear
        top = core_shear*(2*matrix_shear*(matrix_bulk+core_shear)-volume*matrix_bulk*change)
        bottom = 2*core_shear*(matrix_bulk+core_shear)+volume*change*(matrix_bulk+2*core_shear)
        return top, bottom

    low_top, low_bottom = edge_terms(p, l, n, m)
    high_top, high_bottom = edge_terms(f, k, m, n)
    threshold = 1/n-1/m-2*(1/l-1/k)
    assert sp.factor(low_top*high_bottom-high_top*low_bottom-f*p*(m-n)**2*k*l*m*n*threshold) == 0
    equality = {f: sp.S.Half, k: 1, l: sp.S.Half, m: 1, n: sp.Rational(1, 3)}
    assert (low_top/low_bottom).subs(equality) == closed.subs(equality) == sp.Rational(7, 13)
    assert sp.factor(sp.limit(delta*transform, n, sp.oo)-(m+k/2)/p) == 0
    assert sp.factor(m*transform.subs(n, 0)-m/f) == 0

    # Work with symbolic coefficients so this also checks the reweighted residual.
    total, product, endpoint, contrast = sp.symbols("S P b d", nonzero=True)
    poly = v**2-total*v+product
    residual = poly**2/(v*(endpoint-v))
    at_zero = product**2/endpoint
    at_end = poly.subs(v, endpoint)**2/endpoint
    remainder = sp.cancel(residual+v**2-at_zero/v-at_end/(endpoint-v))
    assert sp.Poly(remainder, v).degree() <= 1
    scale = contrast**2*(1+contrast*endpoint)/(1+total*contrast+product*contrast**2)**2
    weighted = (scale*residual+1)/(1+contrast*v)
    weighted -= scale*(at_zero/v+at_end/((1+contrast*endpoint)*(endpoint-v)))
    assert sp.Poly(sp.cancel(weighted), v).degree() <= 1

    tau = sp.Symbol("tau", positive=True)
    assert sp.factor(sp.limit(closed.subs(n, m*f*tau), f, 0)-2*m*tau/(1+2*tau)) == 0
    assert sp.factor(sp.limit(inner.subs(n, m*f*tau), f, 0)-m) == 0
    assert sp.factor(sp.diff(closed, n).subs(n, 0)-(2-f)/f) == 0
    grid_shift = n*(1+f/(3*p))
    grid = 1/(f/(n+grid_shift)+p/(m+grid_shift))-grid_shift
    ratio = (f*p*(m-n)**2*(f*k+(6-4*f)*n)
             / ((2*m*(k+n)-f*k*(m-n))*(3*f*p*(m-n)+(6-5*f)*n)))
    assert sp.factor(grid/closed-1-ratio) == 0
    assert sp.factor(ratio.subs(n, 0)-f/(3*(2-f))) == 0

    # Compare independent finite layer tensors on both sides of common shear.
    for volume, core_bulk, core_shear in [
        (sp.Rational(1, 10), 2, 2), (sp.Rational(1, 7), 5, sp.Rational(1, 20)),
        (sp.Rational(1, 2), sp.Rational(1, 4), 13),
        (sp.Rational(4, 5), sp.Rational(3, 2), sp.Rational(7, 8)),
    ]:
        data = {f: volume, k: 1, m: 1, n: core_shear}
        core = tuple(map(sp.Rational, (core_bulk, core_shear)))
        grain = bulk_edge_grain((sp.S.One, sp.S.One), core, volume)
        bulk, first, second = grain.diagonal()
        assert grain == sp.diag(bulk, first, second)
        assert bulk == 1/(volume/(core[0]+1)+(1-volume)/2)-1
        attained = bulk/(sp.sqrt((1+bulk/first)*(1+bulk/second))-1)
        bound = outer.subs(data)
        gap = sp.sign(core_shear-1)*(bound-attained)
        error = (f**3*p*c**2*abs(delta)**3/q**2).subs(data)
        assert sp.sign(gap-error*min(1, core_shear)) >= 0
        assert sp.sign(error*max(1, core_shear)-gap) >= 0
        assert sp.sign((attained-inner.subs(data))*(core_shear-1)) >= 0

    example = {f: sp.Rational(1, 10), k: 1, m: 1, n: 2}
    assert inner.subs(example) == sp.Rational(71, 67)
    assert outer.subs(example) == sp.Rational(122, 115)
    assert (f**3*p*c**2*delta**3*n/(m*q**2)).subs(example) == sp.Rational(9, 661250)
    print("Planar exact-bulk shear enclosures, finite laminate errors and dilute limits verified.")


def check_interior_two_pole():
    f, P, L, m, t = sp.symbols("f P L m t", positive=True)
    p = 1-f
    h = p*(1-L/2)
    A, C = (1+P/(2*m))/p, 1/f
    t0, t1, t2, t3 = A+C, C, C-1, C-1-h
    determinant = t0*t2-t1**2
    total, prod = p+(m/P+f/2)*L, p*m*L/P
    assert sp.factor(determinant-P/(2*m*f)) == 0
    assert sp.factor(total*determinant-t0*t3+t1*t2) == 0
    assert sp.factor(prod*determinant-t1*t3+t2**2) == 0
    G = (1+(total-h)*t)/(1+total*t+prod*t**2)
    shift = m*p*t/(1/G-1)-m
    n, H = m*(1+t), m*L/(1-L)
    assert sp.factor(shift-n/(1+2*n/P+2*m*(1/H-1/P))) == 0
    z, k, l, u = sp.symbols("z k l u", positive=True)
    P, other = (1-z)*k+z*l, z*k+(1-z)*l
    H = (k*l+u*P)/(other+u)
    gap = u*z*(1-z)*(k-l)**2/(P*(k*l+u*P))
    assert sp.factor(u*(1/H-1/P)-gap) == 0
    assert sp.factor(sp.diff(gap, u)-z*(1-z)*(k-l)**2*k*l/(P*(k*l+u*P)**2)) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_dilute_edge()
    check_interior_two_pole()
