"""Check both BEYOND_K.md bands by exact polynomial and conductor arithmetic."""
import sympy as sp


r, k, z = sp.symbols("r k z")
R = sp.Rational


def signs(polynomial, variable, lo, hi):
    degree = sp.degree(polynomial, variable)
    transformed = sp.cancel((1+z)**degree * polynomial.subs(variable, (lo+hi*z)/(1+z)))
    return [sp.sign(c) for c in sp.Poly(transformed, z).all_coeffs()[::-1]]


def equations(f):
    h = f+3*r-1
    t, w, ell = 1-h, h-r, h-k
    g = (r-k)/(r-w)
    b = (k-w)*(t-h)
    e = ((1-k)*w-b)/g
    mu = (k-ell)/(r-ell)
    x = (w*e+(r-w)*t*w)/r
    zz = (w*((1-k)*r-(1-g)*e)+(r-w)*t*ell)/r
    j = (1-r)*ell
    p = (1-mu)*(1-r)*k+mu*x
    a = (2*r-h)*(t-h)
    hz = (ell*e+(r-ell)*t*w)/r
    vm = w*j/ell + (1-w/ell)*t*w
    vh = w*hz/ell + (1-w/ell)*t*w
    n = (1-r)*w
    assert sp.cancel(w*(1-w)-e - (k-w)*(a-n)/(r-k)) == 0
    assert sp.cancel(zz-j - w*(k-w)*(a-n+r*(r-k))/(r*(r-k))) == 0
    return sp.Poly(sp.cancel(128*r*(r-k)*(p-b)), k), [e, j-b, vm-a, a-vh]


def certify(f, F, tests, sample, k_bracket):
    if f == R(1, 4):
        lo, hi = R(401, 1000), R(803, 2000)
        endpoint = (39-sp.sqrt(177))/64
        s = 30720*r**4-61248*r**3+43024*r**2-12684*r+1323
        d = 72*r**2-86*r+21
        g = 2688*r**3-3856*r**2+1584*r-189
        allowed_extra = [64*r**2-78*r+21]
        expected = [[-1,1,1,1,1],[-1,-1,-1],[-1]*4]
    else:
        lo, hi, endpoint = R(19,125), R(5,32), R(5,32)
        s = 30720*r**4-34240*r**3+12432*r**2-1700*r+75
        d = 72*r**2-50*r+5
        g = 896*r**3-656*r**2+112*r-5
        allowed_extra = []
        expected = [[-1,1,1,1,1],[-1,-1,-1],[1,-1,-1,-1]]
        assert s.subs(r,R(61,400)) > 0 and g.subs(r,R(61,400)) > 0
    assert [signs(x,r,lo,hi) for x in [s,d,g]] == expected
    for x, q in zip(tests, [s,d,g,1]):
        numerator = sp.factor(x).as_numer_denom()[0]
        other = sp.cancel(sp.resultant(F.as_expr(),numerator,k)/q)
        for extra, _ in sp.factor_list(other)[1]:
            if extra in allowed_extra:
                assert extra.subs(r,endpoint).simplify() == 0
            else:
                assert sp.degree(extra,r) == 1
                assert not lo <= sp.solve(extra,r)[0] < endpoint
    kl, ku = k_bracket
    assert F.as_expr().subs({r:sample,k:kl}) > 0 > F.as_expr().subs({r:sample,k:ku})
    for x in tests:
        n, d = sp.factor(x.subs(r,sample)).as_numer_denom()
        assert signs(sp.sign(d.subs(k,kl))*n,k,kl,ku) == [1,1]


def direct_tree(f, sample, F):
    aa, bb, cc = (coef.subs(r,sample) for coef in F.all_coeffs())
    radical = sp.sqrt(bb**2-4*aa*cc)
    field = sp.QQ.algebraic_field(radical)
    v = field.convert
    fc, rr = v(f), v(sample)
    kk = (-v(bb)-field.from_sympy(radical))/(2*v(aa))
    h = fc+3*rr-1
    t, w, ell = 1-h, h-rr, h-kk
    g = (rr-kk)/(rr-w)
    b = (kk-w)*(t-h)
    e = ((1-kk)*w-b)/g
    j = (1-rr)*ell
    zz = (w*((1-kk)*rr-(1-g)*e)+(rr-w)*t*ell)/rr
    mu = (kk-ell)/(rr-ell)
    a = (2*rr-h)*(t-h)
    hz = (ell*e+(rr-ell)*t*w)/rr
    vm, vh = w*j/ell+(1-w/ell)*t*w, w*hz/ell+(1-w/ell)*t*w
    theta = (a-vh)/(vm-vh)
    for contrast in [R(1,9), R(2), R(17)]:
        pure1, pure2 = (v(contrast),)*3, (field.one,)*3

        def stack(i, plies):
            assert sum(f for f,_ in plies) == field.one
            return tuple(field.one/sum(f/p[j] for f,p in plies) if i == j
                         else sum(f*p[j] for f,p in plies) for j in range(3))

        def pair(i, share, a, b):
            return stack(i, [(share,a),(1-share,b)])

        def simple(i, share):
            return pair(i,share,pure1,pure2)

        def kh(i, j, n, a, b):
            total = (t-b)/t
            prop = t*(h-b)/(h*(t-b))
            core = stack(n, [(total*(1-prop),simple(j,t)),(total*prop,simple(i,t)),
                             (1-total,pure2)])
            return pair(j,(a+b-h)/b,core,simple(i,t))

        def G(i, j, n):
            lower = pair(n,e/(w*(1-w)),simple(j,1-w),simple(i,1-w))
            upper = pair(j,e/(rr*(1-rr)),simple(n,1-rr),simple(i,1-rr))
            return pair(i,g,lower,upper)

        cell = pair(1,w/rr,G(0,1,2),kh(1,0,2,kk,rr))
        cell = pair(0,(j-b)/(zz-b),cell,(cell[0],cell[2],cell[1]))
        m = pair(2,1-mu,simple(1,1-rr),cell)
        m = (m[1],m[0],m[2])
        n = pair(0,ell/rr,G(2,0,1),kh(0,1,2,rr,kk))
        n = (n[1],n[0],n[2])
        lower = stack(1, [(w/ell*theta,m),(w/ell*(1-theta),n),
                          (1-w/ell,kh(1,0,2,rr,kk))])
        root = pair(2,w/ell,lower,kh(2,0,1,rr,rr))
        s = v(contrast-1)
        expected = 1+fc*s-fc*(1-fc)*s*s/(3*(1+rr*s))
        assert sum(root)/3 == expected


if __name__ == "__main__":
    for f, sample, kl in [(R(1,4),R(321,800),39341),(R(3,4),R(31,200),14525)]:
        F, tests = equations(f)
        certify(f,F,tests,sample,(R(kl,100000),R(kl+1,100000)))
        direct_tree(f,sample,F)
    print("Both sign certificates and six exact quadratic-field tensors passed.")
