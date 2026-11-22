"""Laminate limits used in the complete dilute singular rectangles."""

import sympy as sp


def verify_dilute_singular():
    f, g, k, m, L, A, C = sp.symbols("f g k m L A C", positive=True)

    def shifted(weight, x, y, s):
        return 1/(weight/(x+s)+(1-weight)/(y+s))-s

    def spatial(l, n):
        return n*(9*l+8*n)/(6*(l+2*n))

    def planar(l, n):
        return l*n/(l+2*n)

    for beta, shear in [(sp.S.One, planar), (sp.Rational(4, 3), spatial)]:
        def inner(l, n):
            return shifted(f/g, l, k, beta*n), shifted(f/g, n, m, shear(l, n))

        fluid = 1/(1/k+1/(g*L))
        bulk, modulus = inner(f*L, f**2)
        assert sp.factor(sp.limit(bulk, f, 0)-fluid) == 0
        assert sp.limit(modulus, f, 0) == 0
        assert sp.factor((1-g)/k+g/fluid-1/k-1/L) == 0
        assert sp.limit(shifted(g, fluid, k, beta*m), g, 0) == k
        assert sp.limit(shifted(g, 0, m, shear(k, m)), g, 0) == m

        bulk, modulus = inner(A/f, f**-2)
        assert sp.factor(sp.limit(bulk, f, 0)-k-A/g) == 0
        if shear is spatial:
            assert sp.limit(modulus, f, 0) == sp.oo
            assert sp.factor((1-g)*k+g*(k+A/g)-k-A) == 0
            assert sp.limit(shifted(g, k+A/g, k, beta*m), g, 0) == k
        else:
            assert sp.factor(sp.limit(modulus, f, 0)-m-A/(2*g)) == 0

    l, n = sp.symbols("l n", positive=True)
    translation = (1/n-1/l)/2
    canonical = 2/(1/l+1/n)
    assert sp.factor(1/(1/l+translation)-canonical) == 0
    assert sp.factor(1/(1/n-translation)-canonical) == 0
    stiff = 2*C/f
    assert sp.factor(sp.limit(shifted(f, stiff, k, stiff), f, 0)-k-C) == 0
    assert sp.factor(sp.limit(shifted(f, stiff, m, planar(stiff, stiff)), f, 0)-m-C/2) == 0
    print("Dilute fluid, shear-rigid and rigid rectangle limits and the planar compliance translation verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_dilute_singular()
