"""Exact translation and layer calculations for the planar rigid laminate grain."""

import sympy as sp


def verify_planar_rigid():
    k, m, f, contrast = sp.symbols("k m f delta", positive=True)
    stiff_fraction = 1 - f
    harmonic_factor = 1/(f + stiff_fraction/contrast)
    d = harmonic_factor*(k+m)
    g = harmonic_factor*m
    c = d*(k-m)/(k+m)
    tangential = (f + stiff_fraction*contrast)*4*k*m/(k+m)
    normal = sp.Matrix([[tangential + c**2/d, c], [c, d]])
    normal_compliance = normal.inv().applyfunc(sp.factor)
    limiting_compliance = normal_compliance.applyfunc(lambda value: sp.factor(sp.limit(value, contrast, sp.oo)))
    assert limiting_compliance == sp.diag(0, f/(k+m))
    assert sp.limit(g, contrast, sp.oo) == m/f

    u, v, G, D = sp.symbols("u v G D", real=True)
    imag = sp.I
    translation = sp.diag(2*(u+v), 2*(u-v), -2*(u+v), -2*(u-v))
    gradient_basis = sp.Matrix([[-1, -imag, 0], [-1, imag, 0],
                                [1, 0, -imag], [1, 0, imag]])/2
    restricted = sp.simplify(sp.diag(D, G, 0) - gradient_basis.H*translation*gradient_basis)
    assert restricted == sp.Matrix([[D, -imag*v, -imag*v], [imag*v, G-u, 0], [imag*v, 0, u]])
    assert sp.expand(restricted.det() - (D*u*(G-u) - G*v**2)) == 0
    sigma_x = sp.ones(4, 1)/2
    sigma_y = sp.Matrix([-1, -1, 1, 1])/2
    sigma_xy = sp.Matrix([-imag, imag, 0, 0])
    assert (sigma_x.H*translation*sigma_x).expand() == sp.zeros(1)
    assert (sigma_x.H*translation*sigma_y).expand() == sp.Matrix([-2*u])
    assert (sigma_x.H*translation*sigma_xy).expand() == sp.Matrix([-2*imag*v])

    shear_floor = (m + sp.sqrt(m*(k+2*m)))/(2*f)
    assert sp.simplify(((G+sp.sqrt(G*(G+D)))/2).subs({G: m/f, D: (k+m)/f}) - shear_floor) == 0
    assert shear_floor.subs({f: sp.Rational(1, 2), k: 1, m: 1}) == 1 + sp.sqrt(3)
    z = sp.symbols("z", positive=True)
    b = (m + (1-f)*k*m/(k+2*m))/f
    gap = (z-2)**2*(z+1)/(2*z**2) + f*(z**2-2)/z**2
    assert sp.simplify((f*(shear_floor-b)/m).subs(k, m*(z**2-2)) - gap) == 0
    a0, b0, d0, q0 = 3, sp.Rational(7, 3), 4, 1+sp.sqrt(3)
    s0 = a0*b0/(a0+2*b0)
    p = (a0+b0)/(4+b0)
    lower = 1/(p/(b0+s0) + (1-p)/(q0+s0)) - s0
    assert sp.simplify(lower - (6293+3724*sp.sqrt(3))/5331) == 0
    half_d = sp.Rational(d0, 2)
    assert d0 - (d0-a0)*(b0+half_d)/(3+half_d) == sp.Rational(47, 15)
    print("The planar rigid laminate polycrystal has limiting shear floor (m + sqrt(m(k+2m)))/(2f).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_planar_rigid()
