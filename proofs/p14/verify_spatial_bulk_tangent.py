"""Certificates for the sharp supporting line at the maximum spatial bulk."""

import sympy as sp

from verify_bounds import Q, shifted_mean
from verify_near_shear import shear_shift


def equal(left, right):
    assert sp.cancel(left-right) == 0


def positive_on_modes(expr, b, r, j):
    """Positive on 0<b<(4+7r)/(6+7r), j0<=j<C, including r=0."""
    B, D = 4+7*r, 6+7*r
    j0 = 2*b/(3*(1-b))
    C = b*(7*b*r+4*b+8)/(3*(2-b)**2)
    s = sp.Symbol("s", nonnegative=True)
    coeff_counts = []
    for side in sp.factor(expr).as_numer_denom():
        # Coefficients of (1+q)^degree P((j0+q*C)/(1+q)).
        poly = sp.Poly(side, j)
        degree = poly.degree()
        values = [0]*(degree+1)
        for (power,), term in poly.terms():
            for i in range(power+1):
                for h in range(degree-power+1):
                    values[i+h] += (term*sp.binomial(power, i)*sp.binomial(degree-power, h)
                                    * j0**(power-i)*C**i)
        signs = []
        count = 0
        for coefficient in values:
            if coefficient == 0:
                continue
            # The other substitution is b=B/(D+s). Clear positive powers
            # of D+s before asking for the signs of polynomial coefficients.
            sides = []
            for part in sp.factor(coefficient).as_numer_denom():
                poly_b = sp.Poly(part, b)
                after = sum(term*B**power*(D+s)**(poly_b.degree()-power)
                            for (power,), term in poly_b.terms())
                poly_rs = sp.Poly(after, r, s)
                coeffs = poly_rs.coeffs()
                assert all(v > 0 for v in coeffs) or all(v < 0 for v in coeffs)
                assert any(degrees[0] == 0 for degrees, _ in poly_rs.terms())
                sides.append(sp.sign(coeffs[0]))
                count += len(coeffs)
            signs.append(sides[0]*sides[1])
        assert len(signs) == len(values) and len(set(signs)) == 1
        coeff_counts.append((signs[0], count))
    assert coeff_counts[0][0] == coeff_counts[1][0]
    return sum(count for _, count in coeff_counts)


def check_mode_gaps():
    b, r, j = sp.symbols("b r j", positive=True)
    a = 2*b/(2-b)
    N = b+2+5*r
    C = sp.factor(b*(2+a)**2/6+a**2/3+7*r*a**2/12)
    B = sp.factor(a*(b*(2+a)/3+2*a/3+7*r*a/6))
    T = a*(2-b)/sp.sqrt(6)
    R = sp.factor(a**2*(b/6+Q(1, 3)+7*r/12)-T**2/N)
    gap = C-j
    theta = 2*gap/B
    alpha = sp.factor(a*(1-theta))
    b_l = b*j/(j-2*b/3)
    beta2 = sp.factor(gap*(1-4*R*gap/B**2)/(b_l+r))
    common = 7*r*alpha**2/12
    z = j-2*b/3
    scalar_gap = sp.factor(beta2*(2*b**2/3)/z-T**2*theta**2/N)
    transverse = sp.factor(j-b*(4+alpha)**2/24-alpha**2/4-common-r*beta2)
    tangential = sp.factor(j-b*(2-alpha)**2/6-alpha**2/6-common-(1+r)*beta2)
    axial = b*(2+alpha)**2/6+alpha**2/3+common+(b+r)*beta2
    equal(axial+scalar_gap, j)
    # The scalar Schur complement saturates; the other three gaps are strict.
    count = sum(positive_on_modes(expr, b, r, j)
                for expr in [sp.factor(scalar_gap/gap), transverse, tangential])
    print(f"The scalar, transverse and tangential mode gaps pass {count} positive-coefficient checks.")
    return b, r, C, B, R


def check_six_load_operator():
    b, r, alpha, v, gamma = sp.symbols("b r alpha v gamma", real=True)
    d = -sp.sqrt(Q(2, 3))
    basis = [sp.diag(-1, -1, 2)/sp.sqrt(6)]
    for i, j in [(0, 2), (1, 2), (0, 1)]:
        F = sp.zeros(3)
        F[i, j] = F[j, i] = 1/sp.sqrt(2)
        basis.append(F)
    basis.insert(3, sp.diag(1, -1, 0)/sp.sqrt(2))
    I = sp.eye(5)
    axial = I[:, 0]
    weight = sp.diag(b, 0, 0, 1, 1)
    columns = []
    for i, Z in enumerate(basis):
        H = sp.Matrix(5, 5, lambda h, j: (basis[h]*(Z*basis[j]+basis[j]*Z)).trace()/2)
        columns.append((d*axial*I[i, :]-alpha*H, alpha*H, v*I[:, i], -v*I[:, i]))
    columns.append((gamma*I, -gamma*I, d*axial, sp.zeros(5, 1)))

    def gram(i, j):
        lhs, rhs = columns[i], columns[j]
        return sum((left.T*w*right).trace()
                   for left, w, right in zip(lhs, [weight, r*I, weight, r*I], rhs))

    actual = sp.Matrix(6, 6, gram)
    common = 7*r*alpha**2/12
    axial_value = b*(2+alpha)**2/6+alpha**2/3+common+(b+r)*v**2
    transverse = b*(4+alpha)**2/24+alpha**2/4+common+r*v**2
    tangential = b*(2-alpha)**2/6+alpha**2/6+common+(1+r)*v**2
    expected = sp.diag(axial_value, transverse, transverse, tangential, tangential,
                       2*b/3+(b+2+5*r)*gamma**2)
    expected[0, 5] = expected[5, 0] = gamma*(-(2+alpha)*b+2*alpha)/sp.sqrt(6)+v*d*b
    assert (actual-expected).applyfunc(sp.cancel).is_zero_matrix


def tangent_slope(k, m, l, n, f):
    s, B = shear_shift(3, k, m), 4*m/3
    K, M = shifted_mean(k, l, f, B), shifted_mean(m, n, f, s)
    excess = (l-k)*(42*m**2-9*(k+2*m)*(m-n))-(m-n)*(3*k+8*m)**2
    angular = ((3*l+4*n)*(m-n)*(9*k*m+6*k*n+8*m**2+12*m*n)*excess
               /(30*m**2*(l-k)**2*(3*l+4*m)*(48*l*m+57*l*n+136*m*n+4*n**2)))
    return sp.factor(((M+s)*(l+B)/((n+s)*(K+B)))**2*angular)


def check_comparison_slope():
    k, l, m, n, x = sp.symbols("k l m n x", positive=True)
    P, T = k+x*(l-k), m+x*(n-m)
    U = (8*m*(6*P+7*T)+15*P*T)/(2*(21*P+2*T+40*m))
    s = shear_shift(3, k, m)
    equal(U.subs(x, 0), s)
    raw = 3*(m-n)*(k+4*m/3)**2*sp.diff(U, x).subs(x, 0)/(4*(l-k)**2*(m+s)**2)
    excess = (l-k)*(42*m**2-9*(k+2*m)*(m-n))-(m-n)*(3*k+8*m)**2
    equal(raw, (m-n)*(excess+9*(k+2*m)*(l-k)*(m-n))/(210*m**2*(l-k)**2))
    r, z = sp.symbols("r z", nonnegative=True)
    denominator = (3*l+4*m)*(48*l*m+57*l*n+136*m*n+4*n**2)
    numerator = 7*(3*l+4*n)*(9*k*m+6*k*n+8*m**2+12*m*n)
    simplified = sp.factor((denominator-numerator).subs(
        {m: 1, n: r/(1+r), l: k+(3*k+8)**2/(42*(1+r))+z}))
    parts = [sp.Poly(side, k, r, z) for side in simplified.as_numer_denom()]
    assert len(parts[0].coeffs()) == 29
    for poly in parts:
        assert min(poly.coeffs()) > 0 and poly.coeff_monomial(1) > 0


def check_attaining_slope(b, r, C, B1, B2):
    f, j = sp.symbols("f j", positive=True)
    phi = 1-f
    k, m = 2*b/(3*(1-b)), Q(1, 2)
    n, l = m*r/(1+r), k*j/(j-k)
    K = sp.factor(shifted_mean(k, l, f, 4*m/3))
    M = sp.factor(shifted_mean(m, n, f, shear_shift(3, k, m)))
    c = 1/(f*(2+b)/5+r)
    pressure_jump = (1/j)/(f/l+phi/k+3/(4*m))
    equal(f*(1-phi*pressure_jump)/k+phi*(1+f*pressure_jump)/l, 1/K)
    equal((1+f*pressure_jump)/l-(1-phi*pressure_jump)/k, -3*pressure_jump/(4*m))
    b0 = 2*c*b/(3*pressure_jump)
    normalized_tau = sp.factor(4*(b*j/(j-2*b/3)+r)*(C-j)/(B1**2-4*B2*(C-j)))
    D = tangent_slope(k, m, l, n, f)
    equal(normalized_tau, sp.factor(Q(5, 2)*(K/(M*b0))**2*D))

    k, m, l, n = sp.symbols("k m l n", positive=True)
    K = shifted_mean(k, l, f, 4*m/3)
    s = shear_shift(3, k, m)
    M = shifted_mean(m, n, f, s)
    equal((K-k)/(l-k), phi*(K+4*m/3)/(l+4*m/3))
    equal((M-m)/(n-m), phi*(M+s)/(n+s))
    deficit = (l-k)*(42*m**2-9*(k+2*m)*(m-n))-(m-n)*(3*k+8*m)**2
    S = 9*(9*k*m+6*k*n+8*m**2+12*m*n)*deficit/(
        4*m**2*(3*k+4*m)**2*(48*l*m+57*l*n+136*m*n+4*n**2))
    axial_inverse = 2*(n-m)*(3*l+4*m)/(3*l+4*n)
    v0_squared = 1/(2*(k+4*m/3)**2)
    grain_slope = sp.factor(((2*(M-m))**2*S/10)/
                            (-3*(K-k)**2*v0_squared*axial_inverse))
    equal(grain_slope, tangent_slope(k, m, l, n, f))

    half = Q(1, 2)
    D = tangent_slope(Q(1), Q(1), Q(100), Q(0), half)
    assert D == Q(254859835, 17577990144)
    K, M = Q(1004, 311), Q(17, 52)
    cap = 1/(1/M-D*(K/M)**2*(Q(5, 16)-1/K))
    assert cap == Q(10046592, 30691847) > M+Q(1, 18000)
    B, s = Q(4, 3), Q(17, 18)
    shifted_slope = D*((K+B)/(M+s))**2
    assert shifted_slope == Q(4712, 25245)
    shifted_cap = 1/(1/(M+s)-shifted_slope*(1/(Q(16, 5)+B)-1/(K+B)))-s
    assert shifted_cap == Q(562343, 1717938) < cap
    for bulk, expected in [(Q(16, 5), Q(180838656, 552457121)), (Q(200, 101), Q(120, 347))]:
        compliance_gap = 1/bulk-1/K
        delta = Q(99, 100)
        bound = 1/(1/M-D*(K/M)**2*compliance_gap*(1-compliance_gap/(half*delta)))
        assert bound == expected
    assert tangent_slope(Q(1), Q(1), Q(100), Q(1, 100), half) == Q(115293503280215, 7936867463498976)
    infinite_slope = sp.limit(tangent_slope(Q(1), Q(1), l, Q(0), half), l, sp.oo)
    assert infinite_slope > 0
    assert tangent_slope(Q(0), Q(1), Q(4), Q(0), half) > 0
    print("The six-load supporting coefficient equals the attaining laminate slope identically.")
    print(f"Half solid (1,1) has slope {D} with fluid bulk 100 and {infinite_slope} at infinite fluid bulk.")


def verify_spatial_bulk_tangent():
    check_six_load_operator()
    check_comparison_slope()
    check_attaining_slope(*check_mode_gaps())


if __name__ == "__main__":
    verify_spatial_bulk_tangent()
