"""Sharp 3D hydrostatic endpoints for rotations of one sequential two-phase grain."""

from fractions import Fraction


def grain_bulk_endpoints(matrix, core, matrix_fraction, amplitude):
    """Attained exact bulk endpoints for rational r=|E T(N)|, with 0 <= r <= 1.

    The second statistic in the core is matrix_fraction * r**2. Inputs may be
    rational strings. In the high-contrast soft-core regime the lower endpoint
    switches from a cone of normals to a reflected pair.
    """
    k, m = map(Fraction, matrix)
    l, n = map(Fraction, core)
    q, r = map(Fraction, (matrix_fraction, amplitude))
    if min(k, m, l, n) <= 0 or not (0 <= q <= 1 and 0 <= r <= 1):
        raise ValueError("Need positive phase moduli and a fraction and amplitude in [0,1]")
    beta = Fraction(4, 3)
    a = 1 / (k + beta*m)
    eta = k*a
    gamma = (1 + 3*eta)/2
    d = q*(n-m)
    vmin = -1 if 2*r <= 1 else (3*r*r-1)/(2*r**3)

    def bulk(resolvent):
        c = a - beta*m*a*a*d*r*r*resolvent
        return k + (1-q)*(l-k)/(1 + q*(l-k)*c)

    D, U = n-d/3, 2*d*r/3
    if D >= abs(U):
        reuss_denominator = n - d*(eta*r*r + (1-r)**2/3)
    else:
        reuss_denominator = (D**2-U**2)/(D-U*vmin) - 2*d*gamma*r*r/3
    alpha = 2-gamma
    D, U = m+d*alpha/3, d*alpha*r/3
    return bulk(1/reuss_denominator), bulk((D-U*vmin)/(D**2-U**2))


def twofold_assembly_bulk_interval(second_statistic):
    """Exact isotropic bulk range for assemblies of half (1,1), half (2,2) sequential grains."""
    import sympy as sp
    x = second_statistic if isinstance(second_statistic,sp.Expr) else sp.Rational(second_statistic)
    if x.is_number is not True or x.is_real is not True or not 0<=x<=1:
        raise ValueError("The second statistic must be in [0,1]")
    if x<=sp.Rational(2,25):
        compliance = sp.Rational(17,24)-5*x/456
    elif x<=sp.S.Half:
        r = sp.sqrt(2*x)
        compliance = (44*r**2-34*r-187)/(12*(5*r**2-4*r-22))
    elif x<=sp.Rational(7,8):
        r = sp.sqrt(2*(1-x))
        compliance = (52*r**2-50*r+175)/(36*(2*r**2-2*r+7))
    else:
        compliance = sp.Rational(25,36)-2*(x-1)/117
    if x<=sp.Rational(1,8):
        high = sp.Rational(24,17)+2*x/51
    elif x<=sp.S.Half:
        high = sp.Rational(17,12)+2*(x-sp.Rational(1,8))/63
    elif x<=sp.Rational(7,8):
        high = 15*(27+2*x)/(2*(143+8*x))
    else:
        high = sp.Rational(36,25)+(x-1)/50
    return 1/compliance,high
