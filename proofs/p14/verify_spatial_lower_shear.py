"""A spatial laminate with shear below the low-shear matrix value."""

import sympy as sp

from verify_bounds import Q


def equal(left, right):
    assert sp.factor(left-right) == 0


def verify_angular_blocks():
    axes = [sp.eye(3)[:, i] for i in range(3)]
    pairs = [(0, 1), (0, 2), (1, 2)]
    normals = axes + [(axes[i]+sign*axes[j])/sp.sqrt(2)
                      for i, j in pairs for sign in (-1, 1)]
    root = [Q(1, 15)]*3 + [Q(2, 15)]*6
    pole_pair = [0, 0, Q(2, 3), Q(1, 6), Q(1, 6), 0, 0, 0, 0]
    signed_axis = [1/sp.sqrt(2), -1/sp.sqrt(2)] + [0]*7
    signed_face = [0]*5 + [1/sp.sqrt(2)]*2 + [-1/sp.sqrt(2)]*2
    hydro = sp.eye(3)/sp.sqrt(3)
    axial = sp.diag(-1, -1, 2)/sp.sqrt(6)
    tangent = sp.diag(1, -1, 0)/sp.sqrt(2)
    basis = [hydro, axial, tangent] + [
        (axes[i]*axes[j].T+axes[j]*axes[i].T)/sp.sqrt(2) for i, j in pairs
    ]
    m, L = sp.symbols("m L", positive=True)
    beta = 1/(4*m) + 1/(3*L)

    def green(normal):
        tractions = sp.Matrix.hstack(*(F*normal for F in basis))
        rayleigh = tractions.T*normal
        return tractions.T*tractions/m-(1/m-1/L)*rayleigh*rayleigh.T

    greens = [green(normal) for normal in normals]

    def average(weights):
        return sum((w*G for w, G in zip(weights, greens)), sp.zeros(6)).applyfunc(sp.factor)

    assert sum(root) == 1 and sum(pole_pair) == 1
    iso = average(root)
    assert iso == sp.diag(1/(3*L), *[iso[1, 1]]*5)
    bulk_mix = 1/(sp.sqrt(18)*L)
    target = sp.diag(1/(3*L), 1/(2*L), 1/(6*m), 1/(6*L), 5/(12*m), 5/(12*m))
    target[0, 1] = target[1, 0] = bulk_mix
    assert (average(pole_pair)-target).applyfunc(sp.simplify) == sp.zeros(6)
    for signed, fraction in [(signed_axis, 0), (signed_face, Q(1, 2))]:
        G = average(signed)
        x = -(1/L+3*(1/m-1/L)*fraction)/sp.sqrt(6)
        y = sp.sqrt(2)*(beta+2*x/sp.sqrt(6))
        expected = sp.zeros(6)
        expected[0, 2] = expected[2, 0] = 1/(sp.sqrt(3)*L)
        expected[1, 2] = expected[2, 1] = x
        expected[4, 4], expected[5, 5] = y, -y
        assert (G-expected).applyfunc(sp.simplify) == sp.zeros(6)

    # Verify the full inverse product on all five shear loads.
    rho, delta, r = sp.symbols("rho delta r", positive=True)
    before_inverse = target + sp.diag(-1/(3*L)-1/(3*L**2*rho), *[delta]*5)
    G = sp.zeros(6)
    G[0, 2] = G[2, 0] = 1/(sp.sqrt(3)*L)
    G[1, 2] = G[2, 1] = r/sp.sqrt(6)
    G[4, 4] = sp.sqrt(2)*(beta+r/3)
    G[5, 5] = -G[4, 4]
    J = G*before_inverse.inv()*G
    da, dz, dx = delta+1/(2*L), delta+1/(6*m), delta+5/(12*m)
    equal(J[0, 0], 1/(3*L**2*dz))
    equal(J.trace()-J[0, 0], shear_trace(r, rho, beta, da, dz, dx))


def shear_trace(r, rho, beta, da, dz, dx):
    return -rho + (r+rho)**2/(6*da+rho) + r**2/(6*dz) + 4*(beta+r/3)**2/dx


def verify_thresholds():
    da, dz, dx, rho, beta = sp.symbols("da dz dx rho beta", positive=True)
    r = sp.symbols("r", real=True)
    trace = sp.Poly(shear_trace(r, rho, beta, da, dz, dx), r)
    a, b, c = trace.all_coeffs()
    D = dx/4+(4*dz*(da+beta)-beta**2)/(6*(da+dz))
    equal((a*c-b**2/4)*(6*da+rho)*dx*dz/(4*(da+dz)), beta**2-rho*D)

    k, m, l, t = sp.symbols("k m l t", positive=True)
    L = k+4*m/3
    substitutions = {
        beta: (2-k/L)/(4*m), rho: 1/(l+4*m/3)-1/L,
        da: 1/(2*t)+1/(2*L), dz: 1/(2*t)+1/(6*m), dx: 1/(2*t)+5/(12*m),
    }
    D_inf = D.subs(substitutions).subs(t, sp.oo)
    threshold = 1/(1/L+substitutions[beta]**2/D_inf)-4*m/3
    equal(threshold, m*(162*k**3+585*k**2*m-1716*k*m**2-3328*m**3)
          /(3*(27*k**3+351*k**2*m+1359*k*m**2+1348*m**3)))
    equal(threshold.subs({k: 20, m: 1}), Q(46636, 36087))

    S = trace.as_expr().subs(substitutions)
    equal(S.subs({k: 10, m: 1, l: 1, t: 9, r: -Q(2, 5)}),
          -Q(5890429, 164585500))
    equal(S.subs({k: 20, m: 1, l: 1, t: sp.oo, r: -Q(2, 5)}),
          -Q(198599, 3744000))
    limiting = S.subs(t, sp.oo).limit(k, sp.oo)
    equal(limiting, ((5*l+17*m)*m*r**2+18*m*r+3)/(5*m))
    optimizer = -9/(5*l+17*m)
    equal(limiting.diff(r).subs(r, optimizer), 0)
    minimum = limiting.subs(r, optimizer)
    equal(minimum, 3*(l-2*m)/(m*(5*l+17*m)))
    f = sp.symbols("f", positive=True)
    slope = 2*(5*(1-f)*m/(2*f))**2*minimum/(30*m)
    equal(slope, 5*(1-f)**2*(l-2*m)/(4*f**2*(5*l+17*m)))
    equal(slope.subs({l: 1, m: 1, f: Q(1, 2)}), -Q(5, 88))


def verify_half_fraction_material():
    # Coordinates are coefficients of the six unnormalized tensors. Polarization
    # uses the dual basis, so a strain Green form has two inverse Gram factors.
    axes = [sp.eye(3)[:, i] for i in range(3)]
    pairs = [(0, 1), (0, 2), (1, 2)]
    directions = axes + [axes[i]+sign*axes[j] for i, j in pairs for sign in (-1, 1)]
    basis = [sp.eye(3), sp.diag(-1, -1, 2), sp.diag(1, -1, 0)]
    basis.extend(axes[i]*axes[j].T+axes[j]*axes[i].T for i, j in pairs)
    norms = [(F*F).trace() for F in basis]
    inverse_gram = sp.diag(*(1/n for n in norms))
    jumps, cross_blocks, shear_blocks = [], [], []
    for raw in directions:
        traction = sp.Matrix.hstack(*(F*raw for F in basis))*inverse_gram
        jumps.append(traction.T)
        length2 = raw.dot(raw)
        normal = traction.T*raw/length2
        cross_blocks.append(normal[1:, :]/3)
        shear_blocks.append((traction.T*traction/length2-normal*normal.T)[1:, 1:])

    def material(masses):
        p = 1-sum(masses)
        mixed = sum((w*b for w, b in zip(masses, cross_blocks)), sp.zeros(5, 1))
        shear = sum((w*C for w, C in zip(masses, shear_blocks)), sp.zeros(5))
        inverse = shear.inv()
        # Schur inversion after canceling matrix hydrostatic stiffness, k,n -> infinity.
        r = -Q(7, 27) - (mixed.T*inverse*mixed)[0]
        C = sp.diag(0, *(2*n for n in norms[1:]))
        C[0, 0] = -12-81*r/p
        C[1:, 0] = 9*inverse*mixed
        C[0, 1:] = C[1:, 0].T
        C[1:, 1:] += p*inverse
        return C

    def laminate(first, second, weight, normal):
        W = jumps[normal]
        completion = (first-second)*W
        inverse = (W.T*((1-weight)*first+weight*second)*W).inv()
        return (weight*first+(1-weight)*second
                -weight*(1-weight)*completion*inverse*completion.T)

    root = [Q(1, 30)]*3+[Q(1, 15)]*6
    expected = sp.diag(30, *(7*n for n in norms[1:]))
    assert material(root) == expected
    path = root[:]
    steps = []
    for index in (3, 4):
        other = path[:]
        other[index] = 0
        path[index] += Q(1, 12)
        weight = Q(4, 9)
        steps.append((material(other), weight, index))
    assert sum(path) == Q(2, 3)
    perturbation = [Q(8, 11), -Q(8, 11), 0, 0, 0,
                    Q(3, 11), Q(3, 11), -Q(3, 11), -Q(3, 11)]
    step = Q(1, 24)
    plus = [a+step*d for a, d in zip(path, perturbation)]
    minus = [a-step*d for a, d in zip(path, perturbation)]
    assert min(plus+minus) > 0 and sum(plus) == sum(minus) == sum(path)
    base = material(path)
    improved = laminate(material(plus), material(minus), Q(1, 2), 2)
    for other, w, index in reversed(steps):
        base = laminate(base, other, w, index)
        improved = laminate(improved, other, w, index)
    assert base == expected
    bulk = improved[0, 0]/9
    shear = sum(improved[i, i]/norms[i] for i in range(1, 6))/10
    assert Q(10, 3) < bulk == Q(36885367030, 11049022461) < Q(167, 50)
    assert shear < Q(7, 2)-Q(3, 25000)
    return bulk, shear


def verify_critical_contrast():
    k, m, t = sp.symbols("k m t", positive=True)
    L = k+4*m/3
    beta = (2-k/L)/(4*m)
    d = 1/(2*t)
    da, dx = d+2/(3*L), d+1/(2*m)
    Dp = dx/4+(4*d*da+8*beta*d-4*beta**2)/(6*(da+d))
    C = (9*(3*k**2+30*k*m+56*m**2)/((3*k+4*m)*(3*k+8*m)**2)
         +42*m**2/((3*k+8*m)**2*t))
    gap = 3*t*(k+4*m)**2/(8*m**2*(3*k+4*m)*(3*k+4*m+2*t))
    equal(beta**2*(L**2*C-L)-Dp, gap)
    h0, h1 = 1/C, L**2*beta**2/(Dp+L*beta**2)
    linear = (3*k+8*m)**2/(42*m**2)
    quadratic = -(3*k+8*m)**2*(3*k**2+30*k*m+56*m**2)/(196*m**4*(3*k+4*m))
    equal(sp.cancel((h0-linear*t)/t**2).subs(t, 0), quadratic)
    width = 3*(k+4*m)**2*(3*k+8*m)**2/(98*m**4*(3*k+4*m)**2)
    equal(linear**2*sp.cancel(gap/t).subs(t, 0)/(L**2*beta**2), width)
    example = {k: 1, m: 1, t: Q(1, 100)}
    assert (h0.subs(example), h1.subs(example)) == (Q(847, 30201), Q(1573, 56084))
    assert (h1-h0).subs(example) == Q(3025, 1693792884) < Q(18, 10**7)


def verify_spatial_lower_shear():
    verify_angular_blocks()
    verify_thresholds()
    verify_critical_contrast()
    bulk, shear = verify_half_fraction_material()
    print("Spatial normal moments, five-load shear decrease and both stiff-limit criteria pass.")
    print(f"Half complementary stiff phases have a grain with Voigt bulk {bulk} and shear {shear}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    verify_spatial_lower_shear()
