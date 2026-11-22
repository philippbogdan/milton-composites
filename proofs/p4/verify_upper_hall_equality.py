"""Exact identities, leaf fields and numerical intervals for the two Hall edges."""

import sympy as sp


Q = sp.Rational
I = sp.eye(3)


def coat(host, core, share):
    return host + 3*share*host*(core-host)/(3*host+(1-share)*(core-host))


def symbolic_checks():
    k, g, w, h, c = sp.symbols("k g w h c", positive=True)
    d = 1-1/k
    f = 1-g
    y = w/g
    b0 = 1-d*f/3
    cd = 1-2*d/3
    upper = 1-g*y**2+g*y*(b0*y-1)/(2*cd)
    s = k-(k-1)*w
    # Equation (49) in Kern and Milton with k2=1 and S1=1.
    published = (2*g*(k-1)*(k-2)-3*k**2
                 + k*(g*(k-1)+6)*s+(g*(k-1)-3)*s**2)/(2*g*(k-1)**2*(k+2))
    assert sp.factor(upper-published) == 0
    gmax = w*(2*k+1)/(3*k-(k-1)*w)
    assert sp.factor(upper.subs(g, gmax)-(1-w)*(k+1+s)/(2*k+1)) == 0
    t, d0 = sp.symbols("t d0", positive=True)
    skew_difference = (1-d0*t)**2-d0**2*t*(2-3*t)
    assert sp.expand(skew_difference-(1-2*d0*t)**2-2*d0*(1-d0)*t) == 0
    coated = coat(1, coat(1+h, 1, c), g/(1-c))
    omega = 2*c/9
    transform = (1+2*h/3)/((1+f*h/3)*(1+2*h/3)-omega*h**2)
    assert sp.factor(coated-1-g*h*transform) == 0
    assert sp.factor(cd*(b0-1/transform.subs(h, -d))/d**2-omega) == 0


def layer(left, right, retained, normal):
    return left, right, retained, sp.Matrix(normal)


def coating_tree(core, host, retained):
    material = core
    remaining = Q(1)
    increment = (1-retained)/3
    for normal in I.columnspace():
        material = layer(material, host, (remaining-increment)/remaining, normal)
        remaining -= increment
    return material


def fields(tree, high):
    if isinstance(tree, str):
        value = high if tree == "high" else Q(1)
        return value*I, [(Q(1), tree, I)]
    left, right, p, n = tree
    a, leaf_a = fields(left, high)
    b, leaf_b = fields(right, high)
    row = ((a-b)*n).T / (n.T*((1-p)*a+p*b)*n)[0]
    entry_a, entry_b = I-(1-p)*n*row, I+p*n*row
    leaves = [(p*w, label, e*entry_a) for w, label, e in leaf_a]
    leaves.extend(((1-p)*w, label, e*entry_b) for w, label, e in leaf_b)
    return p*a*entry_a+(1-p)*b*entry_b, leaves


def gradient_projection(tree, values):
    iterator = iter(values)

    def descend(node):
        if isinstance(node, str):
            return next(iterator), [sp.zeros(3)]
        left, right, share, normal = node
        a, proj_a = descend(left)
        b, proj_b = descend(right)
        mean = share*a+(1-share)*b
        longitudinal = normal*normal.T/(normal.T*normal)[0]
        return mean, ([v+longitudinal*(a-mean) for v in proj_a]
                      + [v+longitudinal*(b-mean) for v in proj_b])

    return descend(tree)[1]


def moment_checks(tree, leaves, g, d, y, gap):
    phase = [I if label == "low" else sp.zeros(3) for _, label, _ in leaves]

    def low_projection(values):
        return [mask*projected for mask, projected in zip(phase, gradient_projection(tree, values))]

    def inner(left, right):
        return sum(w*(a.T*b).trace() for (w, _, _), a, b in zip(leaves, left, right))

    u = (1-g)/3
    X = [v-u*mask for v, mask in zip(low_projection(phase), phase)]
    LX = low_projection(X)
    omega = inner(X, X)/(3*g)
    residual = [v-Q(2, 3)*x-omega*mask for v, x, mask in zip(LX, X, phase)]
    ordinary_gap = Q(2, 3)*inner(X, X) - inner(X, LX)
    assert inner(residual, phase) == 0 and ordinary_gap >= 0
    beta = d*y/(1-2*d/3)
    centered = [mask*(e-y*I)-beta*x for mask, (_, _, e), x in zip(phase, leaves, X)]
    A_centered = [v-d*lv for v, lv in zip(centered, low_projection(centered))]
    mean = inner(A_centered, phase)/(3*g)
    assert all(v-mean*mask == d*beta*r for v, mask, r in zip(A_centered, phase, residual))
    assert (gap == 0) == (ordinary_gap + inner(residual, residual) == 0)


def leaf_checks(tree, k, equality):
    tensor, leaves = fields(tree, k)
    assert sum((w*e for w, _, e in leaves), sp.zeros(3)) == I
    cofs = [e.cofactor_matrix() for _, _, e in leaves]
    assert sum((leaf[0]*cof for leaf, cof in zip(leaves, cofs)), sp.zeros(3)) == I
    hall = sum(w*cof.trace() for (w, label, _), cof in zip(leaves, cofs)
               if label == "high")/3
    low = [(w, e) for w, label, e in leaves if label == "low"]
    g = sum(w for w, _ in low)
    f = 1-g
    s = tensor.trace()/3
    y = (k-s)/((k-1)*g)
    assert 3*g*y == sum(w*e.trace() for w, e in low)
    d = 1-1/k
    cd = 1-2*d/3
    upper = 1-g*y**2+g*y*((1-d*f/3)*y-1)/(2*cd)
    scalar_sq = sum(w*(e.trace()-3*y)**2/3 for w, e in low)
    skew_sq = sum(w*((e-e.T)/2).norm()**2 for w, e in low)
    gap = 6*cd*(upper-hall)
    assert gap >= (1-d)*(scalar_sq+2*skew_sq/3)
    moment_checks(tree, leaves, g, d, y, gap)
    if equality:
        assert gap == 0 and tensor == s*I
        omega = cd*((1-d*f/3)-1/y)/d**2
        assert 0 <= omega <= 2*f/9
        return s, omega
    assert gap > 0 and skew_sq > 0
    return s, None


def interval_checks():
    r, f = sp.symbols("r f", positive=True)
    rhs = 3*r**2/f-r+(f-r)**2/(21*f*(1-f))
    envelope = (7*r**2-r)/3
    square = (1+7*r)**2*(f-8*r/(1+7*r))**2/(21*f*(1-f))
    assert sp.factor(rhs-envelope-square) == 0
    assert envelope.subs(r, Q(1, 9)) == -Q(2, 243)
    q = f*(1-f)/(3*(f-r))-Q(1, 63)
    assert q.subs({f: Q(1, 2), r: Q(1, 9)}) == Q(25, 126)
    eps = Q(1, 10**11)
    flo, fhi = Q(49998, 100000), Q(50002, 100000)
    assert 4*sp.sqrt(eps)+8*eps/63 < fhi-Q(1, 2)
    rlo, rhi = Q(1, 9)-eps/63, Q(1, 9)+eps/63
    lower = flo*(1-fhi)/(3*(fhi-rlo))-Q(1, 63)
    higher = fhi*(1-flo)/(3*(flo-rhi))-Q(1, 63)
    assert Q(1983, 10000) < lower <= higher < Q(1985, 10000)
    assert 63*flo*(1-fhi)/3 > 3
    assert lower-66*sp.sqrt(eps) > Q(198, 1000)
    assert higher+66*sp.sqrt(eps) < Q(199, 1000)
    Dmax = Q(23, 10000)
    assert (1-flo)*66**2*eps/2 < Dmax**3
    assert 12*Q(98, 1000)*Dmax+56*Dmax**2 < Q(31, 10000)

    Cmin, Cmax = Q(24), Q(24)+Q(1, 10000)
    xlo, xhi = Q(1995, 10000), Q(2005, 10000)
    assert max((1-5*xlo)**2, (5*xhi-1)**2) > (Cmax-Cmin)/Cmin
    tlo, thi = Q(3747, 10000), Q(3753, 10000)
    assert 1/(3*(1-xlo))-1/Cmin > tlo
    assert 1/(3*(1-xhi))-1/Cmax < thi
    amin, amax = 3*tlo-1, Q(126, 1000)
    assert 3*thi-1 < amax and 1-2*thi > Q(2493, 10000)
    Y = Q(135, 10000)
    assert 12*amax*Y+56*Y**2 < amin*Q(2493, 10000)
    assert 2*Cmin**3/(3*(1+Cmax)**2*(1+Cmax*thi)**2) > Q(146, 1000)
    assert Q(146, 1000)*Y**3 > (1-xlo)**2/(8*Cmin*10000)


if __name__ == "__main__":
    symbolic_checks()
    for f, c in ((Q(1, 2), Q(1, 6)), (Q(2, 5), Q(1, 3))):
        g = 1-f
        tree = coating_tree(coating_tree("high", "low", c), "high", g/(1-c))
        for k in (Q(2), Q(9), Q(64)):
            s, omega = leaf_checks(tree, k, equality=True)
            assert omega == 2*c/9
            assert s == coat(k, coat(1, k, c), g/(1-c))

    split_a = layer("high", "low", Q(2, 3), [1, 2, 1])
    split_b = layer("low", "high", Q(1, 4), [2, 0, -1])
    oblique = layer(split_a, split_b, Q(3, 7), [0, 1, 1])
    for k in (Q(11, 10), Q(25), Q(1000)):
        leaf_checks(oblique, k, equality=False)
    interval_checks()
    print("Verified both upper parabolas, the six-layer equality law, exact Hall leaf "
          "fields, the skew and moment identities, and the fraction-free and sign tests.")
