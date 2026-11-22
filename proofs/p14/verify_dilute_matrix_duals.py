"""Exact junction, Voronoi and elastic identities for the dilute-matrix limits."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations, product

import sympy as sp


def equal(left, right):
    assert sp.simplify(left - right) == 0, (left, right)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def sub(u, v):
    return tuple(x-y for x, y in zip(u, v))


def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])


def det(u, v, w):
    return dot(u, cross(v, w))


def squared(u):
    return dot(u, u)


def signed_permutations(v):
    return {tuple(s*t for s, t in zip(signs, perm))
            for perm in permutations(v) for signs in product((-1, 1), repeat=len(v))}


def vertices(planes):
    """The coordinates here are in quarters; plane normals are actual site vectors."""
    result = set()
    for a, b, c in combinations(planes, 3):
        determinant = det(a, b, c)
        if not determinant:
            continue
        columns = (cross(b, c), cross(c, a), cross(a, b))
        point = tuple(Fraction(sum(squared(v)*col[j] for v, col in zip((a,b,c), columns)),
                               2*determinant) for j in range(3))
        if all(2*dot(point, v) <= squared(v) for v in planes):
            result.add(point)
    return result


def check_lattice(name):
    zero = (0, 0, 0)
    if name == "FCC":
        planes = signed_permutations((4, 4, 0))
        expected_vertices = signed_permutations((4, 0, 0)) | signed_permutations((2, 2, 2))
        def on_lattice(v):
            return all(t % 4 == 0 for t in v) and sum(v) % 8 == 0
        n_edges, cell_volume, incident_sizes = 24, sp.Integer(2), [4]*8+[6]*6
    else:
        planes = signed_permutations((4, 0, 0)) | signed_permutations((2, 2, 2))
        expected_vertices = signed_permutations((2, 1, 0))
        def on_lattice(v):
            return all(t % 4 == 0 for t in v) or all(t % 4 == 2 for t in v)
        n_edges, cell_volume, incident_sizes = 36, sp.Rational(1, 2), [4]*24

    corners = vertices(sorted(planes))
    assert corners == expected_vertices
    # A more distant site's bisector cannot touch the polytope by Cauchy-Schwarz.
    radius_squared = max(squared(v) for v in corners)
    candidates = {v for v in product(range(-8, 9), repeat=3)
                  if on_lattice(v) and squared(v) <= 4*radius_squared}
    assert 4*radius_squared <= 8**2 and planes <= candidates
    nearest = {}
    for x in corners:
        assert all(2*dot(x, v) <= squared(v) for v in candidates)
        nearest[x] = {v for v in candidates if 2*dot(x, v) == squared(v)}
    assert sorted(map(len, nearest.values())) == sorted(incident_sizes)

    edges = []
    total_area_length = sp.Integer(0)
    total_energy_length = sp.Integer(0)
    for x, y in combinations(corners, 2):
        dual = nearest[x] & nearest[y]
        if len(dual) < 3:
            continue
        assert len(dual) == 3 and zero in dual
        a, b = sorted(dual - {zero})
        edges.append((x, y))
        length = sp.sqrt(squared(sub(x, y)))/4
        area = sp.sqrt(squared(cross(a, b)))/32
        sides_squared = sorted(sp.Rational(t,16) for t in (squared(a), squared(b), squared(sub(a,b))))
        expected = [sp.Integer(2)]*3 if name == "FCC" else [sp.Rational(3,4)]*2+[sp.Integer(1)]
        assert sides_squared == expected
        spin_squared = 256*area**4/sp.prod(sides_squared)
        if name == "FCC":
            equal(spin_squared, 12*sp.sqrt(3)*area)
        else:
            equal(spin_squared, sp.Rational(64,9))
        # Each edge is shared by three site cells.
        total_area_length += length*area/len(dual)
        total_energy_length += length*spin_squared/len(dual)

    assert len(edges) == n_edges
    # Independent volume, summing pyramids from the origin above face triangles.
    volume = Fraction(0)
    for s in planes:
        face = [x for x in corners if s in nearest[x]]
        centre = tuple(sum(x[j] for x in face)/len(face) for j in range(3))
        for x, y in edges:
            if x in face and y in face:
                volume += abs(det(centre,x,y))/(6*4**3)
    equal(volume, cell_volume)
    equal(total_area_length/cell_volume, 3)
    return sp.simplify(sp.Rational(35,64)*2*total_energy_length/(9*sp.pi*cell_volume))


A15_SITES = ((0,0,0),(2,2,2),(1,2,0),(3,2,0),(0,1,2),(0,3,2),(2,0,1),(2,0,3))


@lru_cache(maxsize=1)
def a15_geometry():
    """Count junctions and construct all positively oriented flag volumes in a cubic period."""
    energy, area_length = sp.Integer(0), sp.Integer(0)
    counts, all_flags = Counter(), []
    for origin in A15_SITES:
        sites = {tuple(s[j]+4*k[j]-origin[j] for j in range(3))
                 for s in A15_SITES for k in product(range(-2,3),repeat=3)}
        planes = {v for v in sites if 0 < squared(v) <= 6}
        corners = vertices(planes)
        radius_squared = max(map(squared,corners))
        assert radius_squared == Fraction(25,12)
        relevant = {v for v in sites if 0 < squared(v) <= 4*radius_squared}
        # All omitted period translates have a coordinate of magnitude at least nine.
        adjacent = {}
        for x in corners:
            assert all(2*dot(x,v) <= squared(v) for v in relevant)
            adjacent[x] = {v for v in relevant if 2*dot(x,v) == squared(v)}
            a,b,c = sorted(adjacent[x])
            bary = [Fraction(t,det(a,b,c)) for t in (det(x,b,c),det(a,x,c),det(a,b,x))]
            assert min(bary)>0 and sum(bary)<1
            for a,b in permutations(adjacent[x],2):
                aa,ab,bb = squared(a),dot(a,b),squared(b)
                denom = 2*(aa*bb-ab*ab)
                u,v = Fraction(bb*(aa-ab),denom),Fraction(aa*(bb-ab),denom)
                assert min(u,v)>0 and u+v<1
                c1 = tuple(Fraction(t,2) for t in a)
                c2 = tuple(u*t+v*w for t,w in zip(a,b))
                centres = ((0,0,0),c1,c2,x)
                axes = [sub(t,w) for t,w in zip(centres[1:],centres)]
                assert all(dot(i,j)==0 for i,j in combinations(axes,2))
                all_flags.append(tuple(tuple(Fraction(t+o,4) for t,o in zip(z,origin))
                                       for z in centres))
        for x,y in combinations(corners,2):
            dual = adjacent[x] & adjacent[y]
            if len(dual)<2:
                continue
            a,b = sorted(dual)
            sides = tuple(sorted((squared(a),squared(b),squared(sub(a,b)))))
            counts[sides] += 1
            area = sp.sqrt(squared(cross(a,b)))/32
            length = sp.sqrt(squared(sub(x,y)))/4
            spin_squared = 256*area**4*16**3/sp.prod(sides)
            energy += length*spin_squared/3
            area_length += length*area/3
    assert counts == {(5,5,6):144,(4,6,6):72,(4,5,5):36,(6,6,6):24}
    equal(area_length,3)
    assert len(all_flags)==1104
    return sp.factor(35*energy/(288*sp.pi)),all_flags


def spatial_conditional_curve(matrix, f, z, core_shear, root):
    """Exact cubic-Voigt seed, isotropic coating, and Gaussian upper shear at fixed z."""
    from finite_staircase_sections import moment_data,gaussian_sums,elastic
    k,m = matrix
    n = core_shear
    p = 1-f
    p0 = root(12*p*z/7)
    a,b = 1/(k+4*m/3),1/m
    g,delta = (4*a/3+2*b)/5,n-m
    inner = m+(1-p0)*delta*((2/(1+2*p0*a*delta/3)+3/(1+2*p0*b*delta/3))/5)
    w = f/(1-p0)
    witness = m+w*(inner-m)/(1+(1-w)*g*(inner-m))
    data = moment_data(k,m,f,z,3)
    upper = elastic(m,n,f,*data[:2],gaussian_sums(*data)[0])
    return witness,upper


def check_planar_conditional_curve():
    from verify_honeycomb_elasticity import positive_bernstein
    r=sp.symbols("r",nonnegative=True)
    f=sp.Rational(1,2)
    w=f/(1-r)
    for m,n,margin in [(sp.Integer(1),sp.Integer(2),sp.Rational('.000160')),
                       (sp.Integer(2),sp.Integer(1),sp.Rational('.000290'))]:
        k,l=m,n
        delta=n-m
        a,b=1/(k+m),1/m
        g=(a+b)/2
        base=m+f*delta/(1+f*g*delta)
        factor=(a-b)**2*(1-delta*(1/(l+n)+1/n)/2)/4
        line=base+f*f*factor*delta**3*(2*r*r)/(1+f*g*delta)**2
        target=line-sp.sign(delta)*margin
        denominator=sp.factor(w-(1-w)*g*(target-m))
        req=m+(target-m)/denominator
        bulk=1/((1-r)/(l+m)+r/(k+m))-m
        ta=m+(1-r)*delta/(1+r*a*delta)
        tb=m+(1-r)*delta/(1+r*b*delta)
        residual=sp.sign(delta)*((1/req+1/bulk)**2-(1/ta+1/bulk)*(1/tb+1/bulk))
        for expression in (denominator,req,residual):
            top,bot=sp.fraction(sp.cancel(expression))
            if bot.subs(r,0)<0:
                top,bot=-top,-bot
            assert positive_bernstein(bot,r,0,f)
            for j in range(20):
                assert positive_bernstein(top,r,sp.Rational(j,40),sp.Rational(j+1,40))


def check_spatial_conditional_curve():
    from verify_honeycomb_elasticity import positive_bernstein
    r = sp.symbols("r",nonnegative=True)
    f = sp.Rational(1,2)
    z = 7*r*r/6
    for row,margin in [((1,1,2),sp.Rational(1,20000)),((2,2,1),sp.Rational(1,50000)),
                       ((2,1,2),sp.Rational(7,100000)),((1,2,1),sp.Rational(14,1000000))]:
        k,m,n=map(sp.Integer,row)
        witness,upper=spatial_conditional_curve((k,m),f,z,n,sp.sqrt)
        gap=sp.factor(upper-witness)
        if row==(1,1,2):
            equal(gap,184*r**3*(1-2*r)/((28*r*r+33)*(1155+506*r-32*r*r)))
        equal(gap.subs(r,0),0)
        equal(gap.subs(r,f),0)
        numerator,denominator=sp.fraction(sp.cancel(margin-gap))
        if denominator.subs(r,0)<0:
            numerator,denominator=-numerator,-denominator
        assert positive_bernstein(denominator,r,0,f)
        intervals = [(sp.Rational(j,40),sp.Rational(j+1,40)) for j in range(20)]
        while intervals:
            left,right = intervals.pop()
            if not positive_bernstein(numerator,r,left,right):
                assert right-left>sp.Rational(1,10000)
                mid = (left+right)/2
                intervals.extend(((left,mid),(mid,right)))


def check_angular_identities():
    z, zbar, w = sp.symbols("z zbar w", nonzero=True)
    ray_derivative = lambda t: w*sp.diff(t,z)+sp.diff(t,zbar)/w
    equal(ray_derivative(-w*z/(2*zbar**2)-w**3/(2*zbar)), z/zbar**3)
    equal(ray_derivative(-w/zbar), 1/zbar**2)
    equal(sp.diff(z/zbar, zbar, 2), 2*z/zbar**3)
    t = sp.symbols("t", real=True)
    equal(sp.legendre(4,t), (9+20*sp.chebyshevt(2,t)+35*sp.chebyshevt(4,t))/64)

    a, b, abar, bbar = sp.symbols("a b abar bbar")
    c, cbar = -a-b, -abar-bbar
    equal(a**2*bbar*cbar+b**2*abar*cbar+c**2*abar*bbar, -(a*bbar-b*abar)**2)
    # Unit-side equilateral triangle, one up and one down per site.
    area = sp.sqrt(3)/4
    spin_squared = 256*area**4
    equal(spin_squared/area, 12*sp.sqrt(3))
    return sp.simplify(spin_squared/(2*sp.pi*area))


def check_elastic_response():
    m,n,k,l,alpha = sp.symbols("m n k l alpha", positive=True)
    delta = n-m
    h,v = sp.symbols("h v", nonnegative=True)
    equal(1/(1+delta*v), 1/(1+delta*h)-delta*(v-h)/(1+delta*h)**2
          +delta**2*(v-h)**2/((1+delta*h)**2*(1+delta*v)))

    c,s = sp.symbols("c s", real=True)
    for d in (2,3):
        u, w = sp.eye(d)[:,0], sp.eye(d)[:,1]
        basis = [(u*u.T-w*w.T)/sp.sqrt(2), (u*w.T+w*u.T)/sp.sqrt(2)]
        gamma = [2*(F*u).dot(F*u)/n-2*(1/n-1/(l+alpha*n))*u.dot(F*u)**2 for F in basis]
        equal(gamma[0], 1/(l+alpha*n))
        equal(gamma[1], 1/n)
        factor = 1-delta*sum(gamma)/2
        equal(factor, (m/n+(l+(alpha-1)*n+m)/(l+alpha*n))/2)
        # Independent spin-covariance calculation, with all actual tensor indices.
        pol = [1, sp.I]+[0]*(d-2)
        unit = sp.Matrix([sum(pol[j]*pol[i]*F[i,j] for i in range(d) for j in range(d))
                          for F in basis])
        block = ((c-sp.I*s)*unit*unit.T/2).applyfunc(sp.re)
        assert block == sp.Matrix([[c,s],[s,-c]])
        assert block*block.T == (c*c+s*s)*sp.eye(2)

    # Independent spatial stopping ODE at pure core and its transverse forcing.
    B,C = l-2*n/3,l+4*n/3
    equal((1-4*B/C-(6/n+4/C)*2*n)/5,-3)
    equal(sp.Rational(6,5)*sp.Rational(4,9)/4,sp.Rational(32,175)*sp.Rational(35,48))

    # Square-crystal relation expanded in its squared shear split.
    A,K,x,X = sp.symbols("A K x X",positive=True)
    product = ((1+A/K)**2-x/K**2)/(A**2-x)
    deriv = -A**2*product.diff(x).subs(x,0)/(2*(1/A+1/K))
    equal(deriv,-(1/A+1/(K+A))/2)
    alpha,beta = sp.symbols("alpha beta",positive=True)
    t_a = m+(1-X)*delta/(1+X*alpha*delta)
    t_b = m+(1-X)*delta/(1+X*beta*delta)
    base = m+(1-X)*delta/(1+X*(alpha+beta)*delta/2)
    equal(((t_a+t_b)/2-base).diff(X,2).subs(X,0)/2,delta**3*(alpha-beta)**2/4)
    equal(((t_a-t_b)/2).diff(X).subs(X,0)**2,delta**4*(alpha-beta)**2/4)

    f,f0,g,t = sp.symbols("f f0 g t",positive=True)
    w = f/f0
    inner = m+f0*delta/(1+(1-f0)*g*delta)
    coat = m+w*(t-m)/(1+(1-w)*g*(t-m))
    equal(coat.subs(t,inner),m+f*delta/(1+(1-f)*g*delta))
    equal(coat.diff(t).subs(t,inner),w*((1+(1-f0)*g*delta)/(1+(1-f)*g*delta))**2)
    equal(sp.Rational(1,4)*sp.Rational(1,16)*sp.Rational(5,8)/sp.Rational(11,8)**2,sp.Rational(5,968))
    equal(sp.Rational(1,4)*sp.Rational(1,64)*sp.Rational(7,4)/sp.Rational(13,16)**2,sp.Rational(7,676))

    for mm,nn,expected_base,expected_slope in [
        (sp.Integer(1),sp.Integer(2),sp.Rational(123,88),sp.Rational(8,847)),
        (sp.Integer(2),sp.Integer(1),sp.Rational(87,61),-sp.Rational(128,26047)),
    ]:
        a,b = 1/(mm+4*mm/3),1/mm
        g3,D3=(4*a/3+2*b)/5,32*(a-b)**2/175
        equal(mm+(nn-mm)/(2+g3*(nn-mm)),expected_base)
        equal(D3*(nn-mm)**3/(2+g3*(nn-mm))**2,expected_slope)
    ordered = {m:1,n:2,k:1,l:2}
    for dimension, shift, expected in [(2,1,sp.Rational(5,128)),(3,sp.Rational(4,3),sp.Rational(2304,60025))]:
        a, b = 1/(k+shift*m), 1/m
        amplitude = (a-b)**2*(sp.Rational(1,4) if dimension == 2 else sp.Rational(32,175))
        transfer = 1-delta*(1/(l+shift*n)+1/n)/2
        equal((delta**3*amplitude*transfer).subs(ordered), expected)



def check_stopping_shear():
    p,m,n,a,c = sp.symbols("p m n a c", positive=True)
    delta = n-m
    g = (a+1/m)/2

    def average(matrix_value, core_value):
        return (p*matrix_value+(2-p)*core_value)/2

    U = average(a,c)
    R = average(1-2*m*a,1-2*n*c)
    Q = average(4*m*(1-m*a),4*n*(1-n*c))
    H = average(1/m,1/n)
    V = sp.expand(U*Q+R**2)
    equal(V.subs(p,0),1)
    slope = 1-2*H*n+(-R-2*U*n)/V
    equal(slope.subs(p,0),-2)
    numerator, denominator = n+p*(m*g*delta-delta), 1+p*g*delta
    # Clear the two denominators of G(p,M_s)+p M_s' before expanding.
    residual = sp.expand((numerator*denominator-H*numerator**2)*V
                         + Q*denominator**2/4-R*numerator*denominator-U*numerator**2
                         + p*(numerator.diff(p)*denominator-numerator*denominator.diff(p))*V)
    assert residual.coeff(p,0) == residual.coeff(p,1) == 0
    material = (1/m-a)**2/4*(1-delta*(c+1/n)/2)
    equal(residual.coeff(p,2),2*delta**3*material)



def check_twofold_fraction_extension(rebuild):
    from verify_honeycomb_elasticity import fraction_polynomial,positive_bernstein
    from verify_majority_bulk_sections import TRANSPORTED
    # Rational energy f(1-f)M_trial of one transported displacement per interval.
    anchors = [
        (160, Fraction('.90'), '.3118', '.3163', TRANSPORTED[0][-1]),
        (64, Fraction('.905'), '.3065', '.3118', ('-1/4','1057001681/720000000',
            '-2839344404155241/900000000000000','77180308192073/40000000000000','1676509761833/200000000000000')),
        (96, Fraction('.9075'), '.3024', '.3065', ('-1/4','4229682503/2880000000',
            '-5682061326399277/1800000000000000','3475608200451301/1800000000000000','5145150057/625000000000')),
        (112, Fraction('.909'), '.3020', '.3024', ('-1/4','2115366941/1440000000',
            '-79578267558241813/25200000000000000','8113400407302683/4200000000000000','9759016005803/1200000000000000')),
        (128, Fraction('.91'), '.2993', '.3020', ('-1/4','5641916717/3840000000',
            '-5685567300247607/1800000000000000','579702993186323/300000000000000','4839475336721/600000000000000')),
    ]
    u,t = sp.symbols("u t")
    f = 1-u*u
    floor = 2-f/(1-3*u*u/8)-sp.Rational(7,256)*f*u*u*(2*u-u*u)/(1-3*u*u/8)**2
    numerator,denominator = sp.fraction(sp.cancel(floor-sp.Rational(1,10**8)))
    if denominator.subs(u,sp.Rational(3,10)) < 0:
        numerator,denominator = -numerator,-denominator
    end = Fraction('.3163')
    for mesh,anchor,left,right,coeff in anchors:
        a,b = Fraction(left),Fraction(right)
        assert b==end
        end=a
        energy = sp.Poly.from_list(list(map(sp.Rational,coeff)),t)
        if rebuild:
            _,calculated = fraction_polynomial(mesh,anchor)
            assert energy.all_coeffs()==calculated.all_coeffs()
        poly = sp.expand(numerator*f*(1-f)-denominator*energy.as_expr().subs(t,f))
        assert positive_bernstein(denominator,u,a,b) and positive_bernstein(poly,u,a,b)
    assert 1-Fraction('.3163')**2 < Fraction('.90') and 1-end**2 > Fraction('.9104')


def check_finite_sections(rebuild):
    from finite_staircase_sections import (PLANAR_MAJORITY_TRIALS, attainable_interval, edge,
                                          necessary_interval)
    from majority_edge_profiles import REFINED_HONEYCOMBS, majority_statistic
    from spatial_four_tests import exact_four_test_fiber
    from verify_aligned_honeycomb_edge import attained_with_tiles, plain_enclosure
    from verify_majority_bulk_sections import moment_band, planar_width_fractions

    f, p = Fraction(99,100), Fraction(1,100)
    unit = (Fraction(1),Fraction(1))
    # Positive exponential Taylor sums certify both upper bounds for logarithms.
    l100, l32 = Fraction('4.605171'), Fraction('.405466')
    for argument, log_upper in [(100,l100),(Fraction(3,2),l32)]:
        assert sum(log_upper**j/sp.factorial(j) for j in range(32)) > argument
    planar_cap = p/f*(-f+2*l100)
    spatial_cap = p*(35*l32-28)/24+7*p*(15-2*p)*l100/(72*f)
    assert planar_cap < Fraction('.083034') and spatial_cap < Fraction('.061994')
    z = Fraction('.0806468')
    assert majority_statistic(2,f) >= REFINED_HONEYCOMBS[f] == Fraction('.11584')
    assert majority_statistic(3,f) > z
    assert attained_with_tiles(3,p) > Fraction('.69454')
    for d, l, majority_z, minority_z, cap, left, right, first_k, second_k in [
        (2,'19/20','.11584',1-p*p,planar_cap,'1.164794250','1.164794296','1267/1333','24707/25994'),
        (3,'1/2',z,'.69454',spatial_cap,'1.164858862','1.1648588819','64/127','2314/4591'),
    ]:
        core = (Fraction(l),Fraction(7,6))
        a = edge(d,unit,core,f,statistic=lambda d,f:Fraction(majority_z))
        b = edge(d,core,unit,p,statistic=lambda d,f:Fraction(minority_z))
        assert (a[0],b[0]) == (Fraction(first_k),Fraction(second_k))
        assert max(a[1],b[1]) < Fraction(left) < Fraction(right) < min(a[2],b[2])
        assert moment_band(d,unit,core,f,cap)[1] < Fraction(left)
        k_mid = (a[0]+b[0])/2
        lower,upper = attainable_interval(d,core,unit,f,k_mid,certified_cells=True)
        if d == 2:
            ol,oh = necessary_interval(d,core,unit,f,k_mid)
            assert k_mid == Fraction(65868829,69300004)
            assert lower < Fraction('1.16479312831') < Fraction('1.16479552761') < upper
            assert (upper-lower)/(oh-ol) > Fraction('.957')
            if rebuild:
                ranges = [(Fraction(1,4),Fraction(3,4)),(Fraction(2,5),Fraction(3,5))]
                ratios = planar_width_fractions(core,unit,f,1000,ranges)
                assert ratios[0] > Fraction('.8649') and ratios[1] > Fraction('.9313')
        else:
            ol,oh = exact_four_test_fiber(core,unit,f,a[0])
            assert a[1] == ol and oh == Fraction(578491,496618)
            from verify_spatial_edge_identity import slice_exclusions
            slice_exclusions()
            universal = moment_band(d,unit,core,f,Fraction('.99632'))[1]
            assert Fraction('1.16485888194') < a[2] < universal < Fraction('1.16486111268') < oh
            ol,oh = exact_four_test_fiber(core,unit,f,k_mid)
            assert (upper-lower)/(oh-ol) > Fraction('.507')
        print(f"{d}D at 99% core: shear [{left}, {right}], exact bulk [{first_k}, {second_k}]")

    mid = (Fraction(43,50),Fraction(21,20))
    k0,_,actual = edge(3,unit,mid,Fraction('.9'),statistic=majority_statistic)
    assert k0==Fraction(62,71) and actual>Fraction('1.04488483664')
    assert necessary_interval(3,mid,unit,Fraction('.9'),k0)[1]<Fraction('1.04488522436')
    four_upper = exact_four_test_fiber(mid,unit,Fraction('.9'),k0)[1]
    assert Fraction('1.04488522436')<four_upper==Fraction(88763,84950)
    k0,_,actual = edge(3,unit,(Fraction(2),Fraction('1.1')),Fraction('.8'),statistic=majority_statistic)
    assert k0==Fraction(33,19) and actual>Fraction('1.07919017')

    hard = (Fraction(2),Fraction(2))
    target = Fraction('1.006246')
    assert PLANAR_MAJORITY_TRIALS[f] < target < moment_band(2,hard,unit,f,planar_cap)[0]
    exact_bulk,_,base = edge(2,hard,unit,f)
    assert exact_bulk == Fraction(134,133) and target < base
    # Homogeneous bounding tensors see the mean of their two shear Green channels.
    from verify_majority_bulk_sections import root_upper
    for density,cap,trial,target,bulk in [
        (f,planar_cap,'1.98266752','1.982665','133/67'),
        (Fraction(9,10),2*root_upper(Fraction(1,10))-Fraction(1,10),
         '1.83883022','1.838830','13/7'),
    ]:
        matrix_fraction = 1-density
        h = 3*matrix_fraction/4
        base = 1+density/(1+h)
        ceiling = base+density*matrix_fraction*cap*Fraction(5,128)/(1+h)**2
        assert ceiling < Fraction(target) < Fraction(trial)
        assert edge(2,unit,hard,density)[0] == Fraction(bulk)
    from finite_staircase_sections import planar_homogeneous_band, shifted
    for matrix,core,density,trial,target,bulk in [
        (hard,unit,Fraction('.91'),'1.056990561','1.056991','418/391'),
        (unit,hard,Fraction('.905'),'1.84633687','1.846335','781/419'),
    ]:
        cap=2*root_upper(1-density)-(1-density)
        low,high=planar_homogeneous_band(matrix,core,density,cap)
        if matrix==hard:
            assert Fraction(trial)<Fraction(target)<low
        else:
            assert high<Fraction(target)<Fraction(trial)
        assert shifted(density,core[0],matrix[0],matrix[1])==Fraction(bulk)
    if rebuild:
        from verify_honeycomb_elasticity import shear_interval
        assert shear_interval(unit,hard,Fraction('.905'),112)[0] > Fraction('1.84633687')
        assert shear_interval(unit,hard,Fraction(9,10),64)[0] > Fraction('1.83883022')
        assert shear_interval(unit,hard,f,128)[0] > Fraction('1.98266752')
        for density, lower_z in REFINED_HONEYCOMBS.items():
            assert plain_enclosure(density,96)[0] > lower_z
        for density in (Fraction(19,20),Fraction(49,50),f):
            assert shear_interval(hard,unit,density,80)[1] < PLANAR_MAJORITY_TRIALS[density]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cells',action='store_true',help='Regenerate the fitted continuum trials.')
    args = parser.parse_args()
    plane = check_angular_identities()
    fcc, bcc = (check_lattice(name) for name in ("FCC","BCC"))
    equal(plane, 6*sp.sqrt(3)/sp.pi)
    equal(fcc, 35*sp.sqrt(3)/(8*sp.pi))
    equal(bcc, 140*sp.sqrt(2)/(27*sp.pi))
    equal(fcc/bcc, 27*sp.sqrt(6)/64)
    a15,_ = a15_geometry()
    equal(a15,7*(45*sp.sqrt(3)+192+125*sp.sqrt(5)+147*sp.sqrt(21))/(1152*sp.pi))
    assert fcc > a15 > bcc
    # Leading transfer for a honeycomb in the planes of the spatial stopping layers.
    y = sp.symbols("y", positive=True)
    transfer = sp.Rational(35,64)*(2*y/3)**2*(3-2*y)/y**2
    equal(transfer.subs(y,0)*plane, fcc)
    check_elastic_response()
    check_stopping_shear()
    check_spatial_conditional_curve()
    check_planar_conditional_curve()
    check_finite_sections(args.cells)
    check_twofold_fraction_extension(args.cells)
    print("Ray primitives, triangle shape, spatial spin weight and physical resolvent identities pass.")
    for name, result in (("Honeycomb",plane),("FCC",fcc),("A15",a15),("BCC",bcc),("FCC/BCC",fcc/bcc)):
        print(f"{name:10} {sp.simplify(result)!s:22} {float(result):.9f}")


if __name__ == "__main__":
    main()
