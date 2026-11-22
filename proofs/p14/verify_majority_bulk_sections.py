"""Exact fraction transfers, hierarchy exclusions and whole physical bulk sections at majority core."""
import argparse
from fractions import Fraction as Q
from math import isqrt

from finite_staircase_sections import PLANAR_MAJORITY_TRIALS, attainable_interval, edge, elastic, gaussian_sums, log_lower, moment_data, shifted
from majority_edge_profiles import HONEYCOMBS, majority_statistic, spatial_prefixes, stopping_mass


def root_upper(t):
    scale = 10**12
    return Q(isqrt(int(t*scale**2))+1, scale)


def spatial_hierarchy_cap(f):
    p = 1-f
    assert p <= Q(1,2)
    a = 3/p-3-2*log_lower(1/p)
    b = 2+(2-4*p)*root_upper(1/p**3)
    return p*p/f*(Q(7,72)*a+Q(35,144)*root_upper(Q(6))*b)


def planar_table():
    from verify_aligned_honeycomb_edge import plain_enclosure
    for g, z in HONEYCOMBS:
        assert plain_enclosure(g,36)[0] > z


def planar_fraction_range():
    # Bound the witness and laminate ceiling on each full subinterval.
    for j in range(8000,9200):
        a,b = Q(j,10000),Q(j+1,10000)
        cap = 2*root_upper(1-a)-(1-a)
        choices = []
        for g,z in HONEYCOMBS:
            if b <= g:
                choices.append(((1-g)*z+(g-b)**2)/(1-a))
            elif g <= a and a-g <= Q(1,100):
                choices.append((1-b)/b*(g*z/(1-g)-(b-g)+2*log_lower((1-g)/(1-a))))
        ratio = Q('1.04') if b <= Q(9,10) else Q('1.01')
        assert 1-cap > ratio*(1-max(choices)), (a,b)


def spatial_fraction_range():
    values,energies = spatial_prefixes()
    thresholds = [(Q('.7475'),Q('1.08')),(Q('.8765'),Q('1.07')),
                  (Q('.889'),Q('1.06')),(Q('.8945'),Q('1.055')),
                  (Q('.924'),Q('1.05')),(Q('.937'),Q('1.04')),
                  (Q('.9395'),Q('1.03')),(Q('.9465'),Q('1.02')),
                  (Q('.949'),Q('1.01')),(Q('.954'),Q('1.001'))]
    for j in range(1400,1908):
        a,b = Q(j,2000),Q(j+1,2000)
        ratio = next(value for stop,value in thresholds if b<=stop)
        advantage = values[j-1400]-ratio*spatial_hierarchy_cap(a)*a/(1-a)**2
        top = Q(7,72)*(1-a)**2+Q(35,144)*root_upper(6*(1-a)**3)
        worst_increment = min(0,energies[j-1400]-ratio*top)*(stopping_mass(b)-stopping_mass(a))
        assert advantage+worst_increment > 0, (a,b)


def moment_band(d, matrix, core, f, z):
    k,m = matrix
    _,n = core
    data = moment_data(k,m,f,z,d)
    return sorted(elastic(m,n,f,*data[:2],total) for total in gaussian_sums(*data))


def physical_sections():
    f = Q(9,10)
    for d,k,l,n,z,cap,other,bulk_values,shear_values in [
        (2,1,'99/100','11/10','.56457','.532456','.99',
         ('1981/1999','20801/20990'),('1.08933287','1.08933290')),
        (3,1,'43/50','21/20','.39055','.372125','.70611',
         ('62/71','5209/5965'),('1.044884828','1.044884832')),
    ]:
        matrix,core = (Q(k),Q(1)),(Q(l),Q(n))
        z,cap,other = map(Q,(z,cap,other))
        assert majority_statistic(d,f) >= z
        if d == 2:
            assert cap > 2*root_upper(1-f)-(1-f) and other == 1-(1-f)**2
        else:
            from verify_aligned_honeycomb_edge import attained_with_tiles
            assert spatial_hierarchy_cap(f)<cap and attained_with_tiles(3,1-f)>=other
        first = edge(d,matrix,core,f,statistic=lambda d,f:z)
        second = edge(d,core,matrix,1-f,statistic=lambda d,f:other)
        assert (first[0],second[0]) == tuple(map(Q,bulk_values))
        left,right = map(Q,shear_values)
        assert max(first[1],second[1]) < left < right < min(first[2],second[2])
        assert moment_band(d,matrix,core,f,cap)[1] < left
        outer = moment_band(d,matrix,core,f,Q(1) if d==2 else Q('.997'))[1]
        if d == 3:
            from spatial_four_tests import exact_four_test_fiber
            enclosure = exact_four_test_fiber(core,matrix,f,first[0])
            assert outer < Q('1.044885225') < enclosure[1] == Q(88763,84950)
        print('Dimension',d,'exact bulk span',bulk_values,'at shear',shear_values,
              'unrestricted maximal edge shear',float(first[2]),float(outer))


def planar_width_fractions(a,b,f,steps,ranges):
    from planar_translation_vertices import PlanarTranslation
    t = PlanarTranslation(a,b)
    assert a[1] > b[1]
    minimum = [Q(1)]*len(ranges)
    samples = []
    for i in range(steps+1):
        x = b[1]+Q(i,steps)*(a[1]-b[1])
        k = shifted(f,a[0],b[0],x)
        samples.append((x,*attainable_interval(2,a,b,f,k,certified_cells=True)))
    for i in range(steps):
        x0,lo0,hi0 = samples[i]
        x,low,high = samples[i+1]
        lower_shift = max(t.second.lower_bound(1/x0)/2,t.third.lower_bound(x)/2-b[1])
        inv_upper = max(2*t.first.lower_bound(x)-1/a[1],2*t.fourth.lower_bound(1/x0))
        outer = shifted(f,a[1],b[1],1/inv_upper)-shifted(f,a[1],b[1],lower_shift)
        low,high = max(low,lo0),min(high,hi0)
        # A common shear band on a larger interval is also available on this interval.
        for stride in (5,10,25,50):
            left = i//stride*stride
            right = min(steps,left+stride)
            low = min(low,max(samples[left][1],samples[right][1]))
            high = max(high,min(samples[left][2],samples[right][2]))
        ratio = (high-low)/outer
        for j,(left,right) in enumerate(ranges):
            if i>=left*steps and i+1<=right*steps:
                minimum[j] = min(minimum[j],ratio)
    return minimum


def interior_sections(steps=1000):
    f = Q(9,10)
    a,b = (Q('0.99'),Q('1.1')),(Q(1),Q(1))
    ranges = [(0,1),(Q(1,4),Q(3,4)),(Q(2,5),Q(3,5))]
    minimum = planar_width_fractions(a,b,f,steps,ranges)
    print('Uniform planar interior width fractions',*[float(v) for v in minimum],flush=True)
    assert all(r>v for r,v in zip(minimum,map(Q,('.5653','.9071','.9586'))))
    k = Q(83162389,83918020)
    low,high = attainable_interval(2,a,b,f,k,certified_cells=True)
    from finite_staircase_sections import necessary_interval
    ol,oh = necessary_interval(2,a,b,f,k)
    assert low<Q('1.08932947023')<Q('1.08933447256')<high and (high-low)/(oh-ol)>Q('.9728')
    from spatial_four_tests import exact_four_test_fiber
    a,k = (Q(43,50),Q(21,20)),Q(739669,847030)
    low,high = attainable_interval(3,a,b,f,k,certified_cells=True)
    ol,oh = exact_four_test_fiber(a,b,f,k)
    assert low<Q('1.04488466761')<Q('1.04488509549')<high and (high-low)/(oh-ol)>Q('.654')


def ordered_spatial_example():
    f = Q(4,5)
    matrix,core = (Q(1),Q(1)),(Q(2),Q(11,10))
    lo,hi = attainable_interval(3,core,matrix,f,Q(33,19),certified_cells=True)
    target = Q('1.07919006')
    assert lo<target<hi
    assert moment_band(3,matrix,core,f,spatial_hierarchy_cap(f))[1] < Q('1.079190046') < target
    assert majority_statistic(3,f) > Q('1.061')*spatial_hierarchy_cap(f)
    assert majority_statistic(3,Q(9,10)) > Q('1.049')*spatial_hierarchy_cap(Q(9,10))


def ordinary_planar_examples():
    from verify_honeycomb_elasticity import shear_interval
    matrix,core = (Q(2),Q(2)),(Q(1),Q(1))
    for f,bulk,witness,mesh in [(Q(4,5),Q(22,19),Q('1.13150'),32),
                                (Q(17,20),Q(86,77),Q('1.09685'),32),
                                (Q(7,8),Q(34,31),Q('1.08003'),32),
                                (Q(9,10),Q(14,13),Q('1.06350620'),160)]:
        assert shear_interval(matrix,core,f,mesh)[1] < PLANAR_MAJORITY_TRIALS[f] < witness
        cap = 2*root_upper(1-f)-(1-f)
        assert witness < moment_band(2,matrix,core,f,cap)[0]
        assert shifted(f,core[0],matrix[0],matrix[1]) == bulk
        assert witness < edge(2,matrix,core,f)[2]



TRANSPORTED = [
    (160, Q(9,10), '.316225', '.318', (
        '-1/4','21121665473/14400000000','-11342831424704803/3600000000000000',
        '288971856441277/150000000000000','10514601583477/1200000000000000')),
    (112, 1-Q('.3192')**2, '.318', '.3204', (
        '-1/4','29561425969/20160000000','-377924084341427/120000000000000',
        '8086795744369469/4200000000000000','666113350553/75000000000000')),
    (80, 1-Q('.32145')**2, '.3204', '.3225', (
        '-1/4','7036877011/4800000000','-3777981985079821/1200000000000000',
        '11547927724441/6000000000000','10757971713353/1200000000000000')),
]


def ordinary_fraction_extension(regenerate=False):
    import sympy as sp
    from verify_honeycomb_elasticity import check_fraction_range, fraction_polynomial, positive_bernstein
    u,t = sp.symbols('u t')
    f = 1-u*u
    z = 2*u-u*u
    floor = 2-2*f*(4+z)/(8-3*u*u+(2-u*u)*z)
    num,den = sp.fraction(sp.cancel(floor-Q(1,10**8)))
    if den.subs(u,Q(1,3)) < 0:
        num,den = -num,-den
    for mesh,anchor,left,right,terms in TRANSPORTED:
        coeffs = list(map(Q,terms))
        if regenerate:
            _,calculated = fraction_polynomial(mesh,anchor)
            coeffs = calculated.all_coeffs()
        poly = sp.Poly.from_list(coeffs,t).as_expr().subs(t,f)
        gap = sp.expand(num*f*(1-f)-den*poly)
        a,b = Q(left),Q(right)
        assert positive_bernstein(den,u,a,b) and positive_bernstein(gap,u,a,b)
    assert Q('.316225')**2 < Q(1,10) and Q(258,800)==Q('.3225')
    if regenerate:
        check_fraction_range(258,264,800,mesh=48,margin=Q(1,2000000))
        check_fraction_range(66,70,200,mesh=40,margin=Q(1,1000000))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--planar-table',action='store_true')
    cli.add_argument('--ordinary',action='store_true')
    cli.add_argument('--ordinary-range',action='store_true',help='regenerate the transported continuum trials')
    options = cli.parse_args()
    if options.planar_table:
        planar_table()
    if options.ordinary:
        ordinary_planar_examples()
    ordinary_fraction_extension(options.ordinary_range)
    planar_fraction_range()
    spatial_fraction_range()
    assert spatial_hierarchy_cap(Q(7,10)) < Q('.583172')
    assert spatial_hierarchy_cap(Q(4,5)) < Q('.501604')
    assert spatial_hierarchy_cap(Q(9,10)) < Q('.372125')
    physical_sections()
    interior_sections()
    ordered_spatial_example()
