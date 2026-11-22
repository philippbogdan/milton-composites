"""Exact rational attainable shear intervals at a prescribed bulk in 2D and 3D."""

from fractions import Fraction
from math import isqrt


# Lower endpoints certified by verify_honeycomb_fourth_field.py. Numerators
# index the core fraction j/48. The fourth-field entries have denominator 10000.
HONEYCOMB = {24: 9371, 25: 9297, 26: 9240, 27: 9176, 28: 9107,
             29: 9030, 30: 8944, 31: 8848, 32: 8741}

# Direct spatial staircase energies, certified in verify_transverse_staircase.py.
# Each value rounds toward the attained matrix-laminate shear. Normalize by
# the matrix shear so a change of units preserves the computed interval.
_SPATIAL_TRIALS = [
    (1, 1, 2, 2, "1/2", "1.401627298"), (2, 2, 1, 1, "1/2", "1.421451520"),
    (2, 1, 1, 2, "1/2", "1.409466373"), (1, 2, 2, 1, "1/2", "1.417882668"),
    (1, 1, "1/2", "6/5", "1/2", "1.0951716751"),
    ("1/2", "6/5", 1, 1, "1/2", "1.0951367082"),
    (3, 1, 1, "11/10", "7/36", "1.0187579940470"),
    (1, "11/10", 3, 1, "67/220", "1.0685046772420"),
    (1, 2, 2, 1, "7/34", "1.7345632619828"),
    (2, 1, 1, 2, "7/25", "1.2127886709370"),
    (1, 1, 2, 2, "5/17", "1.2187778042775"),
    (1, 1, 2, 2, "5/24", "1.1503188704166"),
]
SPATIAL_TRIALS = {(k/m, l/m, n/m, f): value/m for k, m, l, n, f, value
                  in (map(Fraction, row) for row in _SPATIAL_TRIALS)}

# Spatial shears with graded and coated planar stopping textures. The decimal
# witnesses round inwards from the rational differential barriers.
SPATIAL_COATED_TRIALS = {
    (k/m,l/m,n/m):value/m for k,m,l,n,value in (map(Fraction,row) for row in [
        (1,1,2,2,"1.40177544"), (2,2,1,1,"1.42136631"),
        (2,1,1,2,"1.40973175"), (1,2,2,1,"1.41780936"),
        (8,1,2,2,"1.42367227"), (2,2,8,1,"1.42140830"),
        (200,1,400,2,"1.43234767"), (400,2,200,1,"1.43212076"),
        (1,1,"13/23","6/5","1.0951746810"), ("13/23","6/5",1,1,"1.0951739454"),
        (56,1,70,"5/4","1.1193718317"), (70,"5/4",56,1,"1.1193706621"),
        (500,1,625,"5/4","1.11944368"), (625,"5/4",500,1,"1.11941615"),
    ])
}

# Weighted C15 displacement and flux certificates, including the honeycomb prism trials.
# These stored half-volume witnesses use the matrix shear as their unit.
SPATIAL_C15_TRIALS = {
    (k/m,l/m,n/m): value/m for k,m,l,n,value in (map(Fraction,row) for row in [
        (2,2,1,1,"1.4212412307"), (1,2,2,1,"1.4177251164"),
        (1,1,2,2,"1.4018399602"), (2,1,1,2,"1.4098296707"),
        (10,10,1,1,"3.8228984656"), (1,10,10,1,"3.7596799228"),
        (1,1,10,10,"2.4820913907"), (10,1,1,10,"3.2400860763"),
        (1,1,"1/2","1/100","0.2794442741"), ("1/10",1,1,"1/100","0.2759837322"),
        (1,1,"1/2","1/1000","0.2666512199"), ("1/10",1,1,"1/1000","0.2638118652"),
    ])
}

# Direct shear tests on the continuum coating at half fractions.
PLANAR_COATED_TRIALS = {
    (1,1,2,2): Fraction("1.36817885"), (2,2,1,1): Fraction("1.37548484"),
    (2,1,1,2): Fraction("1.38408010"), (1,2,2,1): Fraction("1.36389932"),
    (1,1,10,10): Fraction("2.10863462"), (10,10,1,1): Fraction("2.33012001"),
    (10,1,1,10): Fraction("3.11637118"), (1,10,10,1): Fraction("2.03427361"),
    (100,100,50,1): Fraction("3.07178651"), (10,100,100,1): Fraction("2.87285221"),
    (1000,1000,500,1): Fraction("3.2245971"),
    (100,1000,1000,1): Fraction("3.1903016"),
}


# The planar majority honeycomb with matrix (2,2) and core (1,1).
# Each upper shear rounds outwards from the conforming trial energy.
PLANAR_MAJORITY_TRIALS = dict((Fraction(f),Fraction(v)) for f,v in [
    ("4/5","1.13149453"),("17/20","1.09683035"),("7/8","1.08001629"),
    ("9/10","1.06350611829"),("181/200","1.060245867"),("363/400","1.0586161339"),
    ("909/1000","1.0576404567"),("91/100","1.056990561"),("19/20","1.031352880"),
    ("49/50","1.012488392"),("99/100","1.006244328"),
])


PLANAR_HONEYCOMB_THIRD = {
    (Fraction(40,3),10,Fraction(4,3),1): Fraction("3.3288868033"),
    (Fraction(13,3),10,Fraction(31,3),1): Fraction("3.1776069133"),
    (Fraction(400,3),100,Fraction(151,3),1): Fraction("4.91073233"),
    (Fraction(130,3),100,Fraction(301,3),1): Fraction("4.84560984"),
    (Fraction(4000,3),1000,Fraction(1501,3),1): Fraction("5.2202544"),
    (Fraction(1300,3),1000,Fraction(3001,3),1): Fraction("5.223326"),
}


PLANAR_HEXAGON_GAIN = Fraction(74115, 10**6)

# One fixed displacement at core shear 1/125 gives this affine majorant
# in the same matrix units as the half-volume probes below.
PLANAR_OPPOSED_SHEAR_LINE = Fraction("0.001797966"), Fraction("2.701495")

# Half-volume trials for matrix (1/10,1) and core (1,n), in matrix shear units.
PLANAR_OPPOSED_PROBES = tuple((Fraction(1, d), Fraction(upper)) for d, upper in (
    (100, ".0287285221"), (80, ".0351984750"), (60, ".0454642340"),
    (45, ".0584449181"), (32, ".0782355291"), (24, ".0996044642")))

# The half-area honeycomb P2 displacement gives a cubic numerator over
# (1+n)(21+10n). Every coefficient here is rounded upwards in matrix units.
PLANAR_OPPOSED_P2_NUMERATOR = (36379345246, 57185441443843, 52451214855703, 11926419434618)


def planar_opposed_p2_shear(n):
    a, b, c, d = PLANAR_OPPOSED_P2_NUMERATOR
    return (a+n*(b+n*(c+n*d)))/(10**12*(1+n)*(21+10*n))


def shifted(f, a, b, y):
    return 1/(f/(a+y)+(1-f)/(b+y))-y


def planar_contact_interval(ordered, bulk, low, high):
    """Extend a twofold half-volume inner interval using the certified planar arcs, in unit shear."""
    if ordered:
        edge = Fraction(7, 5)
        arcs = ((Fraction(15542899043291,11082273038651),Fraction("0.34521")),
                (Fraction(2054980322261,1462282700101),Fraction("0.35312")))
        curve = (35*bulk-94)/(35*bulk-82)
        if bulk == Fraction(5190416393,3703502519):
            low = min(low,Fraction("1.36423152"))
    else:
        edge = Fraction(10, 7)
        arcs = ((Fraction(1079124238241,756715647161),Fraction("0.32479")),
                (Fraction(3182527562110,2232267778537),Fraction("0.337822")),
                (Fraction(17455303304809,12265544606629),Fraction("0.33892")),
                (Fraction(1288652,905615),Fraction("0.815")))
        curve = 2*(23*bulk-70)/(11*bulk-70)
        if bulk == Fraction(60020887694,42058045073):
            high = max(high,Fraction("1.36924329"))
    from verify_planar_staircase_contact import SECTIONS
    points=[(edge,Fraction(15,11) if ordered else Fraction(26,19))]
    points.extend((Fraction(k),Fraction(m)) for k,_,m in SECTIONS[ordered])
    points.sort()
    for left,right in zip(points,points[1:]):
        if left[0]<=bulk<=right[0]:
            values=(at_bulk(2,left,right,bulk),at_bulk(2,right,left,bulk))
            if ordered:
                low=min(low,*values)
            else:
                high=max(high,*values)
            break
    distance = abs(bulk-edge)
    bounds = [constant for end, constant in arcs if distance <= abs(end-edge)]
    if ordered and Fraction("1.400567")<=bulk<=Fraction("1.404675"):
        bounds.append(Fraction("0.3008"))
    if not ordered and Fraction("1.423865")<=bulk<=Fraction("1.428030"):
        bounds.append(Fraction("0.2888"))
    if not bounds:
        return low, high
    # A rational upper bound on sqrt(distance), retaining precision arbitrarily close to the edge.
    a, b = distance.as_integer_ratio()
    scale = 2**40
    root = Fraction(isqrt(a*b*scale**2)+1, b*scale)
    error = min(bounds)*distance*root
    return (min(low, curve+error), high) if ordered else (low, max(high, curve-error))


def spatial_paired_supports(softer, harder, hard_fraction, bulk, low, high):
    """Apply the fraction-independent spatial supports on the paired-normal phase family."""
    scale = harder[1]
    k, l, n = harder[0]/scale, softer[0]/scale, softer[1]/scale
    if k <= l or n*(6*k*l+17*k+5*l+16) != 6*k*l+3*k+19*l+16:
        return low, high

    def bound(matrix, core, fraction, ratio):
        km, m = matrix
        kc, mc = core
        b = 4*m/3
        s = shear_shift(3, km, m)
        kstar, mstar = shifted(fraction, km, kc, b), shifted(fraction, m, mc, s)
        slope = 2*ratio/15*((mc-m)*(kc+b)/((kc-km)*(mc+s)))**2
        return 1/(1/(mstar+s)+slope*(1/(bulk+b)-1/(kstar+b)))-s

    upper_ratio = (9*k+14)*(6*k*l+3*k+19*l+16)/(56*(l+1))
    high = min(high, bound(harder, softer, hard_fraction, upper_ratio))
    if 2*l >= 1:
        a, b, c = l/n, k/n, 1/n
        lower_ratio = ((3*b+4*c)*(9*a+6*a*c+8+12*c)
                       *((3*a+8)**2+(b-a)*(42/(c-1)+9*(a+2)))
                       /(4*(3*b+4)*(48*b+57*b*c+136*c+4*c**2)))
        low = max(low, bound(softer, harder, 1-hard_fraction, lower_ratio))
    return low, high


def gaussian_sums(h, v, R, A, D):
    return h+A*v/(A*h-1), R+h-D*v/(D*(R-h)-1)


def elastic(m, n, f, h, v, s):
    delta = n-m
    return m+f*delta*(1+(s-h)*delta)/(1+s*delta+(s*h-h*h-v)*delta**2)


def moment_data(k, m, f, z, dimension):
    p, R = 1-f, 1/m
    if dimension == 2:
        a = 1/(k+m)
        h, v = p*(a+R)/2, p*z*(R-a)**2/4
        A, D = (m+k/2)/p, m/f
    else:
        a = 1/(k+4*m/3)
        h, v = p*(4*a/3+2*R)/5, 32*p*z*(R-a)**2/175
        A = (m+(6*k+7*m)/10)/p
        D = (m-shifted(f, 0, m, 15*k*m/(4*m+42*k)))/f
    return h, v, R, A, D


def planar_homogeneous_band(matrix, core, f, z):
    """Two physical shear bounds at fixed planar fourth statistic on the exact bulk edge."""
    k,m = map(Fraction,matrix)
    l,n = map(Fraction,core)
    f,z = Fraction(f),Fraction(z)
    delta = n-m
    h,variance,*_ = moment_data(k,m,f,z,2) if 0<f<1 else (0,0)
    base = m+f*delta/(1+h*delta)
    lower_k,upper_k = sorted((k,l),reverse=delta<0)
    factor = f*variance*delta**3/(1+h*delta)**2
    return tuple(sorted(base+factor*(1-delta*(1/(bulk+shear)+1/shear)/2)
                        for bulk,shear in ((lower_k,m),(upper_k,n))))


def planar_nested_band(matrix, core, f, z):
    """Shear bounds when the second field vanishes in the core, as at a distinct-bulk edge."""
    k, m = map(Fraction, matrix)
    l, n = map(Fraction, core)
    f, z = Fraction(f), Fraction(z)
    if min(k,l,m,n) <= 0:
        raise ValueError("The phase bulk and shear moduli must be positive.")
    if not 0 <= f <= 1 or not 0 <= z <= 1:
        raise ValueError("The core fraction and fourth statistic must be in [0,1].")
    comparisons = ((min(k,l),min(m,n)), (max(k,l),max(m,n)))
    bounds = []
    for bulk, shear in comparisons:
        virtual_shear = shifted(z,n,m,shear_shift(2,bulk,shear))
        bounds.append(shifted(f,n,m,shear_shift(2,k,virtual_shear)))
    return tuple(bounds)


def planar_opposite_matrix_witness(matrix, core, f, z):
    """Test whether the opposite matrix shear is reached on this planar bulk edge."""
    k, m = map(Fraction,matrix)
    l, n = map(Fraction,core)
    f,z = Fraction(f),Fraction(z)
    if (l-k)*(m-n) <= 0:
        return None
    difference = abs(1/n-1/m)
    r = 1-2*abs(1/k-1/l)/difference
    if r < 0:
        return None
    threshold = r
    if n < m:
        base = 1/m+1/l
        eta = base/(base+difference)
        threshold = r/(r+(1-r)*eta)
    if z >= threshold:
        return shifted(f, n, m, shear_shift(2, l, n))
    return None


def spatial_stress_gain(matrix, core, *, f=None, z=None):
    """Inverse compliance comparison, with the geometric order-zero restriction at a bulk edge."""
    k, m = map(Fraction, matrix)
    l, n = map(Fraction, core)
    if min(k,l,m,n) <= 0:
        raise ValueError("The phase bulk and shear moduli must be positive.")
    shear = max(1/m,1/n)
    transverse = shear/3 + Fraction(4,9)*max(1/k,1/l)
    # Seventieths of the energy in tangential deviator and tangential trace, respectively.
    modes = [(a/shear+b/transverse)/70 for a,b in ((2,12),(5,10),(15,5),(35,0),(70,0))]
    higher = min(modes[1:])
    if f is None and z is None:
        return min(modes)
    if f is None or z is None:
        raise ValueError("The core fraction and fourth statistic are needed together.")
    f,z = Fraction(f),Fraction(z)
    if not 0 <= f <= 1 or not 0 <= z <= 1:
        raise ValueError("The core fraction and fourth statistic must be in [0,1].")
    other_share = min(1,f*z/((8-f)*(1-z))) if z<1 else 1
    return min(modes[0],higher)+other_share*max(0,higher-modes[0])


def spatial_edge_band(matrix, core, f, z):
    """Shear bounds with core second field zero and prescribed spatial fourth statistic."""
    from angular_shear_sections import shift_parts
    k, m = map(Fraction, matrix)
    l, n = map(Fraction, core)
    f, z = Fraction(f), Fraction(z)
    if not 0 <= f <= 1 or not 0 <= z <= 1:
        raise ValueError("The core fraction and fourth statistic must be in [0,1].")
    gain = spatial_stress_gain((k,m),(l,n),f=f,z=z)
    virtual = shifted(z,1/n,1/m,1/gain-max(1/m,1/n))
    inv_num,inv_den = shift_parts(3,True,1/k,1/m,virtual)
    num,den = shift_parts(3,False,k,m,m+z*(n-m))
    return shifted(f,n,m,inv_den/inv_num),shifted(f,n,m,num/den)


def translated_planar_upper(matrix,core,f,z):
    """Upper Gaussian shear test at the last translation with positive phase bulk moduli."""
    k,m=map(Fraction,matrix)
    l,n=map(Fraction,core)
    f,z=Fraction(f),Fraction(z)
    tau=-Fraction(1)/max(k,l)
    m1,n1=m/(1-tau*m),n/(1-tau*n)
    if k>=l:
        # The translated matrix bulk tends to infinity and its left budget diverges.
        h=(1-f)/(2*m1)
        v=(1-f)*z/(4*m1*m1)
        node=h+v/h
    else:
        data=moment_data(k/(1+tau*k),m1,f,z,2)
        h,v=data[:2]
        node=gaussian_sums(*data)[0]
    upper=min(max(m1,n1),elastic(m1,n1,f,h,v,node))
    return upper/(1+tau*upper)


def log_atanh_lower(x):
    """Lower bound for log(x) for rational 1 <= x <= 2."""
    u = (x-1)/(x+1)
    return 2*sum(u**(2*j+1)/(2*j+1) for j in range(18))


def log_lower(x):
    exponent = x.numerator.bit_length()-x.denominator.bit_length()
    if 2**exponent > x:
        exponent -= 1
    return exponent*log_atanh_lower(Fraction(2))+log_atanh_lower(x/2**exponent)


def honeycomb_lift_gain(f):
    """Certified gain from using planar honeycombs in spatial stopping layers."""
    gain = 0
    p = 1-f
    def core_mass(x):
        return p**3*x/(1-x)**3
    for j, numerator in HONEYCOMB.items():
        left, right = Fraction(j-1,48), Fraction(j,48)
        lower = (3*left-1)/2
        upper = min(f, (3*right-1)/2)
        if upper <= lower:
            continue
        # Positive tail in 1-Z_planar gives an upper bound at the left endpoint.
        former = (1-left)*(1-sum(2*left**s/(s*(s+1)) for s in range(2,20)))
        new = (1-right)*Fraction(numerator,10000)
        gain += (core_mass(upper)-core_mass(lower))*max(0,new-former)
    return 35*gain/(64*f*p)


def attained_statistic(dimension, f):
    """Attain an exact rational fourth statistic by combining at the same fraction."""
    p = 1-f
    log_inv_p = log_lower(1/p)
    if dimension == 2:
        choices = [1-f*f, p/f*(2*log_inv_p-f)]
        h = Fraction(3,10)
        if f <= h:
            choices.append(((1-h)*Fraction(9754,10000)+(h-f)**2)/p)
        for j, numerator in HONEYCOMB.items():
            h = Fraction(j,48)
            if h >= f:
                choices.append(((1-h)*Fraction(numerator,10000)+(h-f)**2)/p)
        return max(choices)
    lifted = p*(35*log_atanh_lower(Fraction(3, 2))-28)/24
    lifted += 7*p*(15-2*p)*log_inv_p/(72*f)
    return max(7*p/12, lifted+honeycomb_lift_gain(f))


def shear_shift(dimension, k, m):
    return k*m/(k+2*m) if dimension == 2 else m*(9*k+8*m)/(6*(k+2*m))


def cubic_axis_shear(matrix,core,f):
    """Attained isotropic arithmetic shear of the equal-coordinate-normal grain."""
    k,m=map(Fraction,matrix)
    n=Fraction(core[1])
    f=Fraction(f)
    delta=n-m
    a=m+f*delta/(1+2*(1-f)*delta/(3*k+4*m))
    b=m+f*delta/(1+2*(1-f)*delta/(3*m))
    return (2*a+3*b)/5


def triangular_shear_trial(matrix, core, f):
    """Shear test on the planar tiling of hexagons, triangles and fine plies."""
    k, m = map(Fraction, matrix)
    l, n = map(Fraction, core)
    f = Fraction(f)
    p = 1-f
    if min(k, m, l, n) <= 0 or not 0 <= f <= 1:
        raise ValueError("Require positive moduli and a phase fraction between zero and one.")
    if f in (0, 1) or n == m:
        return p*m+f*n
    if n > m:
        # Equilibrated stress on a higher-shear core of fraction f.
        A = (1/n+1/l)/3+2*p/f*(1/n+1/k)
        B = p*(1/m-1/n)
        return 1/(1/n+A*B/(A+B))
    wall_normal = (m+n)/2-(m-n)**2/(2*(k+l+m+n))
    wall_shear = 2*m*n/(m+n)
    uniform = p*p*m+f*f*n+f*p*(wall_normal+wall_shear)
    cross = n+p*(wall_shear-n)
    band = (Fraction(4,3)-PLANAR_HEXAGON_GAIN)*n+p*wall_shear/f
    return (uniform*band-cross*cross)/(uniform-2*cross+band)


def edge(dimension, matrix, core, f, honeycomb_mesh=0, statistic=attained_statistic,
         certified_cells=False):
    """Return matrix bulk and two shears attained there."""
    k, m = matrix = tuple(map(Fraction,matrix))
    l, n = core = tuple(map(Fraction,core))
    f = Fraction(f)
    beta = Fraction(2*(dimension-1), dimension)
    bulk = shifted(f, l, k, beta*m)
    base = shifted(f, n, m, shear_shift(dimension, k, m))
    if f == 0 or f == 1 or m == n:
        return bulk, base, base
    z = statistic(dimension, f)
    if dimension == 2:
        low, high = planar_nested_band(matrix,core,f,z)
        witness = low if n>m else high
        if certified_cells:
            triangle = triangular_shear_trial(matrix,core,f)
            witness = max(witness,triangle) if n>m else min(witness,triangle)
            opposite = planar_opposite_matrix_witness(matrix,core,f,z)
            if opposite is not None:
                witness = max(witness,opposite) if n>m else min(witness,opposite)
    if certified_cells and dimension == 2 and f in (Fraction(1,2), Fraction(1,3)):
        unit = min(m,n)
        table = PLANAR_COATED_TRIALS if 2*f == 1 else PLANAR_HONEYCOMB_THIRD
        trial = table.get((k/unit,m/unit,l/unit,n/unit))
        if trial is not None:
            witness = max(witness,unit*trial) if n>m else min(witness,unit*trial)
        if 2*f == 1 and 10*k == m == l and n < m:
            transported = min(upper*max(m,n/ref) for ref, upper in PLANAR_OPPOSED_PROBES)
            intercept, slope = PLANAR_OPPOSED_SHEAR_LINE
            witness = min(witness, transported, intercept*m+slope*n, m*planar_opposed_p2_shear(n/m))
    if certified_cells and dimension == 2 and k == m == 2*l == 2*n:
        trial = PLANAR_MAJORITY_TRIALS.get(f)
        if trial is not None:
            witness = min(witness,n*trial)
    if dimension == 3:
        low, high = spatial_edge_band(matrix,core,f,z)
        axis = cubic_axis_shear(matrix,core,f)
        witness = max(low,axis) if n>m else min(high,axis)
        trial = SPATIAL_TRIALS.get((k/m, l/m, n/m, f))
        if trial is not None:
            witness = max(witness, m*trial) if n > m else min(witness, m*trial)
        if 2*f == 1:
            tables = (SPATIAL_C15_TRIALS, SPATIAL_COATED_TRIALS) if certified_cells else (SPATIAL_C15_TRIALS,)
            for trial_table in tables:
                trial = trial_table.get((k/m,l/m,n/m))
                if trial is not None:
                    witness = max(witness,m*trial) if n>m else min(witness,m*trial)
    if honeycomb_mesh:
        from verify_honeycomb_elasticity import shear_interval
        honey_low, honey_high = shear_interval(matrix,core,f,honeycomb_mesh)
        witness = max(witness,honey_low) if n>m else min(witness,honey_high)
    if n > m:
        return bulk, base, witness
    return bulk, witness, base


def at_bulk(dimension, matrix, core, bulk):
    """Shear attained by one isotropic sequential laminate of the two materials."""
    k, m = matrix
    l, n = core
    t = Fraction(2*(dimension-1), dimension)*m
    f = (1/(bulk+t)-1/(k+t))/(1/(l+t)-1/(k+t))
    return shifted(f, n, m, shear_shift(dimension, k, m))


def composition_matrix_sections(dimension, low_shear, high_shear, bulk):
    """The two bulk-permitted low-shear fractions and their matrix and axis shears.

    Both phase bulks and both phase shears must be distinct. The formulas also
    accept a symbolic bulk for certifying whole intervals at once.
    """
    k, m = low_shear
    l, n = high_shear
    beta = Fraction(2*(dimension-1), dimension)
    mult = Fraction(2, dimension+2)
    rows = []
    for low_matrix in (True, False):
        x, u, v = (k, m, n) if low_matrix else (l, n, m)
        shift = beta*u
        f = (bulk-l)*(k+shift)/((k-l)*(bulk+shift))
        q = 1-f if low_matrix else f
        def shear(gamma):
            return u+q*(v-u)/(1+(1-q)*(v-u)*gamma)
        g1, g2 = Fraction(2, dimension)/(x+shift), Fraction(2, dimension)/u
        base = shear(mult*g1+(1-mult)*g2)
        axial, diagonal = shear(g1), shear(g2)
        trial = (1/(mult/axial+(1-mult)/diagonal) if low_matrix and dimension == 2
                 else mult*axial+(1-mult)*diagonal)
        rows.append((f, base, trial))
    return tuple(rows)


def square_crystal_shear_bounds(bulk, axial, diagonal):
    """Rational enclosure of the isotropic rotation aggregate's shear at positive bulk."""
    radicand = (1+bulk/axial)*(1+bulk/diagonal)
    scale = 10**24
    lower = Fraction(isqrt(int(radicand*scale**2)),scale)
    upper = lower if lower**2==radicand else lower+Fraction(1,scale)
    # Rationalize the square-crystal formula to avoid subtracting a near-unit root.
    factor = axial*diagonal/(axial+diagonal+bulk)
    return factor*(1+lower),factor*(1+upper)


def planar_perpendicular_coatings(matrix, core, f, *, tile_inside=False):
    """Enclose the shear of a square grain, with the fine tile inside or outside the axial coating."""
    k,m = map(Fraction,matrix)
    l,n = map(Fraction,core)
    f = Fraction(f)
    if min(k,l,m,n)<=0 or not 0<f<1:
        raise ValueError("Require positive phases and a nontrivial core fraction")
    density = (1+f)/2
    fine_bulk = shifted(1-density,k,l,n)
    fine_axial = shifted(1-density,m,n,0)
    fine_diagonal = shifted(1-density,m,n,l)
    tile = f/density
    if tile_inside:
        bulk = shifted(tile,fine_bulk,k,m)
        axial = shifted(tile,fine_axial,m,k)
    else:
        bulk = shifted(1-tile,k,fine_bulk,fine_axial)
        axial = shifted(1-tile,m,fine_axial,fine_bulk)
    diagonal = shifted(tile,fine_diagonal,m,0)
    return bulk,*square_crystal_shear_bounds(bulk,axial,diagonal)


def angular_join(dimension, matrix, core, bulk):
    """Attained shears from two isotropic grains at a prescribed intermediate bulk."""
    k,m = map(Fraction,matrix)
    l,n = map(Fraction,core)
    bulk = Fraction(bulk)
    if dimension not in (2,3) or k==l or min(k,m,l,n)<=0:
        raise ValueError("Use dimension two or three and positive grains with distinct bulks")
    if not min(k,l)<=bulk<=max(k,l):
        raise ValueError("Bulk lies outside the two grain bulks")
    t = Fraction(2*(dimension-1),dimension)*m
    f = (bulk-k)*(l+t)/((l-k)*(bulk+t))
    if f in (0,1) or n==m:
        value = m+f*(n-m)
        return value,value
    p,delta = 1-f,n-m
    base = shifted(f,n,m,shear_shift(dimension,k,m))
    if dimension==3:
        # Three axis normals, followed by rotations attaining their Voigt shear.
        witness = m+f*delta/5*(2/(1+2*p*delta/(3*k+4*m))+3/(1+2*p*delta/(3*m)))
    else:
        # Six positive terms of -log(1-f) in the planar stopping-layer statistic.
        z = p*(1+f+2*f**2/3+f**3/2+2*f**4/5+f**5/3)
        data = moment_data(k,m,f,z,2)
        s0,sr = gaussian_sums(*data)
        witness = elastic(m,n,f,*data[:2],sr if delta>0 else s0)
    return min(base,witness),max(base,witness)


def coated(dimension, matrix, other, other_fraction, bulk_shift, honeycomb_mesh=0,
           statistic=attained_statistic, certified_cells=False):
    """Vary the fine concentration, then coat by pure matrix at the original fraction."""
    k, m = matrix
    _, n = other
    beta = Fraction(2*(dimension-1), dimension)
    t = (1/(k+bulk_shift)-1/(k+beta*m))/(1/(k+beta*n)-1/(k+beta*m))
    inner_matrix_fraction = 1-(1-other_fraction)*t
    weight = other_fraction/inner_matrix_fraction
    _, low, high = edge(dimension,other,matrix,1-inner_matrix_fraction,honeycomb_mesh,statistic,
                        certified_cells)
    s = shear_shift(dimension, k, m)
    return shifted(weight, low, m, s), shifted(weight, high, m, s)


def attainable_interval(dimension, phase1, phase2, fraction1, bulk, *, honeycomb_mesh=0,
                        certified_cells=False, planar_interior=False, spatial_grains=False,
                        spatial_grain_pairs=False):
    """Guaranteed closed shear interval, or None outside the sharp bulk range.

    Arguments may be integers, Fractions or rational strings such as '2/5'.
    Stored weighted C15 shear witnesses are included at their half-volume phase pairs.
    An optional planar mesh size adds direct, certified honeycomb shear trials.
    certified_cells adds graded cells, angular paths in the conditional shear
    bounds, aligned triangle textures, spatial stopping layers, and spatial
    nested coatings. It also includes shears shared by all bulk-permitted fractions.
    planar_interior adds rotated sequential grains, archived grain rectangles,
    aligned orthotropic coating pairs, and translated planar strain and stress trials.
    spatial_grains adds compatible rotations of circular, triangular and square
    cone textures at their uniform hydrostatic stress and uniform dilation bulks.
    spatial_grain_pairs also adds perpendicular-normal laminates and archived
    mixtures of orthotropic grains at their certified phase pairs.
    """
    a, b = tuple(map(Fraction, phase1)), tuple(map(Fraction, phase2))
    f, K = Fraction(fraction1), Fraction(bulk)
    if dimension not in (2, 3) or min(*a, *b) <= 0 or not 0 <= f <= 1:
        raise ValueError("Require dimension 2 or 3, positive moduli and fraction in [0,1]")
    if honeycomb_mesh and (dimension != 2 or not isinstance(honeycomb_mesh,int) or honeycomb_mesh<1):
        raise ValueError("A honeycomb mesh must be a positive integer for a planar problem")
    if f in (0, 1):
        k, m = a if f == 1 else b
        return (m, m) if K == k else None
    if a[0] == b[0]:
        if K != a[0]:
            return None
        return tuple(sorted(shifted(f, a[1], b[1], shear_shift(dimension, a[0], m))
                            for m in (a[1], b[1])))
    beta = Fraction(2*(dimension-1), dimension)
    edge_bulks = [shifted(f, a[0], b[0], beta*m) for m in (a[1],b[1])]
    if not min(edge_bulks)<=K<=max(edge_bulks):
        return None
    statistic = attained_statistic
    if certified_cells:
        from verify_aligned_honeycomb_edge import attained_with_tiles
        statistic = attained_with_tiles
    recipes = ((a,b,1-f),(b,a,f))
    if K in edge_bulks:
        recipe = recipes[edge_bulks.index(K)]
        bands = [edge(dimension,*recipe,honeycomb_mesh,statistic,certified_cells)[1:]]
    else:
        left,right = (edge(dimension,*recipe,honeycomb_mesh,statistic,certified_cells)
                      for recipe in recipes)
        x = f*(1-f)*(a[0]-b[0])**2/(f*a[0]+(1-f)*b[0]-K)-(1-f)*a[0]-f*b[0]
        bands = [coated(dimension,a,b,1-f,x,honeycomb_mesh,statistic,certified_cells),
                 coated(dimension,b,a,f,x,honeycomb_mesh,statistic,certified_cells)]
        for outer,inner in ((left,right),(right,left)):
            bands.append(tuple(at_bulk(dimension,(outer[0],outer[j]),(inner[0],inner[j]),K)
                               for j in (1,2)))
        if dimension==2:
            from planar_paired_coatings import fourth_order_grain
            for matrix,core,h in recipes:
                grains = (planar_perpendicular_coatings(matrix,core,h),
                          planar_perpendicular_coatings(matrix,core,h,tile_inside=True),
                          fourth_order_grain(matrix,core,h))
                for grain,lo,hi in grains:
                    for (ek,elo,ehi),(outer,other,_) in zip((left,right),recipes):
                        em = elo if other[1]>outer[1] else ehi
                        if min(ek,grain)<=K<=max(ek,grain) and ek!=grain:
                            # At fixed outer material and bulk, the shear increases with the inner shear.
                            # An upper enclosure witnesses the minimum, a lower enclosure the maximum.
                            bands.append((at_bulk(2,(ek,em),(grain,hi),K),
                                          at_bulk(2,(ek,em),(grain,lo),K)))
    unit = min(a[0],b[0])
    if (certified_cells and dimension==2 and {a,b}=={(unit,unit),(2*unit,2*unit)}
            and (f if a[0]==unit else 1-f)==Fraction(1,4)):
        from verify_planar_quarter_cells import section
        bands.append(tuple(unit*s for s in section(K/unit)))
    if (certified_cells and dimension == 2 and 2*f == 1 and
            {a,b} == {(unit,unit),(2*unit,2*unit)}):
        from verify_planar_rank_two_cells import section
        bands.append(tuple(unit*s for s in section(K/unit)))
    if (certified_cells and dimension == 2 and 2*f == 1 and
            {a,b} == {(unit,unit),(10*unit,10*unit)}):
        from verify_planar_tenfold_cells import section
        bands.append(tuple(unit*s for s in section(K/unit)))
    if certified_cells and dimension == 2 and 2*f == 1:
        ordered_tenfold = {a, b} == {(unit, unit), (10*unit, 10*unit)}
        if ordered_tenfold or {a, b} == {(10*unit, unit), (unit, 10*unit)}:
            from inward_cell_sections import section as inward_section
            bands.append(tuple(unit*s for s in inward_section(2, ordered_tenfold, K/unit)))
    if (certified_cells and dimension == 2 and 2*f == 1 and
            {a,b} == {(2*unit,unit),(unit,2*unit)}):
        from verify_planar_opposed_cells import section
        bands.append(tuple(unit*s for s in section(K/unit)))
    if (certified_cells and dimension == 3 and 2*f == 1 and
            {a,b} == {(unit,unit),(2*unit,2*unit)}):
        from inward_cell_sections import section as inward_section
        bands.append(tuple(unit*s for s in inward_section(3, True, K/unit)))
    if (certified_cells and dimension == 3 and 2*f == 1 and
            {a,b} == {(unit,unit),(10*unit,10*unit)}):
        from spatial_tenfold_sections import section
        bands.append(tuple(unit*s for s in section(K/unit)))
    if certified_cells and dimension==3 and 2*f==1:
        for contrast in (2,10):
            if {a,b}=={(contrast*unit,unit),(unit,contrast*unit)}:
                from spatial_opposed_sections import section as opposed_section
                bands.append(tuple(unit*s for s in opposed_section(contrast,K/unit)))
        if K not in edge_bulks:
            from spatial_nested_coatings import section as nested_section
            for c in (2, 10):
                opposed = {a,b} == {(c*unit,unit),(unit,c*unit)}
                if opposed or {a,b} == {(unit,unit),(c*unit,c*unit)}:
                    bands.append(tuple(unit*s for s in nested_section(c,opposed,K/unit)))
    if certified_cells and a[1]!=b[1]:
        if dimension == 2:
            from planar_branching_sections import tree_section
            from planar_compensated_sections import section as nested_planar_section
            bands.append(nested_planar_section(a, b, f, K))
            tree_band = tree_section(a, b, f, K)
            if tree_band is not None:
                bands.append(tree_band)
        low_phase, high_phase = sorted((a, b), key=lambda phase:phase[1])
        (_, base_low, axis_high), (_, base_high, axis_low) = composition_matrix_sections(
            dimension, low_phase, high_phase, K)
        common = max(base_low, axis_low), min(base_high, axis_high)
        if common[0] <= common[1]:
            bands.append(common)
        from angular_shear_sections import at_bulk as angular_section
        angular = angular_section(dimension,a,b,f,K)
        if angular:
            bands.append(angular)
    if certified_cells and dimension==3 and 2*f==1 and a[1]!=b[1]:
        lower,higher = sorted((a,b),key=lambda material:material[1])
        k,m = lower
        l,n = higher
        if k==m and abs(l-k)==n-m:
            from planar_translation_vertices import inverse_shift
            from spatial_support_sections import weak_band
            delta = (n-m)/m
            u = (3*inverse_shift(f,k,l,K)/(4*m)-1)/delta
            band = weak_band(1 if l>k else -1,delta,u)
            if band:
                bands.append(tuple(m*v for v in band))
    low, high = min(lo for lo, hi in bands), max(hi for lo, hi in bands)
    if certified_cells and dimension == 3 and 2*f == 1:
        scale = max(a[1], b[1])
        if {a, b} == {(scale/10, scale), (scale, scale/50)}:
            from spatial_nested_coatings import fiftyfold_lower
            trial = fiftyfold_lower(K/scale)
            if trial is not None:
                low = min(low, scale*trial)
        if (scale/10, scale) in (a,b):
            from spatial_nested_coatings import UPPER_PROBE_SHEARS
            other = b if a == (scale/10, scale) else a
            shear = UPPER_PROBE_SHEARS.get(other[1]/scale)
            if other[0] == scale and shear is not None:
                anchor = (3*scale/8, scale*shear)
                for material,other_material in ((a,b),(b,a)):
                    k,m = material
                    l,n = other_material
                    end = (shifted(f,l,k,4*m/3), shifted(f,n,m,shear_shift(3,k,m)))
                    if min(end[0],anchor[0]) <= K <= max(end[0],anchor[0]):
                        high = max(high, at_bulk(3,end,anchor,K), at_bulk(3,anchor,end,K))
    if (spatial_grains or spatial_grain_pairs) and dimension==3 and a[1]!=b[1]:
        from spatial_grain_shear import cone_section
        low,high = cone_section(a,b,f,K,(low,high))
        if spatial_grain_pairs:
            from spatial_grain_pairs import orthotropic_section
            low,high = orthotropic_section(a,b,f,K,(low,high))
    if planar_interior and dimension==2 and a[1]!=b[1]:
        from angular_shear_sections import include_planar_harmonic_section
        from planar_normal_grains import normal_grain_section
        lower,higher = sorted((a,b),key=lambda phase:phase[1])
        high_fraction = f if a==higher else 1-f
        band = include_planar_harmonic_section(lower,higher,high_fraction,K,(low,high))
        low,high = normal_grain_section(lower,higher,1-high_fraction,K,band)
        if 2*f==1:
            scale=lower[1]
            contrast=higher[1]/scale
            ordered=(lower[0],higher[0])==(scale,higher[1])
            opposed=(lower[0],higher[0])==(higher[1],scale)
            if contrast in (2,10) and (ordered or opposed):
                from planar_paired_coatings import section as pair_section
                pair_low,pair_high=pair_section(int(contrast),opposed,K/scale)
                low,high=min(low,scale*pair_low),max(high,scale*pair_high)
    if certified_cells and dimension == 2 and 2*f == 1:
        ordered = {a, b} == {(unit, unit), (2*unit, 2*unit)}
        if ordered or {a, b} == {(unit, 2*unit), (2*unit, unit)}:
            low_unit, high_unit = planar_contact_interval(ordered, K/unit, low/unit, high/unit)
            return unit*low_unit, unit*high_unit
    return low, high


def necessary_interval(dimension, phase1, phase2, fraction1, bulk, *, spatial_tolerance=None):
    """Closed outer shear interval at a rational bulk, or None outside the bulk range."""
    a, b = tuple(map(Fraction, phase1)), tuple(map(Fraction, phase2))
    f, K = Fraction(fraction1), Fraction(bulk)
    if dimension not in (2, 3) or not 0 <= f <= 1 or min(*a, *b) <= 0:
        raise ValueError("Require dimension 2 or 3, positive moduli and fraction in [0,1]")
    if a[0] == b[0] or a[1] == b[1] or f in (0, 1):
        return attainable_interval(dimension, a, b, f, K)
    beta = Fraction(2*(dimension-1), dimension)
    edges = [shifted(f, a[0], b[0], beta*m) for m in (a[1], b[1])]
    if not min(edges) <= K <= max(edges):
        return None
    from planar_translation_vertices import inverse_shift
    x = inverse_shift(f, a[0], b[0], K)
    if dimension == 3:
        from angular_shear_sections import restrict_spatial_shear
        from spatial_shear_comparison import spatial_shear_interval
        low, high = spatial_shear_interval(a, b, f, x)
        matrix,core,h = (a,b,1-f) if a[1]<b[1] else (b,a,f)
        normalized = (3*x/4-matrix[1])/(core[1]-matrix[1])
        low,high = restrict_spatial_shear(matrix,core,h,normalized,low,high)
        low,high = spatial_paired_supports(matrix,core,h,K,low,high)
        if K in edges:
            from spatial_edge_order_bounds import spatial_opposite_shear
            matrix,core,h = (a,b,1-f) if K == edges[0] else (b,a,f)
            m = matrix[1]
            n = core[1]
            cap = 7*(8+h)/72
            edge_low,edge_high = spatial_edge_band(matrix,core,h,cap)
            opposite = spatial_opposite_shear(matrix,core,h)
            if n>m:
                high = min(high,edge_high,opposite)
            else:
                from spatial_cofactor_stress import cofactor_floor
                from spatial_shear_probe import probe_floor
                low = max(low,edge_low,opposite,cofactor_floor(matrix,core,h),
                          probe_floor(matrix[0],m,n,h))
        elif 2*f == 1:
            unit = min(a[1],b[1])
            if {a,b} == {(unit,unit),(2*unit,2*unit)}:
                u = 3*x/(4*unit)
                if u <= 1+Fraction(1,2*10**10):
                    high = min(high,unit*(Fraction(1493,1064)-Fraction(11,10**6)))
                if u >= 2-Fraction(1,10**10):
                    low = max(low,unit*(Fraction(373,263)+Fraction(24,10**6)))
        if spatial_tolerance is not None:
            from spatial_four_tests import four_test_fiber
            left, right = four_test_fiber(a, b, f, K, spatial_tolerance)
            low, high = max(low, Fraction(left[0])), min(high, Fraction(right[1]))
        return low, high
    from planar_translation_vertices import PlanarTranslation
    return tuple(shifted(f, a[1], b[1], s) for s in PlanarTranslation(a, b).shear_shifts(x))


def full_bulk_shears(dimension,phase1,phase2,fraction1,*,certified_cells=True,spatial_tolerance=None):
    """Inner and outer intervals of shears at which the entire sharp bulk range occurs.

    Each returned interval is a pair of Fractions or None for the empty interval.
    A shear attained at both bulk endpoints is attained at every intervening bulk.
    """
    a,b=tuple(map(Fraction,phase1)),tuple(map(Fraction,phase2))
    f=Fraction(fraction1)
    if dimension not in (2,3) or not 0<=f<=1 or min(*a,*b)<=0:
        raise ValueError("Require dimension 2 or 3, positive moduli and fraction in [0,1]")
    beta=Fraction(2*(dimension-1),dimension)
    bulks={shifted(f,a[0],b[0],beta*m) for m in (a[1],b[1])}
    def intersection(bands):
        low=max(a for a,_ in bands)
        high=min(b for _,b in bands)
        return (low,high) if low<=high else None
    inner=[attainable_interval(dimension,a,b,f,k,certified_cells=certified_cells) for k in bulks]
    outer=[necessary_interval(dimension,a,b,f,k,spatial_tolerance=spatial_tolerance) for k in bulks]
    return intersection(inner),intersection(outer)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimension", type=int, choices=(2, 3))
    parser.add_argument("k1")
    parser.add_argument("m1")
    parser.add_argument("k2")
    parser.add_argument("m2")
    parser.add_argument("fraction1")
    parser.add_argument("bulk")
    parser.add_argument("--honeycomb-mesh", type=int, default=0)
    parser.add_argument("--certified-cells", action="store_true",
                        help="include certified graded cells, planar honeycombs and spatial stopping layers")
    parser.add_argument("--compare", action="store_true", help="also print the necessary shear interval")
    parser.add_argument("--spatial-tolerance", type=Fraction,
                        help="include all four spatial translation tests to this physical shear tolerance")
    args = parser.parse_args()
    if args.spatial_tolerance is not None and (args.dimension != 3 or args.spatial_tolerance <= 0):
        parser.error("--spatial-tolerance requires dimension 3 and a positive tolerance")
    result = attainable_interval(args.dimension, (args.k1, args.m1), (args.k2, args.m2),
                                 args.fraction1,args.bulk,honeycomb_mesh=args.honeycomb_mesh,
                                 certified_cells=args.certified_cells)
    if result is None:
        print("The prescribed bulk is outside the sharp bulk range.")
    elif result[0] == result[1]:
        print("Attained shear", result[0])
    else:
        # Round inwards for display. The Python function returns the exact rational pair.
        import math
        from decimal import Decimal
        scale = 10**12
        lo, hi = math.ceil(result[0]*scale), math.floor(result[1]*scale)
        if lo <= hi:
            print("Attained shear interval", Decimal(lo)/scale, "to", Decimal(hi)/scale)
        else:
            print("Attained shear interval", result[0], "to", result[1])
    if (args.compare or args.spatial_tolerance is not None) and result is not None:
        comparison = necessary_interval(args.dimension, (args.k1, args.m1), (args.k2, args.m2),
                                        args.fraction1, args.bulk, spatial_tolerance=args.spatial_tolerance)
        print("Necessary shear interval", comparison[0], "to", comparison[1])
