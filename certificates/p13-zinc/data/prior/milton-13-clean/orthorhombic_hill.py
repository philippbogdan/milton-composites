"""The exact Voigt shear and certified horizontal bulk intervals for N plus three equal mixed shears."""

import json
import math
import sys
from fractions import Fraction

import sympy as sp

from energy_bounds import crystal_matrices
from hill_shear_slices import D, ROOT2, TRACE, anisotropy, spatial, traces, trial_energy
from shear_faces import layer, prepare


def common_mixed_shear(c):
    """Find s such that the six spatial outputs of C-s*identity commute."""
    if c[:3, 3:].is_zero_matrix and c[3:, 3:] == c[3, 3]*sp.eye(3):
        return c[3, 3]
    s = sp.Symbol("s")
    pencil = c-s*sp.eye(6)
    cols = [spatial(pencil.col(i)) for i in range(6)]
    divisor = None
    for i, x in enumerate(cols):
        for y in cols[:i]:
            bracket = x*y-y*x
            for row, col in ((0, 1), (1, 2), (2, 0)):
                poly = sp.Poly(bracket[row, col], s, extension=ROOT2)
                if poly.is_zero:
                    continue
                divisor = poly if divisor is None else sp.gcd(divisor, poly)
                if divisor.degree() == 0:
                    return None
    roots = [v for v in sp.solve(divisor.as_expr(), s) if v.is_positive]
    if len(roots) > 1:
        raise ArithmeticError("two different mixed-shear eigenspaces would exceed the five deviators")
    return roots[0] if roots else None


def starting_core(a, d, r, o, sign, pure, sqrt):
    """Sorted signed o has two nonpositive entries. Return the three axial entries and hydro eigenvalue."""
    x, y, _ = [sign*v for v in o]
    p = -sign*(y-x)
    f = (y-x)/(-x)
    eta = (r[0]+o[0]/2)/(o[1]-o[2])
    m = (a+2*d)/3
    diag = [m-p/2+eta*p, m-2*eta*p, m+p/2+eta*p]
    if pure:
        deficit = 0
    else:
        c, tail = m+r[2], diag[0]
        gap = c-tail
        base = c-f*gap
        deficit = tail-(base+sqrt(base*base-4*(1-f)*c*gap))/2
    return [v-deficit for v in diag], a-3*deficit


def cyclic_bulks(diagonal, hydro):
    """Bulk witnesses with common Voigt shear. The weights carry exact rational geometry."""
    q = Fraction
    diagonals = [diagonal[i:]+diagonal[:i] for i in range(3)]
    leaves = [(tuple(q(i == j) for j in range(3)), hydro) for i in range(3)]

    def make(w, i):
        return prepare(w, i, leaves, diagonals, hydro)

    def combine(left, right, f):
        held = next(i for i in range(3) if left[0][i] == right[0][i])
        return layer(left, right, f, held, diagonals, hydro)

    def bulk(node):
        if node[0] != (q(1, 3),)*3:
            raise ArithmeticError("the cyclic weights did not close to the cubic material")
        return node[1]/3

    values = [bulk(make((q(1, 3),)*3, 0))]
    for f in (q(1, 4), q(1, 5)):
        w = (1-2*f, f, f)
        for i in (1, 2):
            base = make(w, i)
            variants = [(w[j:]+w[:j], base[1]) for j in range(3)]
            left = combine(variants[0], variants[1], q(2, 3))
            right = combine(variants[0], variants[2], q(2, 3))
            values.append(bulk(combine(left, right, q(1, 2))))
    w = (q(1, 2), q(1, 3), q(1, 6))
    left = [make(w, i) for i in range(3)]
    right = [make(w[::-1], i) for i in range(3)]
    values.extend(bulk(combine(x, y, q(1, 2))) for x in left for y in right)
    return values


def exact_endpoints(a, d, r, o, sign):
    order = sorted(range(3), key=lambda i: sign*o[i])
    diag, hydro = starting_core(a, d, [r[i] for i in order], [o[i] for i in order],
                                sign, 0 in o, lambda v: sp.sqrt(sp.factor(v)))
    # All hydrostatic entries belong to a single real quadratic field.
    if hydro.is_Rational:
        values = [sp.Rational(v) for v in cyclic_bulks(list(map(Fraction, diag)), Fraction(hydro))]
    else:
        field = sp.QQ.algebraic_field(hydro)
        values = cyclic_bulks([field.from_sympy(v) for v in diag], field.from_sympy(hydro))
        values = [field.to_sympy(v) for v in values]
    return min(values), max(values)


def dyadic_bounds(bits):
    """Interval operations rounded outwards to integer multiples of 2^-bits."""
    scale = 1 << bits

    class Bounds:
        def __init__(self, lo, hi):
            self.lo, self.hi = int(lo), int(hi)

        @classmethod
        def enclose(cls, v):
            if isinstance(v, cls):
                return v
            if isinstance(v, (int, Fraction)) or getattr(v, "is_Rational", False):
                z = Fraction(v)*scale
                return cls(math.floor(z), math.ceil(z))
            # Floating point proposes endpoints. Exact algebraic comparisons certify them.
            z = math.floor(sp.N(v*scale, max(30, bits//3+20)))
            step = 1
            while not (sp.Rational(z-step, scale) <= v <= sp.Rational(z+step, scale)):
                step *= 2
            return cls(z-step, z+step)

        def __add__(self, other):
            v = self.enclose(other)
            return Bounds(self.lo+v.lo, self.hi+v.hi)

        __radd__ = __add__

        def __neg__(self):
            return Bounds(-self.hi, -self.lo)

        def __sub__(self, other):
            return self+(-self.enclose(other))

        def __rsub__(self, other):
            return other+(-self)

        def __mul__(self, other):
            v = self.enclose(other)
            p = [i*j for i in (self.lo, self.hi) for j in (v.lo, v.hi)]
            return Bounds(min(p)//scale, -((-max(p))//scale))

        __rmul__ = __mul__

        def reciprocal(self):
            if self.lo <= 0 <= self.hi:
                raise ZeroDivisionError("refine a bracket containing zero")
            return Bounds(scale**2//self.hi, -((-scale**2)//self.lo))

        def __truediv__(self, other):
            return self*self.enclose(other).reciprocal()

        def __rtruediv__(self, other):
            return self.reciprocal()*other

        def sqrt(self):
            if self.lo < 0:
                raise ValueError("refine the positive core discriminant")
            hi = math.isqrt(self.hi*scale)
            return Bounds(math.isqrt(self.lo*scale), hi+(hi*hi < self.hi*scale))

    return Bounds


def intrinsic_endpoints(a, d, bmat, hmat, sign):
    """Recover the diagonal data by spectral projectors, with certified bulk witnesses."""
    marker = sign*hmat/2
    cp = marker.charpoly()
    eigs = sp.Poly(cp.as_expr(), cp.gen, extension=True).all_roots(radicals=False)
    scalars = [a, d, sp.trace(marker**2)/2, sp.trace(bmat*marker), sp.trace(bmat*marker**2)]
    bits = 72
    while True:
        interval = dyadic_bounds(bits)
        aa, dd, mass, linear, quad = map(interval.enclose, scalars)
        roots = [interval.enclose(v) for v in eigs]
        try:
            o = [sign*v for v in roots]
            r = [w+(quad+v*linear)/(3*v*v-mass) for w, v in zip(o, roots)]
            diagonal, hydro = starting_core(aa, dd, r, o, sign, eigs[1] == 0, interval.sqrt)
            bulks = cyclic_bulks(diagonal, hydro)
        except (ZeroDivisionError, ValueError):
            bits *= 2
            continue
        lo, hi = min(v.hi for v in bulks), max(v.lo for v in bulks)
        if lo < hi:
            return sp.Rational(lo, 1 << bits), sp.Rational(hi, 1 << bits)
        bits *= 2


def cubic_witness(hydro, d, s):
    from cubic_contrast import texture_shear_polynomials
    row = texture_shear_polynomials(hydro, d, s)["100"]
    z, linear, negative = [sp.sympify(row[k]) for k in ("constant", "linear", "quadratic")]
    return sp.factor((linear+sp.sqrt(linear**2-4*negative*z))/(-4*negative))


def aligned_side_witnesses(c, kr, kv):
    """Hydrostatic swaps and two terminal normals at each exact Hill bulk."""
    from rank_one_sides import AXES, layer as physical_layer, swap, terminal_shear
    out = []
    for reuss, bulk in ((True, kr), (False, kv)):
        state = c
        for i, j, f in ((0, 1, sp.S.Half), (1, 2, sp.Rational(2, 3)), (0, 1, sp.S.Half)):
            n = AXES[i]+AXES[j] if reuss else AXES[3-i-j]
            state = physical_layer(state, swap(state, i, j), f, n)
        if state*TRACE != 3*bulk*TRACE:
            raise ArithmeticError("a hydrostatic swap missed the prescribed bulk")
        roots = [terminal_shear(v) for v in (state, swap(state, 0, 2))]
        brackets = [list(map(sp.Rational, row["root_enclosure"])) for row in roots]
        low, high = min(v[1] for v in brackets), max(v[0] for v in brackets)
        if low <= high:
            out.extend(((bulk, low), (bulk, high)))
        else:
            z, linear, negative = map(sp.Rational, roots[0]["shear_polynomial_ascending"])
            out.append((bulk, (linear+sp.sqrt(linear**2-4*negative*z))/(-2*negative)))
    return out


def prescribed_section(c, bulk, hill, a, d, s, high_shear_floor, top):
    from rank_one_sides import interpolate
    kr, kv = hill
    if not kr <= bulk <= kv:
        return {"pair_test": "excluded_by_hill_bulk"}
    upper_on_min = min(cubic_witness(a, d, s), 2*s, 6*d*s/(s+2*d))
    lower_on_max = high_shear_floor
    points = []
    if c[:3, 3:].is_zero_matrix and c[3:, 3:] == s*sp.eye(3):
        points.extend(aligned_side_witnesses(c, kr, kv))
    if top is not None:
        lo, hi = top
        for k in set((lo, hi)):
            points.append((k, (2*d+3*s)/10))
        if lo <= bulk <= hi:
            upper_on_min = min(upper_on_min, cubic_witness(3*bulk, d, s))
            lower_on_max = (2*d+3*s)/10
    for h, u in points:
        if h == bulk:
            upper_on_min, lower_on_max = min(upper_on_min, u), max(lower_on_max, u)
        for k, v in points:
            if min(h, k) < bulk < max(h, k):
                value = interpolate(h, k, u, v, bulk)
                upper_on_min, lower_on_max = min(upper_on_min, value), max(lower_on_max, value)
    out = {"minimum_shear_at_most": str(upper_on_min), "maximum_shear_at_least": str(lower_on_max)}
    if upper_on_min <= lower_on_max:
        out["attained_shear_interval"] = [str(upper_on_min), str(lower_on_max)]
    return out


def evaluate(problem):
    if "normal" in problem:
        normal = sp.Matrix([[sp.Rational(Fraction(v)) for v in row] for row in problem["normal"]])
        if normal.shape != (3, 3):
            raise ValueError("normal must be a 3 by 3 matrix")
        mixed = sp.Rational(Fraction(problem["mixed"]))
        problem = dict(problem, stiffness=sp.diag(normal, mixed*sp.eye(3)).tolist())
    c, s = [sp.Matrix(raw.tolist()) for raw in crystal_matrices(problem)]
    mixed = common_mixed_shear(c)
    if mixed is None:
        return {"equal_mixed_shear_frame_exists": False}
    a, b, f = anisotropy(c)
    d = (5*b-3*mixed)/2
    hydro, marker = traces(f)
    hh = sp.expand(marker.dot(marker))
    invariant = sp.expand(hydro.dot(marker)+3*hh/4)
    hill = (1/TRACE.dot(s*TRACE), a/3)
    diagonal_compliance_trace = sp.trace(D*s)-3/mixed
    high_shear_floor = (4/diagonal_compliance_trace+3*mixed)/10
    result = {"equal_mixed_shear_frame_exists": True, "mixed_shear_eigenvalue": str(mixed),
              "voigt_shear": str(b/2), "voigt_shear_attainable": invariant == 0,
              "hill_bulk_interval": list(map(str, hill)), "voigt_invariant": str(invariant)}
    k = sp.Rational(Fraction(problem["bulk"])) if "bulk" in problem else None
    if invariant != 0:
        if k is not None:
            result["at_bulk"] = prescribed_section(c, k, hill, a, d, mixed, high_shear_floor, None)
        return result
    enclosed = (1/trial_energy(s, hydro, marker, [(0, 1, -3), (1, 0, 4)], hh/24, 0),
                trial_energy(c, hydro, marker, [(1, 0, -2)], hh/24, 0)/9)
    result["enclosure_for_all_bulks_at_voigt_shear"] = [str(sp.factor(v)) for v in enclosed]
    hmat = spatial(marker)
    det = sp.expand(hmat.det())
    if hh == 0:
        low = high = a/3
        result["section_is_singleton"] = True
    elif sp.expand(hh**3/2-27*det**2) == 0:
        gamma = -3*det/(2*hh)
        axial = (a+2*d)/3+gamma
        low = high = sp.factor(a/3-(axial-2*gamma-sp.sqrt(axial*(axial-4*gamma)))/2)
    else:
        sign = 1 if det >= 0 else -1
        if c[:3, 3:].is_zero_matrix and c[3:, 3:] == mixed*sp.eye(3):
            o = [marker[i]/2 for i in range(3)]
            low, high = exact_endpoints(a, d, [hydro[i]+o[i] for i in range(3)], o, sign)
        else:
            low, high = intrinsic_endpoints(a, d, spatial(hydro), hmat, sign)
        if not low < high:
            raise ArithmeticError("the constructed horizontal section must have positive width")
        result["section_is_singleton"] = False
    if not enclosed[0] <= low <= high <= enclosed[1]:
        raise ArithmeticError("the constructed bulks violate the universal trial enclosure")
    result["attained_bulk_interval_at_voigt_shear"] = list(map(str, (low, high)))
    if k is not None:
        result["prescribed_bulk_at_voigt_shear"] = ("attained" if low <= k <= high else
            "excluded" if k < enclosed[0] or k > enclosed[1] else "unresolved_by_these_bounds")
        result["at_bulk"] = prescribed_section(c, k, hill, a, d, mixed, high_shear_floor, (low, high))
    return result


def check_example():
    from cyclic_hill import TURN, voigt_core
    from hill_shear_slices import J
    from rank_one_sides import AXES, layer as physical_layer, rotate
    from sympy.polys.fields import field

    q = sp.Rational
    n = sp.Matrix([[3, -2, 0], [-2, 4, 2], [0, 2, 5]])/4
    result = evaluate({"normal": n.tolist(), "mixed": 2, "bulk": "247/1000"})
    limits = list(map(sp.sympify, result["attained_bulk_interval_at_voigt_shear"]))
    if (result["voigt_shear"] != "4/5" or result["hill_bulk_interval"] != ["7/39", "1/3"]
            or result["enclosure_for_all_bulks_at_voigt_shear"] != ["49/225", "1/4"]
            or limits != [q(269074572712974959, 1104023384350444800), q(118549, 477360)]
            or result["prescribed_bulk_at_voigt_shear"] != "attained"
            or sp.Rational(result["at_bulk"]["minimum_shear_at_most"]) > q(691, 1000)
            or result["at_bulk"]["maximum_shear_at_least"] != "4/5"):
        raise ArithmeticError("incorrect orthorhombic horizontal section")
    for mixed in (q(1, 10000), 10000):
        same = evaluate({"normal": n.tolist(), "mixed": mixed})
        if any(same[k] != result[k] for k in ("attained_bulk_interval_at_voigt_shear",
                                                "enclosure_for_all_bulks_at_voigt_shear")):
            raise ArithmeticError("the normal-block results depend on the mixed modulus")
    spin = sp.Matrix([[ROOT2, -1, 0], [1, ROOT2, 0], [0, 0, sp.sqrt(3)]])/sp.sqrt(3)
    rotated = rotate(sp.diag(n, 2*sp.eye(3)), spin)
    oriented = evaluate({"stiffness": rotated.tolist()})
    left, right = map(sp.Rational, oriented["attained_bulk_interval_at_voigt_shear"])
    if not (limits[0] <= left < right <= limits[1] and
            left-limits[0]+limits[1]-right < q(1, 10**15)):
        raise ArithmeticError("the intrinsic spectral projectors failed in the rotated frame")
    # This rational Kelvin input has an order marker whose eigenvalues have degree six.
    marker = sp.Matrix([1, -1, 0, q(4, 3), q(4, 3), q(2, 3)])
    oblique = 8*sp.eye(6)+TRACE*marker.T+marker*TRACE.T+marker*marker.T
    left, right = map(sp.Rational, evaluate({"stiffness": oblique.tolist()})["attained_bulk_interval_at_voigt_shear"])
    if not q(47, 21) < left < right < q(8, 3):
        raise ArithmeticError("failed to enclose the irreducible oblique core")
    other = evaluate({"normal": (n+sp.diag(1, 0, 0)).tolist(), "mixed": 2})
    if other["voigt_shear_attainable"] or common_mixed_shear(sp.diag(1, 2, 3, 4, 5, 6)) is not None:
        raise ArithmeticError("an excluded input passed the equality test")
    axial = sp.eye(3)+sp.Matrix([[-1, -4, 2], [-4, -1, 2], [2, 2, 2]])/12
    single = evaluate({"normal": axial.tolist(), "mixed": 2})
    if sp.simplify(sp.sympify(single["attained_bulk_interval_at_voigt_shear"][0])-(sp.sqrt(21)-1)/12) != 0:
        raise ArithmeticError("incorrect axial core limit")
    if not evaluate({"normal": sp.diag(1, 2, 3).tolist(), "mixed": 4})["section_is_singleton"]:
        raise ArithmeticError("a zero off-diagonal deviation must give the joint Voigt corner")

    # Test a genuinely quadratic fixed point by the full six-load layer equations.
    o = list(map(sp.Integer, (-2, -1, 3)))
    r = [-v/2+(o[(i+1)%3]-o[(i+2)%3])/5 for i, v in enumerate(o)]
    pure = sp.diag(*[8+v for v in r])
    for i in range(3):
        j, k = (i+1)%3, (i+2)%3
        pure[j, k] = pure[k, j] = o[i]
    diagonal, h = starting_core(sp.Integer(8), sp.Integer(8), r, o, 1, False, sp.sqrt)
    p = o[0]-o[1]
    mean = (h-8)/3
    core = sp.diag(sp.Matrix([[diagonal[0], mean-p, mean], [mean-p, diagonal[1], mean+p],
                              [mean, mean+p, diagonal[2]]]), 2*sp.eye(3))
    physical = sp.diag(pure, 2*sp.eye(3))
    fixed = physical_layer(rotate(core, TURN), physical, (o[0]-o[1])/o[0], AXES[2])
    if not (fixed-core).applyfunc(sp.simplify).is_zero_matrix:
        raise ArithmeticError("the analytic sorted core failed its physical fixed point equation")
    constructed = evaluate({"normal": pure.tolist(), "mixed": 2})
    if constructed["section_is_singleton"]:
        raise ArithmeticError("missing positive width for the irrational core")

    # The sorted, pure core of the main example has fractions with r=-o/2.
    # Full layer solves check both symmetric preparations and their cubic closure.
    pure = sp.diag(n.extract((2, 1, 0), (2, 1, 0)), 2*sp.eye(3))
    diags = [list(pure.diagonal()[:3])]
    diags.extend([diags[0][i:]+diags[0][:i] for i in (1, 2)])
    original = [pure, rotate(pure, TURN), rotate(pure, TURN.T)]
    leaves = [(tuple(q(i == j) for j in range(3)), sp.S.One) for i in range(3)]
    normals = [AXES[i] for i in (1, 0, 2)]
    f = q(1, 4)
    w = (1-2*f, f, f)
    for held in (1, 2):
        i, j = [k for k in range(3) if k != held]
        x = physical_layer(original[held], original[i], 1-w[held], normals[j])
        y = physical_layer(original[held], original[j], 1-w[held], normals[i])
        middle = physical_layer(x, y, w[j]/(1-w[held]), normals[held])
        h = prepare(w, held, leaves, diags, sp.S.One)[1]
        if middle != sum((v*t for v, t in zip(w, original)), sp.zeros(6))+(h-1)*J:
            raise ArithmeticError("a shear-preserving preparation disagrees with the full layer solve")
        densities = [w, w[2:]+w[:2], w[1:]+w[:1]]
        matrices = [middle, rotate(middle, TURN), rotate(middle, TURN.T)]
        def combine(i, j, weights, mats, f):
            held = next(k for k in range(3) if weights[i][k] == weights[j][k])
            return (tuple((1-f)*u+f*v for u, v in zip(weights[i], weights[j])),
                    physical_layer(mats[i], mats[j], f, normals[held]))
        x, y = [combine(0, j, densities, matrices, q(2, 3)) for j in (1, 2)]
        _, cubic = combine(0, 1, [x[0], y[0]], [x[1], y[1]], q(1, 2))
        a, b, _ = anisotropy(cubic)
        if (cubic != rotate(cubic, TURN) or b/2 != q(4, 5) or
                not limits[0] <= a/3 <= limits[1]):
            raise ArithmeticError("closing the four-level preparation missed the certified cubic section")

    # Cross-check the coordinate-free acoustic-core calculation on (245).
    rational = sp.diag(sp.Matrix([[13, -6, 2], [-6, 5, 4], [2, 4, 15]])/11, sp.eye(3))
    _, _, f = anisotropy(rational)
    _, hmarker = traces(f)
    _, rotated_marker = traces(rotate(f, TURN))
    coeff = [rotated_marker[0]-rotated_marker[1], hmarker[1]-hmarker[0]]
    avg, loss, turn, axis = voigt_core(rational, TURN, coeff, AXES[2])
    block = avg-3*loss*J
    if sp.factor(loss) != q(1, 11) or physical_layer(rotate(block, turn), rational, q(1, 2), axis) != block:
        raise ArithmeticError("incorrect coordinate-free acoustic core")

    # Verify the width certificate as a polynomial identity, including the exceptional line.
    algebra, t, u, f = field("t,u,f", sp.QQ)
    diag = [algebra.one, u, t]
    triples = [diag[i:]+diag[:i] for i in range(3)]
    leaves = [(tuple(algebra(int(i == j)) for j in range(3)), algebra.zero) for i in range(3)]
    w = (1-2*f, f, f)
    delta = prepare(w, 1, leaves, triples, algebra.zero)[1]-prepare(w, 2, leaves, triples, algebra.zero)[1]
    pos = 7*t*t-t*u-13*t+u*u-u+7
    poly = t**4+t**3-2*t*t+t+1-t*(t+1)*u+pos*((t-1)**2*(f**3-f*f)-t*f)
    predicted = f*f*(2*f-1)*(3*f-1)*(t-1)**3*poly
    if not delta or (algebra(delta.numer)/predicted).as_expr().free_symbols:
        raise ArithmeticError("the symmetric preparation numerator failed to factor")
    line, v = field("v", sp.QQ)
    diag = [line.one, (1+v)/2, v]
    triples = [diag[i:]+diag[:i] for i in range(3)]
    w = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6))
    leaves = [(tuple(Fraction(i == j) for j in range(3)), line.zero) for i in range(3)]
    diff = prepare(w, 0, leaves, triples, line.zero)[1]-prepare(w, 1, leaves, triples, line.zero)[1]
    if (not diff or (line(diff.numer)/((v-1)**4*(v**3-6*v*v-12*v-1))).as_expr().free_symbols
            or diff.denom.as_expr().subs(v.as_expr(), 1) == 0):
        raise ArithmeticError("the exceptional preparation did not split at fourth order")
    return result


if __name__ == "__main__":
    try:
        output = check_example() if sys.argv[1:] == ["--check-example"] else evaluate(
            json.load(sys.stdin, parse_float=Fraction))
        print(json.dumps(output, indent=2))
    except (ArithmeticError, KeyError, TypeError, ValueError) as error:
        sys.exit(f"Invalid input or arithmetic failure: {error}")
