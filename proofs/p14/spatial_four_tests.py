"""Exact decision for the four spatial six-field translation tests on scalar means."""

from dataclasses import dataclass
from functools import lru_cache

import sympy as sp

from spatial_translation_certificate import invariant_forms, phase_and_wave
from verify_bounds import Q, scalar_embedding, translation_maps


def mode_energies(test, phase):
    k, m = phase
    first_strain, rest_strain = test in ("U", "E"), test in ("L", "E")
    return sp.Matrix([2*m if first_strain else 1/(2*m),
                      3*k if rest_strain else 1/(3*k),
                      2*m if rest_strain else 1/(2*m)])


@lru_cache(maxsize=1)
def field_maps():
    maps = [translation_maps(*row)[0] for row in sp.eye(3).tolist()]
    scalar = translation_maps(0, 0, 0)[1]
    # The complementary part of the Dev-to-Dev map consists of degrees 1,3,4.
    remainder = (invariant_forms()[-1] - scalar.row(1).T*scalar.row(1)/5
                 - Q(12, 7)*maps[2].T*maps[2])
    return maps, scalar, remainder


def split_coefficients(form):
    """Coefficients of A a^2 + B b^2 + C bc + D c^2, in this order."""
    assert form == form.T and form[0, 1] == form[0, 2] == 0
    return (form[0, 0], form[1, 1], 2*form[1, 2], form[2, 2])


def satisfies(value, strict):
    return bool(value > 0 if strict else value >= 0)


def binary_feasible(inequalities):
    """Feasibility of homogeneous binary quadratics on the real projective line."""
    if all(satisfies(coeff[2], strict) for coeff, strict in inequalities):
        return True  # (b,c)=(0,1)
    variable = sp.Symbol("t")
    polynomials, strictness, signs = [], [], []
    for (b, c, d), strict in inequalities:
        if not (c or d):
            if not satisfies(b, strict):
                return False
            continue
        poly = sp.Poly.from_list([d, c, b] if d else [c, b], variable, domain=sp.QQ)
        polynomials.append(poly)
        strictness.append(strict)
        signs.append(sp.sign(poly.LC())*(-1)**poly.degree())
    if all(v > 0 for v in signs):
        return True
    # Root isolation also gives multiplicities and coincident roots. The root
    # itself and both open intervals must be tested when equalities are allowed.
    for _, zeros in sp.intervals(polynomials):
        if all(not strictness[i] if i in zeros else v > 0 for i, v in enumerate(signs)):
            return True
        for i, multiplicity in zeros.items():
            if multiplicity % 2:
                signs[i] = -signs[i]
        if all(v > 0 for v in signs):
            return True
    return False


def direction_exists(constraints):
    """Eliminate a^2 linearly, then solve univariate quadratics exactly."""
    forms = [(split_coefficients(form), strict) for form, strict in constraints]
    if all(satisfies(row[0], strict) for row, strict in forms):
        return True  # pure single-field direction
    positive = [((1, 0, 0, 0), False)]  # a^2 >= 0
    negative, reduced = [], []
    for row, strict in forms:
        if row[0] > 0:
            positive.append((row, strict))
        elif row[0] < 0:
            negative.append((row, strict))
        else:
            reduced.append((row[1:], strict))
    for lo, strict_lo in positive:
        for hi, strict_hi in negative:
            reduced.append((tuple(lo[0]*v-hi[0]*u for u, v in zip(lo[1:], hi[1:])),
                            strict_lo or strict_hi))
    return binary_feasible(reduced)


@dataclass
class SpatialTest:
    name: str
    offset: sp.Matrix
    admissible: tuple = ()
    axial_slack: sp.Matrix | None = None
    first: sp.Matrix | None = None
    rest: sp.Matrix | None = None

    def mean_diagonal(self, x, y):
        x, y = Q(x), Q(y)
        if x <= 0 or y <= 0:
            raise ValueError("Both modulus shifts must be positive")
        return (self.offset[0, 0] + (x if self.name in ("U", "E") else 1/(9*x)),
                self.offset[1, 1] + (2*y/5 if self.name in ("L", "E") else 1/(10*y)))

    def minors(self, d, e):
        h = self.axial_slack
        return (6*d*h+self.first, 6*e*h+self.rest,
                6*d*e*h+e*self.first+d*self.rest)

    def accepts(self, x, y):
        """All translations in this experiment accept the proposed shifts."""
        d, e = self.mean_diagonal(x, y)
        if d >= 0 and e >= 0:
            return True
        if self.axial_slack is None or (d < 0 and e < 0):
            return False
        h = self.axial_slack
        # At saturation the axial lift vanishes and the base penalty is attained.
        if direction_exists(self.admissible+((-h, False),)):
            return False
        regular = self.admissible+((h, True),)
        return not any(direction_exists(regular+((-minor, True),)) for minor in self.minors(d, e))

    def supports_shear(self, x, y):
        """Certify an accepted point has a translating form tight in shear."""
        if not self.accepts(x, y):
            return False
        d, e = self.mean_diagonal(x, y)
        h = self.axial_slack
        if h is None:
            return e == 0
        if e == 0 and direction_exists(self.admissible+((-h, False),)):
            return True
        a, b, det = self.minors(d, e)
        regular = self.admissible+((h, True),)
        # At an accepted point both minors are nonnegative. A zero second
        # diagonal, or positive first diagonal and zero determinant, has a
        # kernel vector with nonzero shear coordinate.
        return (direction_exists(regular+((-b, False),))
                or direction_exists(regular+((a, True), (-det, False))))


@lru_cache(maxsize=64)
def build_test(test, phase1, phase2):
    """Construct the four wave/phase quadratics for one labelled experiment."""
    if test not in ("U", "L", "E", "S"):
        raise ValueError("Choose U, L, E or S")
    phase1, phase2 = tuple(map(Q, phase1)), tuple(map(Q, phase2))
    if min(*phase1, *phase2) <= 0 or any(a == b for a, b in zip(phase1, phase2)):
        raise ValueError("Require two distinct positive bulk and shear moduli")
    return assemble_test(test, phase1, phase2)


def assemble_test(test, phase1, phase2, sign_at=None):
    """Assemble the translation experiment on a branch of fixed contrast signs.

    For symbolic moduli the caller verifies those signs over its interval.
    """
    difference = mode_energies(test, phase2)-mode_energies(test, phase1)
    signs = difference if sign_at is None else difference.subs(sign_at)
    def reduce(matrix):
        return matrix if sign_at is None else matrix.applyfunc(sp.factor)
    if sum(1 for q in signs if q < 0) >= 2:
        phase1, phase2 = phase2, phase1
        difference, signs = -difference, -signs
    reference, indices = phase_and_wave(test, *phase1)
    other, _ = phase_and_wave(test, *phase2)
    maps, scalar, remainder = field_maps()
    correction = difference[2] if signs[2] < 0 else 0
    wave_energy = (reference+correction*remainder).extract(indices, indices)
    inverse = reduce(wave_energy.inv())
    p = scalar[:, indices]
    base = reduce(reduce(p*inverse*p.T).inv())
    embedding = scalar_embedding()
    offset = reduce(embedding.T*reference*embedding-base)
    assert offset[0, 1] == offset[1, 0] == 0
    if all(q > 0 for q in signs):
        return SpatialTest(test, offset)
    phase_offset = embedding.T*(other-reference)*embedding
    tau = sp.diag(*[-weight/q for weight, q in zip((1, 3, Q(7, 12)), difference)])
    lift = reduce(inverse*p.T*base)
    residual = reduce(inverse-lift*p*inverse)
    axial = sp.diag(-1, -1, 2).reshape(9, 1)
    polar = sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]).reshape(9, 1)
    plane = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]).reshape(9, 1)
    rows = [sp.Matrix.vstack(*[v.T*matrix[:, indices] for matrix in maps])
            for v in (axial, polar, plane)]
    norms = [reduce(r*residual*r.T/v.dot(v)) for r, v in zip(rows, (axial, polar, plane))]
    axial_modes = reduce(rows[0]*lift)
    h = reduce(tau-norms[0])
    admissible = [(tau, True), (tau-norms[1], False), (tau-norms[2], False)]
    for phase_penalty in (base, base+phase_offset):
        admissible.append((reduce(h-axial_modes*phase_penalty.inv()*axial_modes.T/6), False))
    first, rest = [col*col.T for col in (axial_modes.col(0), axial_modes.col(1))]
    return SpatialTest(test, offset, tuple(admissible), h, first, rest)


def four_test_fiber(phase1, phase2, fraction1, bulk, tolerance=Q(1, 10**9)):
    """Bracket each endpoint of the four-test section in the separate modulus box."""
    from finite_staircase_sections import attainable_interval, shear_shift
    from planar_translation_vertices import inverse_shift
    from verify_bounds import shifted_mean

    a, b = tuple(map(Q, phase1)), tuple(map(Q, phase2))
    f, k, tolerance = Q(fraction1), Q(bulk), Q(tolerance)
    if min(*a, *b, tolerance) <= 0 or not 0 <= f <= 1:
        raise ValueError("Require positive moduli and tolerance and fraction in [0,1]")
    if a[0] == b[0] or a[1] == b[1] or f in (0, 1):
        band = attainable_interval(3, a, b, f, k)
        return None if band is None else ((band[0], band[0]), (band[1], band[1]))
    edge = [shifted_mean(a[0], b[0], f, 4*m/3) for m in (a[1], b[1])]
    if not min(edge) <= k <= max(edge):
        return None
    x = inverse_shift(f, a[0], b[0], k)
    floor = shear_shift(3, min(a[0], b[0]), min(a[1], b[1]))
    ceiling = shear_shift(3, max(a[0], b[0]), max(a[1], b[1]))
    def physical(y):
        return shifted_mean(a[1], b[1], f, y)
    bounds = []
    for names, lower in ((("E", "L"), True), (("U", "S"), False)):
        tests = [build_test(test, a, b) for test in names]
        def accepted(y):
            return all(test.accepts(x, y) for test in tests)
        lo, hi = floor, ceiling
        end = lo if lower else hi
        if accepted(end):
            bounds.append((physical(end), physical(end)))
            continue
        while physical(hi)-physical(lo) > tolerance:
            middle = (lo+hi)/2
            if accepted(middle) == lower:
                hi = middle
            else:
                lo = middle
        bounds.append((physical(lo), physical(hi)))
    return tuple(bounds)


def critical_polynomials(test, fixed_shift, *, bulk_axis=False):
    """Degree-at-most-two polynomials for the variable diagonal of the mean test."""
    t, e = sp.symbols("t e")
    roots = {sp.Poly(e, e, domain=sp.QQ)}
    if test.axial_slack is None:
        return roots
    if bulk_axis:
        d = test.mean_diagonal(1, fixed_shift)[1]
        first, rest = test.rest, test.first
    else:
        d = test.mean_diagonal(fixed_shift, 1)[0]
        first, rest = test.first, test.rest

    def chart(matrix):
        a, b, c, v = split_coefficients(matrix)
        return a, sp.Poly.from_list([v, c, b], t, domain=sp.QQ)

    def add(expr):
        poly = sp.Poly(expr, e, domain=sp.QQ)
        if poly.degree() > 0:
            assert poly.degree() <= 2
            roots.add(poly.monic())

    def resultant_at(cut, u, v):
        # Product of u(t)*e+v(t) over the roots of the monic cut polynomial.
        cut = cut.monic()
        u, v = u.rem(cut), v.rem(cut)
        m = u.nth(0)*e+v.nth(0)
        if cut.degree() == 1:
            add(m)
        else:
            slope = u.nth(1)*e+v.nth(1)
            add(m*m-cut.nth(1)*m*slope+cut.nth(0)*slope*slope)

    h = test.axial_slack
    geometry = [chart(form) for form, _ in test.admissible]
    geometry += [chart(h), (sp.S.One, sp.Poly(0, t, domain=sp.QQ))]
    for uform, vform in ((6*h, rest), (6*d*h+first, d*rest)):
        ua, uq = chart(uform)
        va, vq = chart(vform)
        add(ua*e+va)  # the pure a direction and unbounded s
        for a, q in geometry:
            if not a:
                continue
            # End of an allowed interval of s=a^2 at fixed t. Its value
            # -q(t)/a does not depend on the variable diagonal e.
            u, v = uq-q*(ua/a), vq-q*(va/a)
            if u.is_zero:
                continue
            # Keep the actual b=0 chart before removal of a common root.
            add(u.nth(2)*e+v.nth(2))
            common = u.gcd(v)
            u, v = u.exquo(common), v.exquo(common)
            add(u.LC()*e+v.nth(u.degree()))
            ends = [p-q*(b/a) for b, p in geometry]
            ends += [common, v.diff()*u-v*u.diff()]
            for cut in ends:
                if cut.degree() > 0:
                    resultant_at(cut, u, v)
    return roots


def exact_four_test_fiber(phase1, phase2, fraction1, bulk):
    """Exact rational or real quadratic endpoints for arbitrary rational phase data."""
    from planar_translation_vertices import inverse_shift
    from verify_bounds import shifted_mean

    a, b = tuple(map(Q, phase1)), tuple(map(Q, phase2))
    f, k = Q(fraction1), Q(bulk)
    tolerance = min(a[1], b[1])/10**8
    brackets = four_test_fiber(a, b, f, k, tolerance)
    if brackets is None:
        return None
    if all(lo == hi for lo, hi in brackets):
        return tuple(lo for lo, hi in brackets)
    x = inverse_shift(f, a[0], b[0], k)
    candidates = []
    for names, (lo, hi) in zip((("E", "L"), ("U", "S")), brackets):
        values = set()
        if lo == hi:
            values.add(lo)
        else:
            yl, yr = [inverse_shift(f, a[1], b[1], s) for s in (lo, hi)]
            for name in names:
                test = build_test(name, a, b)
                left, right = sorted(test.mean_diagonal(x, y)[1] for y in (yl, yr))
                for poly in critical_polynomials(test, x):
                    if not poly.count_roots(left, right):
                        continue
                    for root in poly.real_roots():
                        if left <= root <= right:
                            z = root-test.offset[1, 1]
                            y = 5*z/2 if name in ("E", "L") else 1/(10*z)
                            values.add(sp.radsimp(shifted_mean(a[1], b[1], f, y)).expand())
        if not values:
            raise ArithmeticError("The exact endpoint must be a projected critical value")
        candidates.append(values)
    # Distinct real algebraic candidates have positive separation. Rational
    # membership queries distinguish them without substituting radicals in a sign test.
    while any(len(values) > 1 for values in candidates):
        tolerance /= 10**4
        brackets = four_test_fiber(a, b, f, k, tolerance)
        candidates = [{v for v in values if lo <= v <= hi}
                      for values, (lo, hi) in zip(candidates, brackets)]
    return tuple(values.pop() for values in candidates)


def verify_examples():
    from planar_translation_vertices import inverse_shift
    from spatial_shear_comparison import three_point
    from verify_envelope import shear_envelope

    data = [
        ((2, 1), (1, 2), "1/2", "84/59", (("L", "9259/6589"), ("U", "25163/17769"))),
        ((1, "11/10"), (3, 1), "2/5", "19/10",
         (("E", "353195/339979"), ("S", "157238489/151351685"))),
        (("7/10", "11/10"), (1, 1), "1/2", "21/25",
         (("E", "3359933/3203773"), ("S", "3468483407/3307235195"))),
        (("7/10", "11/10"), (1, 1), "1/2", "773/920",
         (("L", "5327783/5080165"), ("S", "2023381502/1929320045"))),
        (("3/4", "11/10"), (1, 1), "1/2", "309/356",
         (("E", "1591423/1517453"), ("U", "1570450739/1497436090"))),
    ]
    maps, scalar, remainder = field_maps()
    embedding = scalar_embedding()
    for phase1, phase2, f, k, endpoints in data:
        a, b, f = tuple(map(Q, phase1)), tuple(map(Q, phase2)), Q(f)
        x = inverse_shift(f, a[0], b[0], Q(k))
        for name in ("U", "L", "E", "S"):
            difference = phase_and_wave(name, *b)[0]-phase_and_wave(name, *a)[0]
            modes = mode_energies(name, b)-mode_energies(name, a)
            parts = scalar.T*(embedding.T*difference*embedding)*scalar+modes[2]*remainder
            for mode, matrix, norm in zip(modes, maps, (1, 3, Q(7, 12))):
                parts += mode*matrix.T*matrix/norm
            assert parts == difference
        for active, shear in endpoints:
            y = inverse_shift(f, a[1], b[1], Q(shear))
            tests = [build_test(name, a, b) for name in ("U", "L", "E", "S")]
            assert all(test.accepts(x, y) for test in tests)
            assert [test.name for test in tests if test.supports_shear(x, y)] == [active]
            outside = y+(-1 if active in ("E", "L") else 1)*Q(1, 10**8)
            assert [test.name for test in tests if not test.accepts(x, outside)] == [active]
        print("Exact four-test endpoints at bulk", k, "are", *(s for _, s in endpoints))
    for x in map(Q, ("4/3", "16/9", "2", "8/3")):
        for name, y in zip(("L", "U"), shear_envelope(x)):
            test = build_test(name, (2, 2), (1, 1))
            assert test.accepts(x, y)
            assert not test.accepts(x, y+(1 if name == "U" else -1)*Q(1, 10**12))
    # One isolated projective root, a double root excluded by a strict sign,
    # and a solution possible only on the missing (0,1) chart.
    assert binary_feasible([((2, 0, -1), False), ((-2, 0, 1), False)])
    assert not binary_feasible([((0, 0, -1), False), ((0, 0, 1), True)])
    assert binary_feasible([((-1, 0, 0), False), ((0, 0, 1), True)])
    for phase1, phase2, shifts in [
        ((1, 1), (2, 2), ("223/206", "67/43")),
        ((2, 1), (1, 2), ("167/124", "19/13")),
        ((3, 1), (1, "11/10"), ("265/218", "1261/1264")),
    ]:
        a, b = tuple(map(Q, phase1)), tuple(map(Q, phase2))
        for i, y in enumerate(map(Q, shifts)):
            x = 4*(a, b)[i][1]/3
            assert three_point(*a, *b, x)[1-i] == y
            assert all(build_test(name, a, b).accepts(x, y) for name in ("U", "L", "E", "S"))
    lo, hi = exact_four_test_fiber((1, 7), (100, 8), "1/2", 10)
    assert lo == Q(6108420268, 816305921)
    assert hi == (7452351526549931968-3253582021536*sp.sqrt(117231))/995663319454248999


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="*", help="k1 m1 k2 m2 fraction1 bulk")
    parser.add_argument("--tolerance", type=Q, default=Q(1, 10**9))
    parser.add_argument("--exact", action="store_true", help="return exact algebraic endpoints")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        if not __debug__:
            raise RuntimeError("Run with assertions enabled")
        verify_examples()
    elif len(args.data) == 6:
        a, b = args.data[:2], args.data[2:4]
        if args.exact:
            result = exact_four_test_fiber(a, b, *args.data[4:])
            if result is None:
                print("The prescribed bulk is outside the sharp bulk interval.")
            else:
                print("Exact four-test shear interval", result[0], "to", result[1])
            raise SystemExit(0)
        result = four_test_fiber(a, b, *args.data[4:], tolerance=args.tolerance)
        if result is None:
            print("The prescribed bulk is outside the sharp bulk interval.")
        else:
            for label, (lo, hi) in zip(("lower", "upper"), result):
                print(f"Four-test {label} endpoint lies in [{lo}, {hi}]")
    else:
        parser.error("Supply six phase and bulk data, or use --check")
