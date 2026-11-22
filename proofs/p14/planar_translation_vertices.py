"""Exact determinant-vertex evaluation of Fable's four planar translation tests."""

from fractions import Fraction
from itertools import combinations


def determinant(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def intersection(planes):
    rows = [tuple(p[:3]) for p in planes]
    denom = determinant(rows)
    if denom == 0:
        return None
    rhs = [p[3] for p in planes]
    return tuple(determinant([[rhs[i] if j == col else row[j] for j in range(3)]
                              for i, row in enumerate(rows)])/denom for col in range(3))


class DiagonalOrder:
    """All diagonal matrices dominating a two-by-two Loewner intersection."""

    def __init__(self, lowers, uppers):
        lowers = [tuple(map(Fraction, row)) for row in lowers]
        uppers = [tuple(map(Fraction, row)) for row in uppers]
        lower_a, lower_b = map(max, zip(*lowers))
        self.max_a, self.max_b = map(min, zip(*uppers))
        if lower_a > self.max_a or lower_b > self.max_b:
            raise ValueError("Empty diagonal interval")
        planes = [(1, 0, 0, lower_a), (-1, 0, 0, -self.max_a),
                  (0, 1, 0, lower_b), (0, -1, 0, -self.max_b)]
        planes += [(-v, -u, 1, -u*v) for u, v in sorted(set(lowers+uppers))]
        planes = [tuple(map(Fraction, q)) for q in planes]
        vertices = set()
        for triple in combinations(planes, 3):
            point = intersection(triple)
            if point is None:
                continue
            a, b, det = point
            if a*b > det and all(p[0]*a+p[1]*b+p[2]*det >= p[3] for p in planes):
                vertices.add(point)
        self.vertices = tuple(sorted(vertices))

    def lower_bound(self, x):
        x = Fraction(x)
        if x < self.max_a:
            raise ValueError("First diagonal entry fails the separate bound")
        return max([self.max_b]+[(x*b-det)/(x-a) for a, b, det in self.vertices])


class PlanarTranslation:
    """Necessary shear-shift interval at any exact bulk shift, for rational data."""

    def __init__(self, phase1, phase2):
        phases = [tuple(map(Fraction, p)) for p in (phase1, phase2)]
        self.low_m = t = min(m for k, m in phases)
        self.high_m = u = max(m for k, m in phases)
        if any(min(phase) <= 0 for phase in phases):
            raise ValueError("Positive phase bulk and shear required")
        self.first = DiagonalOrder([(0, 0)], [(m, 1/k+1/u) for k, m in phases])
        self.second = DiagonalOrder([(-1/k, -2*m) for k, m in phases],
                                    [(1/m, 2*k*t/(k+2*t)) for k, m in phases])
        self.third = DiagonalOrder([(0, 0)],
                                   [(m, 4*t*(k+t)/(k+2*t)) for k, m in phases])
        self.fourth = DiagonalOrder([(-1/k, -1/(2*m)) for k, m in phases],
                                    [(1/m, 1/k+1/(2*u)) for k, m in phases])

    def shear_shifts(self, bulk_shift):
        x = Fraction(bulk_shift)
        low = max(self.second.lower_bound(1/x)/2, self.third.lower_bound(x)/2-self.low_m)
        inv_high = max(2*self.first.lower_bound(x)-1/self.high_m,
                       2*self.fourth.lower_bound(1/x))
        return low, 1/inv_high


def shifted(f, a, b, t):
    return 1/(f/(a+t)+(1-f)/(b+t))-t


def inverse_shift(f, a, b, effective):
    return f*(1-f)*(a-b)**2/(f*a+(1-f)*b-effective)-(1-f)*a-f*b


if __name__ == "__main__":
    half = Fraction(1, 2)
    for first, second in [((1, 1), (2, 2)), ((2, 1), (1, 2))]:
        pair = PlanarTranslation(first, second)
        for x in (Fraction(1), inverse_shift(half, first[0], second[0], Fraction(99, 70)),
                  Fraction(2)):
            lo, hi = pair.shear_shifts(x)
            print(first, second, "X", x, "shear",
                  shifted(half, first[1], second[1], lo),
                  shifted(half, first[1], second[1], hi))
