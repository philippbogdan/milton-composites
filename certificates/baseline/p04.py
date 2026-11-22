"""Exact layer recursion for the three-direction counterexample (SymPy)."""
from sympy import Matrix, Rational as Q, cancel, diff, eye, symbols

z = symbols("z")
phase = {"+": z * eye(3), "-": eye(3)}
rows = [
    ("P1", "+", "-", Q(87, 88), (0, 1, 0)),
    ("P2", "+", "-", Q(134, 135), (-3, 0, 4)),
    ("Q", "P1", "P2", Q(9, 20), (4, 0, 3)),
    ("A", "-", "Q", Q(1, 42), (1, 0, 25)),
    ("P3", "+", "-", Q(88, 89), (0, 1, 0)),
    ("P4", "-", "+", Q(1, 147), (10, 0, 23)),
    ("B", "P3", "P4", Q(21, 32), (23, 0, -10)),
    ("M", "A", "B", Q(3, 7), (-1, 0, 5)),
    ("X9", "M", "-", Q(79, 80), (1, 0, 0)),
]
for name, left, right, p, normal in rows:
    a, b, n = phase[left], phase[right], Matrix(normal)
    jump = (a - b) * n
    denom = n.dot(((1 - p) * a + p * b) * n)
    phase[name] = (p * a + (1 - p) * b
                   - p * (1 - p) * jump * jump.T / cancel(denom)).applyfunc(cancel)
s = cancel(phase["X9"].trace() / 3)
f = s.diff(z).subs(z, 1)
m = (1 - f) / 3
v = s.diff(z, 3).subs(z, 1) / (6 * f) - m ** 2
x = 10 ** 6
a = (s.subs(z, x) - 1) / (f * (x - 1))
denom = v * diff(s, z).subs(z, x) / f
assert f == Q(1123548936049, 1160514432000) and denom > 0
score = ((1 - a) / (x - 1) - m * a) ** 2 / denom
assert Q("0.69196432") < score < Q("0.69196434")
