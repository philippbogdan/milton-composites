"""Section 1 and the abstract: the checkerboard, the laminate of Figure 2, Table 1, the cuts."""
from fractions import Fraction as Fr

import sympy as sp

import laminate as lm
from registry import check, need, TEX


def board_laminate(x):
    """The laminate of Figure 2: stacks with normal e1 holding the fractions phi and 1 - phi of the
    conductor x, layered with normal e2 in equal shares; phi = (3 - sqrt 5)/6."""
    phi = (3 - sp.sqrt(5)) / 6
    e1, e2 = (sp.Integer(1), sp.Integer(0)), (sp.Integer(0), sp.Integer(1))
    stack = lambda fr: lm.Node(e1, fr, lm.Leaf(1), lm.Leaf(0))   # first child: conductor x, share fr
    lam = lm.Laminate(lm.Node(e2, sp.Rational(1, 2), stack(phi), stack(1 - phi)))
    one = [[sp.Integer(1), 0], [0, sp.Integer(1)]]
    Lx = [[sp.Integer(x), 0], [0, sp.Integer(x)]]
    S = lam.layered(one, Lx)
    return [[sp.nsimplify(sp.radsimp(sp.simplify(a))) for a in r] for r in S], lam


@check("I.1", "Table 1 and Figure 2: the rank-two laminate at x = 4 and x = 9, exactly (layering with sqrt 5)",
       rows=[("Sec. 1, Table 1, row x = 4", "laminate 2 along e1, 2 along e2", r"conductors $1$ and $4$ & $2$ & $2$ & $2$ & $2$"),
             ("Sec. 1, Table 1, row x = 9", "laminate 81/29 along e1, 29/9 along e2", r"& $81/29$ & $29/9$"),
             ("Sec. 1, text before Table 1", "phi = (3 - sqrt 5)/6, equal shares, tensor 2I at x = 4", r"\varphi=(3-\sqrt5)/6"),
             ("Sec. 6, proof of Thm thm:one", "a + b = x + 1, ab = x + (x-1)^2/9, conductivities x(a+b)/(2ab), 2ab/(a+b)", r"where $a+b=x+1$ and $ab=x+(x-1)^2/9$"),
             ("Sec. 6, proof of Thm thm:one", "conductivities x(a+b)/(2ab) along e1, 2ab/(a+b) along e2", r"its two conductivities are $x(a+b)/(2ab)$ along $e_1$ and $2ab/(a+b)$ along $e_2$")])
def table_one():
    S4, lam = board_laminate(4)
    need(S4 == [[2, 0], [0, 2]], f"x = 4: {S4}")
    need(sp.simplify(lam.f - sp.Rational(1, 2)) == 0, f"fraction {lam.f}")
    S9, _ = board_laminate(9)
    need(S9 == [[sp.Rational(81, 29), 0], [0, sp.Rational(29, 9)]], f"x = 9: {S9}")
    x = sp.symbols("x", positive=True)
    phi = (3 - sp.sqrt(5)) / 6
    a, b = 1 + phi * (x - 1), 1 + (1 - phi) * (x - 1)                # the two stacks along e2
    need(sp.simplify(a + b - (x + 1)) == 0 and sp.simplify(a * b - (x + (x - 1) ** 2 / 9)) == 0, "a+b, ab")
    for xv, e1v, e2v in ((4, 2, 2), (9, sp.Rational(81, 29), sp.Rational(29, 9))):
        A, B = x + 1, x + (x - 1) ** 2 / 9
        need(sp.simplify((x * A / (2 * B)).subs(x, xv) - e1v) == 0, "e1 formula")
        need(sp.simplify((2 * B / A).subs(x, xv) - e2v) == 0, "e2 formula")
    # the general-x laminate agrees with the two formulas
    for xv in (2, 5, 13):
        S, _ = board_laminate(xv)
        A, B = xv + 1, xv + sp.Rational((xv - 1) ** 2, 9)
        need(S == [[sp.Rational(xv) * A / (2 * B), 0], [0, 2 * B / A]], f"x = {xv}")
    return "x=4: 2I; x=9: diag(81/29, 29/9); formulas hold for x = 2, 5, 13 too"


@check("I.2", "Table 1, checkerboard column: sqrt(x) at x = 4, 9 (the value is cited from Dykhne and Keller)",
       rows=[("Sec. 1, text", "checkerboard sqrt(x) I", r"Its effective conductivity is $\sqrt x\,I$"),
             ("Sec. 1, Table 1, checkerboard columns", "2, 2 and 3, 3", r"conductors $1$ and $9$ & $3$ & $3$")])
def table_board():
    need(sp.sqrt(4) == 2 and sp.sqrt(9) == 3, "sqrt")
    return "sqrt 4 = 2, sqrt 9 = 3 (the formula sqrt(x) I is a cited theorem, not recomputed)"


@check("I.3", "the cuts at 2/5 and 1/5 give the fraction 11/25 printed in the abstract and Section 1",
       rows=[("Abstract", "volume fraction 11/25", r"its effective tensor at volume fraction $11/25$"),
             ("Sec. 1, Results", "cuts at 2/5 of the width and 1/5 of the height", r"$2/5$ of the width and $1/5$ of the height")])
def cuts():
    f = Fr(2, 5) * Fr(4, 5) + Fr(3, 5) * Fr(1, 5)
    need(f == Fr(11, 25), str(f))
    return "2/5*4/5 + 3/5*1/5 = 11/25"


@check("I.4", "cited counts of Cao (16 potentials, 32 columns) and our 2 potentials, 4 columns: printed consistently",
       rows=[("Abstract", "Cao: 16 potentials, R^{2x32}; ours: 2 potentials, R^{2x4}", r"where Cao used $16$ potentials"),
             ("Sec. 1, Results", "Cao: 32 columns and 16 potentials", r"with $32$ columns and $16$ potentials"),
             ("Sec. 4, Cao's theorem", "N >= 16", r"For every $N\ge16$"),
             ("Sec. 5, Cao's theorem", "R^{2x32}", r"quadratic forms $q_0,q_1$ on $\R^{2\times32}$"),
             ("Abstract", "2 coupled potentials (Problems 2 and 1)", r"With $2$ coupled potentials, the least possible number, its effective tensor")])
def cited_counts():
    need(TEX.count(r"\R^{2\times32}") >= 2 and TEX.count(r"$16$ potentials") >= 2, "the cited counts differ between places")
    need(TEX.count(r"\R^{2\times4}") >= 3, "R^{2x4}")
    return "cited, not recomputable; the same in every place printed. Ours: N = 2 (Thm thm:p2), m = 4 (Thm thm:p1)"
