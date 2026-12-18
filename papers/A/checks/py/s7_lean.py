"""Section 7: the Lean statements printed in the paper, read from paper.tex, against the paper's own
definitions, and against the Lean statement files they are printed from."""
import glob
import os
import re

import sympy as sp

from registry import check, need, TEX, CHECKS_DIR, LEAN
from fractions import Fraction as Fr

from s4_p2 import pair, loads
from s5_p1 import wells_sym

UNICODE = ((r"\(\forall\sp{f}\)", "∀ᶠ"), (r"\(\in\)", "∈"), (r"\textquotesingle\textquotesingle{}", "''"), (r"\(\mathbb{R}\)", "ℝ"), (r"\(\mathbb{N}\)", "ℕ"), (r"f\(\sb{0}\)", "f₀"), (r"\(\to\sb{l}\)", "→ₗ"),
           (r"\(\to\)", "→"), (r"\(\land\)", "∧"), (r"\(\notin\)", "∉"), (r"\(\exists\)", "∃"), (r"\(\le\)", "≤"),
           (r"\(\forall\)", "∀"), (r"\(\theta\)", "θ"), (r"\(\bullet\)", "•"), (r"\(\sum\)", "∑"), (r"\(\ne\)", "≠"),
           (r"\(\times\)", "×"), (r"\{", "{"), (r"\}", "}"))
ASCII = {"ℝ": "R", "ℕ": "N", "f₀": "f0", "→": "->", "∃": "exists", "≤": "<="}


def lean_lines():
    """The printed Lean code of Section 7, LaTeX removed, without the file headings."""
    m = re.search(r"\\begin\{alltt\}(.*?)\\end\{alltt\}", TEX, re.S)
    need(m is not None, "no alltt block in paper.tex")
    s = m.group(1)
    for a, b in UNICODE:
        s = s.replace(a, b)
    return [l for l in s.splitlines() if l.strip() and not l.lstrip().startswith(("\\textrm", "\\vspace"))]


def lean_def(lines, head):
    """The body of the definition whose first line starts with head: the indented lines after it."""
    i = next(k for k, l in enumerate(lines) if l.startswith(head))
    body = [lines[i].split(":=", 1)[1]]
    for l in lines[i + 1:]:
        if not l.startswith(" "):
            break
        body.append(l)
    return " ".join(" ".join(body).split())


def to_ascii(s):
    for a, b in ASCII.items():
        s = s.replace(a, b)
    return s


def lean_expr(text, F=None):
    """A Lean arithmetic expression as sympy: F i j -> F[i][j], ^ -> **."""
    text = re.sub(r"F (\d) (\d)", r"F\1\2", to_ascii(text)).replace("^", "**")
    names = {n: sp.Symbol(n) for n in ("t", "M", "f0", "p")}
    if F is not None:
        names.update({f"F{i}{j}": F[i][j] for i in range(2) for j in range(2)})
    return sp.sympify(text, locals=names)


@check("L.1", "Section 7: the Lean constants t = 1/10^8 and f0 = 11/25 are the paper's t and f0, and P2.Answer asks M >= 1",
       rows=[("Sec. 7, Planar.lean", "def t := 1/10^8, def f0 := 11/25", r"def t : \(\mathbb{R}\) := 1 / 10^8"),
             ("Sec. 7, P2.lean", "exists M, 1 <= M", r"\(\exists\) M : \(\mathbb{R}\), 1 \(\le\) M"),
             ("Sec. 7, What they cover", "P2.Answer: N = 2, t = 1e-8, some M >= 1; M = 1e20, 5e-31, convex combinations, N > 2 not formal", r"is Theorem~\ref{thm:p2} for $N=2$ with $t=10^{-8}$ and some $M\ge1$")])
def lean_constants():
    L = lean_lines()
    t = lean_expr(lean_def(L, "def t "))
    f0 = lean_expr(lean_def(L, "def f₀ "))
    need(t == sp.Rational(1, 10 ** 8) and f0 == sp.Rational(11, 25), f"t = {t}, f0 = {f0}")
    need(any("∃ M : ℝ, 1 ≤ M" in l for l in L), "P2.Answer asks M >= 1")
    return "t = 1e-8 as in Thms thm:p2, thm:p1; f0 = 11/25; M >= 1 as in Lemmas lem:exp, lem:test"


@check("L.2", "Section 7: the Lean phase (with F j i = d_i u_j) is the pair (eq:pair) at the Lean t",
       rows=[("Sec. 7, def phase", "(F 0 0)^2 + M (F 0 1)^2 + M (F 1 0)^2 + (F 1 1)^2 + (if b then 2t F 0 0 F 1 1)", r"(if b then 2 * t * F 0 0 * F 1 1 else 0)")])
def lean_phase():
    body = lean_def(lean_lines(), "def phase ")
    m = re.match(r"(.*) \+ \(if b then (.*) else 0\)$", body)
    need(m is not None, f"cannot read {body}")
    F = [[sp.Symbol(f"F{j}{i}") for i in range(2)] for j in range(2)]       # F j i = d_i u_j (0-based)
    E = sp.Matrix([F[0][0], F[0][1], F[1][0], F[1][1]])                       # (d1u1, d2u1, d1u2, d2u2)
    M, t = sp.symbols("M t")
    for b in (0, 1):
        lean = lean_expr(m.group(1), F) + b * lean_expr(m.group(2), F)
        paper = (E.T * sp.Matrix(pair(M, t)[b]) * E)[0]
        need(sp.expand(lean - paper) == 0, f"b = {b}: {lean} vs {paper}")
    return "phase M false = E.L0 E, phase M true = E.L1 E (symbolic in M, t)"


@check("L.3", "Section 7: the Lean matrix mean is F-bar, and wells = min(W0, W1) with the offset k on W1",
       rows=[("Sec. 7, def mean", "let p := (1 - t f0)/2; ![![1/2 - 69t/100, 0], ![0, 1/2 - 7t/300], ![0, p], ![p, 0]]", r"![![1/2 - 69*t/100, 0], ![0, 1/2 - 7*t/300], ![0, p], ![p, 0]]"),
             ("Sec. 7, def wells", "min (L false F) (L true F + k)", r"min (L false F) (L true F + k)")])
def lean_mean():
    L = lean_lines()
    body = lean_def(L, "def mean ")
    m = re.match(r"let p := (.*?) (!\[.*\])$", body)
    need(m is not None, f"cannot read {body}")
    p = lean_expr(m.group(1))
    cols = [[lean_expr(x) for x in c.split(",")] for c in re.findall(r"!\[([^\[\]]*)\]", m.group(2))]
    need(len(cols) == 4 and all(len(c) == 2 for c in cols), f"{cols}")
    t, f0 = sp.symbols("t f0")
    cols = [[x.subs(sp.Symbol("p"), p).subs(f0, sp.Rational(11, 25)) for x in c] for c in cols]
    Fbar = sp.Matrix([[cols[j][i] for j in range(4)] for i in range(2)])      # column j of X 2 4 is (d1 u_j, d2 u_j)
    pi_ = sp.Rational(1, 2) * (1 - sp.Rational(11, 25) * t)
    paper = sp.Matrix([[sp.Rational(1, 2) - sp.Rational(69, 100) * t, 0, 0, pi_], [0, sp.Rational(1, 2) - sp.Rational(7, 300) * t, pi_, 0]])
    need(sp.simplify(Fbar - paper) == sp.zeros(2, 4), f"{Fbar}")
    need(lean_def(L, "def wells ") == "min (L false F) (L true F + k)", "wells")
    W, _, _, _, k = wells_sym()
    need(sp.diff(W[1], k) == 1 and sp.diff(W[0], k) == 0, "offset on W1")
    return "mean = F-bar of Thm thm:p1 (symbolic in t); the offset k sits on the well of label true, as on W_1"


@check("L.4", "Section 7: every printed Lean line occurs verbatim in the Lean statement files, and each printed definition is there",
       rows=[("Sec. 7, text", "the definitions and statements are printed line for line from seven files", r"The definitions and statements below are printed line for line from seven files")])
def lean_verbatim():
    root = LEAN
    files = sorted(glob.glob(os.path.join(root, "Milton", "Targets", "*.lean")) + glob.glob(os.path.join(root, "Milton", "Defs", "*.lean"))
                   + [os.path.join(root, "Milton", "Further", n) for n in ("FreeFraction.lean", "Homogeneous.lean")])
    need(files, f"no Lean files under {root}")
    src = set()
    for fn in files:
        with open(fn, encoding="utf-8") as fh:
            src |= {l.rstrip() for l in fh.read().splitlines()}
    # a printed theorem statement ends where the file goes on with " := by"
    missing = [l for l in lean_lines() if l.rstrip() not in src and l.rstrip() + " := by" not in src]
    need(not missing, f"{len(missing)} printed lines not in the Lean statement files, first: {missing[:3]}")
    return f"{len(lean_lines())} printed lines, all found in {len(files)} files"


def anc_text(name):
    with open(os.path.join(LEAN, "Milton", "Defs", name), encoding="utf-8") as fh:
        return fh.read()


@check("L.5", "Section 7, the commentary against Transport.lean and TransportCell.lean: names defined there, square, its label, cellPower, trees",
       rows=[("Sec. 7, after the Lean code", "the names not defined above are defined in Transport.lean and TransportCell.lean", r"The names that are not defined above are defined in \texttt{Transport.lean} and \texttt{TransportCell.lean}"),
             ("Sec. 7, after the Lean code", "cellPower: closure of the span of nu cos(2 pi nu.x), nu sin(2 pi nu.x), nu in Z^2", r"$\nu\cos(2\pi\nu\cdot x)$, $\nu\sin(2\pi\nu\cdot x)$, $\nu\in\Z^2$"),
             ("Sec. 7, after the Lean code", "square = {chi_sq = 1}, carrying the label true", r"\texttt{square} is the set $\{\chi_\sq=1\}$, which carries the label \texttt{true}"),
             ("Sec. 7, after the Lean code", "in treeLaw and P2.Answer the bound t is a tree", r"the bound variable \texttt{t} is a tree, not the constant \texttt{t}")])
def lean_commentary():
    tp, tc = anc_text("Transport.lean"), anc_text("TransportCell.lean")
    both = tp + tc
    defined_above = {"t", "f₀", "phase", "dot", "PD", "Test", "cellLaw", "treeLaw", "Answer", "mean", "wells", "RankOneConvex", "RW", "QW"}
    used = {"X", "Tree", "Valid", "frac", "treePower", "cellPower", "square", "Compatible", "meanEnergy", "rankOne"}
    printed = "\n".join(lean_lines())
    for name in used:
        need(re.search(r"\b" + name + r"\b", printed), f"{name} not used in the printed code")
        need(re.search(r"^\s*(def|abbrev|inductive|structure)\s+" + name + r"\b", both, re.M), f"{name} not defined in Transport*.lean")
        need(name not in defined_above, name)
    # square: exactly one of x0 < 2/5, x1 < 1/5, i.e. xi1 + xi2 - 2 xi1 xi2 = 1; area 11/25
    sq = re.search(r"def square : Set \(T 2\) :=\s*\{x \| \(\(AddCircle\.equivIco \(1 : ℝ\) 0 \(x 0\)\)\.val < (\S+)\) ≠\s*\(\(AddCircle\.equivIco \(1 : ℝ\) 0 \(x 1\)\)\.val < (\S+)\)\}", tc)
    need(sq is not None, "square not read")
    need((sq.group(1), sq.group(2)) == ("2/5", "1/5"), str(sq.groups()))
    need(all((a != b) == (a + b - 2 * a * b == 1) for a in (0, 1) for b in (0, 1)), "xor")
    # the set s carries the label true in energy, and the paper's phase 1 is L_1 = phase M true
    need("L (if x ∈ s then true else false)" in tc, "label of square")
    # the closure of the span of k_i mode(k, b), k in Z^d, b selecting cos or sin
    need("v = fun i => (k i : ℝ) • mode k b" in tc and "(k : Fin d → ℤ)" in tc and "UnitAddTorus.mFourier k" in tc, "cellPower fields")
    # trees: children F + (1 - theta) n x a and F - theta n x a, frac the weighted label, rankOne n a = n_i a_j
    need("l.Compatible (F + (1 - θ) • rankOne n a)" in tp and "r.Compatible (F - θ • rankOne n a)" in tp, "Compatible")
    need("node _ θ l r => θ * l.frac + (1 - θ) * r.frac" in tp and "fun j i => n i * a j" in tp, "frac, rankOne")
    need("(∑ i, n i ^ 2) = 1 ∧ 0 < θ ∧ θ < 1" in tp, "Valid: unit normals, shares in (0, 1)")
    # the bound t in treeLaw and P2.Answer is a tree
    need(any(l.startswith("def treeLaw (t : Transport.Tree 2)") for l in lean_lines()), "treeLaw")
    need(any("∃ t : Transport.Tree 2" in l for l in lean_lines()), "P2.Answer")
    return f"{len(used)} names defined in Transport*.lean; square = xor of the cuts at 2/5, 1/5 (chi_sq), label true; trees and fields as described"


def repo_text(*parts):
    with open(os.path.join(LEAN, "Milton", *parts), encoding="utf-8") as fh:
        return fh.read()


@check("L.6", "Section 7, the two further theorems: u, v, k, law, marked, probe, score, h, shift and H are the paper's objects; the competitors carry no condition on the fraction; both statements are for all large M with 3/10^31",
       rows=[("Sec. 7, after the Lean code", "u, v, k of (eq:loads), (eq:Psi), and law M i = q_i with M free", r"\texttt{law M i} is the quadratic part $q_i$ of the well $W_i$ of Theorem~\ref{thm:p1} with $M$ free"),
             ("Sec. 7, after the Lean code", "marked M = (L~0, L~1), probe = e2, score M = S, competitors M = the laminates of every fraction", r"\texttt{marked M} is the pair $\tilde L_0,\tilde L_1$, \texttt{probe} is $e_2$ and \texttt{score M} is $S$"),
             ("Sec. 7, after the Lean code", "H M = (Q0, Q1), W M = W_h, mean+shift = F_*", r"\texttt{H M} is the pair $Q_0,Q_1$ of the explicit pair of Section~\ref{sec:p1}, \texttt{W M} is $W_h$ and \texttt{mean+shift} is $F_*$"),
             ("Sec. 7, What they cover", "free_fraction: every sufficiently large M, margin 3e-31 in S, closed convex hull, all fractions", r"the test $S$ is smaller at the cell by at least $3\cdot10^{-31}$ than at every point of the closed convex hull of the laminates of all fractions"),
             ("Sec. 7, What they cover", "homogeneous_gap: every sufficiently large M, RW_h(F_*) - QW_h(F_*) > 3e-31", r"for every sufficiently large $M$, with $RW_h(F_*)-QW_h(F_*)>3\cdot10^{-31}$"),
             ("Sec. 4.3, after Thm 5'", "Lean: free_fraction, large M, margin at least 3e-31", r"with a margin of at least $3\cdot10^{-31}$ in the test $S$ of the proof in place of the distance"),
             ("Sec. 5, An explicit pair", "Lean: homogeneous_gap, large M, gap above 3e-31", r"with every sufficiently large $M$ in place of $M=10^{20}$, and with $RW_h(F_*)-QW_h(F_*)>3\cdot10^{-31}$ in place of $4.8\cdot10^{-31}$")])
def lean_further():
    data, wl = repo_text("P2", "Data.lean"), repo_text("P1", "Wells.lean")
    ff, hm = repo_text("Further", "FreeFraction.lean"), repo_text("Further", "Homogeneous.lean")
    T = Fr(1, 10 ** 8)
    # u, v, k: Data.lean against (eq:loads), (eq:Psi). active x y has F00 = x and F11 = y, the entries d1u1 and d2u2.
    for line in ("def a : ℝ := 1/2 - 69*t/100", "def b : ℝ := 1/2 - 7*t/300", "def active (x y : ℝ) : X 2 2 := ![![x, 0], ![0, y]]",
                 "def u : X 2 2 := active a b", "def v : X 2 2 := active (1/2) (-1/2)", "def k : ℝ := 9*t^3/2500 - 2*t*(a*b + 1/4)"):
        need(line in data, f"Data.lean: {line}")
    uh, vh, O, k, c0 = loads(T)
    a_, b_ = Fr(1, 2) - 69 * T / 100, Fr(1, 2) - 7 * T / 300
    need([a_, b_] == uh and [Fr(1, 2), Fr(-1, 2)] == vh, "u, v")
    need(9 * T ** 3 / 2500 - 2 * T * (a_ * b_ + Fr(1, 4)) == k, "k")
    # law M i F = phase M i (fst F) + dual M i (snd F) is the quadratic part of W_i (Lean F j i = paper F_(i+1)(j+1))
    for line in ("def fst (F : X 2 4) : X 2 2 := fun j => F (![0, 1] j)", "def snd (F : X 2 4) : X 2 2 := fun j => F (![2, 3] j)",
                 "def tau (i : Bool) : ℝ := if i then t else 0", "  ((Y 0 0)^2 + (Y 1 1)^2) / M +",
                 "    ((Y 0 1)^2 + (Y 1 0)^2 + 2 * tau i * Y 0 1 * Y 1 0) / (1 - tau i ^ 2)", "  phase M i (fst F) + dual M i (snd F)"):
        need(line in wl, f"Wells.lean: {line}")
    Wp, Fs, M, t, kk = wells_sym()
    L = lambda j, i: Fs[i, j]                                   # Lean F j i
    for lab in (0, 1):
        tau = lab * t
        phase = L(0, 0) ** 2 + M * L(0, 1) ** 2 + M * L(1, 0) ** 2 + L(1, 1) ** 2 + lab * 2 * t * L(0, 0) * L(1, 1)
        dual = (L(2, 0) ** 2 + L(3, 1) ** 2) / M + (L(2, 1) ** 2 + L(3, 0) ** 2 + 2 * tau * L(2, 1) * L(3, 0)) / (1 - tau ** 2)
        need(sp.simplify(phase + dual - (Wp[lab] - lab * kk)) == 0, f"law, label {lab}")
    # marked, probe, score, competitors
    need("def marked (M : ℝ) (i : Bool) : X 2 2 → ℝ :=\n  phase (M + if i then 1 else 0) i" in ff, "marked")
    E = sp.Matrix(sp.symbols("E1:5"))                           # (d1u1, d2u1, d1u2, d2u2) = (F00, F01, F10, F11)
    L1 = sp.Matrix(pair(M, t)[1])
    marked1 = E[0] ** 2 + (M + 1) * E[1] ** 2 + (M + 1) * E[2] ** 2 + E[3] ** 2 + 2 * t * E[0] * E[3]
    need(sp.expand(marked1 - (E.T * (L1 + sp.diag(0, 1, 1, 0)) * E)[0]) == 0, "marked M true = L1 + e2 e2^T + e3 e3^T")
    need("def probe : X 2 2 := ![![0, 1], ![0, 0]]" in ff, "probe = e2: F01 = d2u1 = 1")
    need("def score (M : ℝ) (P : Power) : ℝ := P u - P v + k * (P probe - M)" in ff, "score = S")
    need("  {P | ∃ T : Tree 2, T.Valid ∧ P = treePower T (marked M)}" in ff, "competitors: every valid tree, no fraction")
    # h, shift, H
    need("def h : ℝ := 1/10^34" in hm and "def shift : Mat := ![![0,10^34], ![0,0], ![0,0], ![0,0]]" in hm, "h, shift = e/h at F 0 1 = F21")
    need("private def corr (i : Bool) : ℝ := if i then 0 else (-k) * h^2" in hm, "corr: c h^2 on the well of label false")
    need("def H (M : ℝ) (i : Bool) (F : Mat) := law M i F + corr i * (F 0 1)^2" in hm and "def W (M : ℝ) := wells (H M) 0" in hm, "H, W")
    for src, name in ((ff, "free_fraction"), (hm, "homogeneous_gap")):
        stmt = src[src.index(f"theorem {name} :"):]
        stmt = stmt[:stmt.index(":= by")]
        need("∀ᶠ M : ℝ in atTop" in stmt and "3/10^31" in stmt, name)
    need("score M (cellPower square (marked M)) + 3/10^31 ≤ score M P" in ff, "free_fraction: at least 3e-31")
    need("QW (W M) (mean+shift) + 3/10^31 < RW (W M) (mean+shift)" in hm, "homogeneous_gap: strictly more than 3e-31")
    printed = "\n".join(lean_lines())
    need("3/10^31 ≤ score M P" in printed and "3/10^31 < RW (W M) (mean+shift)" in printed, "printed statements")
    return "Data.lean, Wells.lean, FreeFraction.lean, Homogeneous.lean against (eq:loads), (eq:Psi), Thm thm:p1, Thm 5' and the explicit pair"
