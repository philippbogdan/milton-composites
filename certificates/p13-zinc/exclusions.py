"""Verify invariant energy translations in raw coordinates using exact integers."""

import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

import numpy as np

from inner import ARCHIVE, BASIS, METRIC, ROOT, constants, grain
from measurements import corners, hill_shears, midpoint, order_bounds
from energy_bounds import WORDS, doubled_forms, integer_matrix, inverse, macro_matrix, product_fields

SCALE = 100                  # Stiffness is normalised by 100 GPa for translations.
RAW = BASIS.astype(np.int64)
COLS = np.array([np.eye(3, dtype=int), RAW[0]-RAW[2], RAW[1]-RAW[2], *RAW[3:]])
GRAM = np.einsum("aij,bij->ab", COLS, COLS)
HYDRO = np.diag([3, 0, 0, 0, 0, 0])
DEV = GRAM-HYDRO
FORMS2 = doubled_forms(product_fields(RAW, COLS)).astype(object)
WAVE_ROWS = {1: (2,3,4), -1: (0,1,5)}
DEFAULT_TEMPLATES = ROOT/"certificates/translations.json"


def psd(matrix):
    """Fraction-free symmetric elimination. A zero PSD pivot has a zero row."""
    a = matrix.tolist()
    old = 1
    n = len(a)
    for k in range(n):
        d = a[k][k]
        if d < 0:
            return False
        if d == 0:
            if any(a[k][k+1:]):
                return False
            continue
        for i in range(k+1, n):
            for j in range(i, n):
                a[i][j] = (d*a[i][j]-a[k][i]*a[k][j]) // old
        old = d
    return True


def blocks(matrix):
    # Zero patterns of the TI material and invariant form give exact uncoupled
    # principal blocks. This partition only removes rows and columns of zeros
    # between different blocks.
    remaining = set(range(len(matrix)))
    groups = []
    while remaining:
        group = {min(remaining)}
        todo = list(group)
        while todo:
            i = todo.pop()
            neighbours = {j for j in remaining-group if matrix[i, j] != 0}
            group |= neighbours
            todo.extend(neighbours)
        groups.append(sorted(group))
        remaining -= group
    return groups


class Template:
    def __init__(self, eps, eta, coefficients, reference=None, domain=None):
        if eps not in (-1, 1) or eta not in (-1, 1) or len(coefficients) != 12:
            raise ValueError("invalid translation signs or coefficient count")
        self.eps, self.eta = eps, eta
        self.reference, self.domain = reference, domain
        co = np.array([F(x) for x in coefficients], dtype=object)
        self.den = 2*math.lcm(*(x.denominator for x in co))
        nums = np.array([int(x*(self.den//2)) for x in co], dtype=object)
        self.num = np.tensordot(nums, FORMS2, axes=1)
        active = [6*i for i in WAVE_ROWS[eps]]
        active += [6*i+j for i in WAVE_ROWS[eta] for j in range(1, 6)]
        if not psd(self.num[np.ix_(active, active)]):
            raise ValueError("the translation is negative on a Fourier wave")
        q = macro_matrix(co)
        self.q = (q[0,0], q[0,1], q[1,1])


@lru_cache(maxsize=None)
def templates(path):
    old = json.loads((ARCHIVE/"certs/zinc_supports.json").read_text())
    if F(old["stiffness_scale"]) != SCALE:
        raise ValueError("unexpected archive normalisation")
    ans = []
    for key, rows in old["translations"].items():
        side, name = key.split("_")
        eps = 1 if side == "reuss" else -1
        eta = 1 if name == "minimum" else -1
        ans.extend(Template(eps, eta, row) for row in rows)
    new = json.loads(Path(path).read_text())
    if F(new["scale_GPa"]) != SCALE or tuple(new["words"]) != WORDS:
        raise ValueError("unexpected template normalisation or contraction order")
    for row in new["templates"]:
        ref,domain = None,None
        if "compliance_reference" in row:
            ref = constants(row["compliance_reference"])
            desc = new["domains"][row["source"]]
            domain = tuple((F(a),F(b)) for a,b in zip(desc["lo"],desc["hi"]))
        ans.append(Template(row["eps"],row["eta"],row["coefficients"],ref,domain))
    return ans


def raw(c):
    return grain(c, [0,0,1])*F(1,SCALE)


def local_comparisons(box, vertices, limits, reference=None):
    """An affine minorant of raw compliance, exact at the chosen reference crystal."""
    a0inv = inverse(raw(midpoint(box) if reference is None else reference))
    materials = []
    for c in vertices:
        a = raw(c)
        b = METRIC @ (2*a0inv-a0inv@a@a0inv) @ METRIC
        if not psd(integer_matrix(b)[0]):
            # Wide boxes can have indefinite tangents. Use an SPD order
            # envelope so the numerical proposal has a definite metric.
            return [{1: raw(limits[0]), -1: METRIC@inverse(raw(limits[1]))@METRIC}]
        materials.append({1: a, -1: b})
    return materials


def fit(template, locals_):
    # Fit a single multiplier to every vertex. Exact checks establish the bound
    # independently of the suggested multiplier or the floating-point backend.
    pattern = (template.num != 0) | (locals_[0][0] != 0)
    for matrix, _ in locals_[1:]:
        pattern |= matrix != 0
    parts = [np.ix_(g,g) for g in blocks(pattern)]
    pairs = [(n, d) for n, d in locals_]

    def valid(mult):
        a = template.den*mult.denominator
        for matrix, den in pairs:
            b = den*mult.numerator
            if not all(psd(a*matrix[ix]-b*template.num[ix]) for ix in parts):
                return False
        return True

    ok_one = valid(F(1))
    try:
        maximum = math.inf
        for matrix, den in pairs:
            for ix in parts:
                v = np.array(matrix[ix]*F(1,den), dtype=float)
                t = np.array(template.num[ix]*F(1,template.den), dtype=float)
                chol = np.linalg.cholesky(v)
                r = np.linalg.solve(chol, np.linalg.solve(chol, t).T)
                e = np.linalg.eigvalsh((r+r.T)/2)[-1]
                if e > 0:
                    maximum = min(maximum, 1/e)
        mult = F(math.floor(maximum*(1-2e-13)*10**12), 10**12)
    except (ValueError, OverflowError, FloatingPointError, np.linalg.LinAlgError):
        mult = F(1)
    if ok_one and mult <= 1:
        return F(1)
    for candidate in (mult, mult*F(999999999,10**9), mult/2):
        if candidate > 0 and (not ok_one or candidate > 1) and valid(candidate):
            return candidate
    return F(1) if ok_one else F(0)


def compile_bounds(box, template_path=DEFAULT_TEMPLATES):
    vertices = corners(box)
    limits = order_bounds(box, vertices)
    @lru_cache(maxsize=None)
    def materials(reference):
        return local_comparisons(box,vertices,limits,reference)
    @lru_cache(maxsize=None)
    def local_matrices(eps,eta,reference):
        return [integer_matrix(np.kron(m[eps],HYDRO)+np.kron(m[eta],DEV)) for m in materials(reference)]
    form_list = []
    for t in templates(template_path):
        scale = fit(t,local_matrices(t.eps,t.eta,None))
        if t.reference is not None and box==t.domain:
            scale = max(scale,fit(t,local_matrices(t.eps,t.eta,t.reference)))
        if scale:
            form_list.append((t.eps,t.eta,*(q*scale for q in t.q)))
    hills = hill_shears(limits[0])[0], hill_shears(limits[1])[1]

    def at(band):
        lower, upper = hills
        for eps, eta, q00, q01, q11 in form_list:
            diff = max((3*k/SCALE)**eps for k in band)-q00
            if diff < 0 or (diff == 0 and q01):
                # No admissible bulk in this subinterval for this certificate.
                # It is safe to retain weaker bounds for an empty subinterval.
                continue
            y = (q11 + (q01*q01/diff if diff else 0))/5
            if y > 0:
                if eta == 1:
                    lower = max(lower, SCALE*y/2)
                else:
                    upper = min(upper, SCALE/(2*y))
        return lower, upper
    return at
