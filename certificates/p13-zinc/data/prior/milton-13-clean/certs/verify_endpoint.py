#!/usr/bin/env python3
"""Exact verification of attainable shear intervals at the two exact Hill bulks for an arbitrary rational
crystal, by the 32-grain twin structures (292) of OUTER.md.  Usage: verify_endpoint.py file.json
The JSON holds 'stiffness_raw' (energy matrix on raw strain components 11,22,33,23,13,12, i.e.
G C_Voigt G with G=diag(1,1,1,2,2,2)) and four structures; the checks are those of
verify_endpoint_example.py: every layer jump condition, L e = 3 kappa_H e and F_J(3 kappa_H) = 0
exactly, shear roots by sign checks. An optional second JSON supplies a rational Kelvin stiffness, its
scale relative to the raw matrix, and translations to certify both outer ends."""
import json, sys, os
from fractions import Fraction as Fr
from pathlib import Path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_endpoint_example as V

def energy_certificates(raw, support_path, hydro):
    """Verify the optional energy translations on the same stiffness as the laminate."""
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from bulk_slice_computation import translated_floors
    from energy_bounds import crystal_matrices, macro_matrix
    import numpy as np

    data = json.loads(Path(support_path).read_text())
    c, s = crystal_matrices(data)
    scale = Fr(data['stiffness_scale'])
    if scale <= 0:
        raise ValueError('stiffness_scale must be positive')
    for i, row in enumerate(raw):
        for j, entry in enumerate(row):
            kelvin = scale * c[i, j]
            if entry * kelvin < 0 or entry**2 != V.W[i] * V.W[j] * kelvin**2:
                raise ValueError('the two certificates specify different crystals')
    _, verified = translated_floors(c, s, hydro / scale, [], data['translations'])
    dev_c = np.trace(c) - c[:3,:3].sum() / 3
    dev_s = np.trace(s) - s[:3,:3].sum() / 3
    # The Hill shear bounds hold on the entire bulk interval.
    quadratics = [(1,1,0,0,25/dev_s), (1,-1,0,0,25/dev_c)]
    for key, rows in verified.items():
        side, name = key.split('_')
        eps, eta = (1 if side == 'reuss' else -1), (1 if name == 'minimum' else -1)
        for row in rows:
            q = macro_matrix(np.array(list(map(Fr, row)), dtype=object))
            quadratics.append((eps, eta, q[0,0], q[0,1], q[1,1]))
    return scale, quadratics


def decimal(value, digits, upward=False):
    factor = 10 ** digits
    integer = -((-value * factor).__floor__()) if upward else (value * factor).__floor__()
    sign = '-' if integer < 0 else ''
    whole, remainder = divmod(abs(integer), factor)
    return f'{sign}{whole}.{remainder:0{digits}d}'


def main(path, support_path=None, at_bulk=None):
    if not __debug__:
        raise ValueError('run the exact verifier with Python assertions enabled')
    data = json.load(open(path))
    C = [[Fr(a, b) for a, b in row] for row in data['stiffness_raw']]
    if len(C) != 6 or any(len(row) != 6 for row in C) or C != V.transpose(C):
        raise ValueError('expected a symmetric six-by-six raw stiffness matrix')
    aV = V.hydro(C)
    Ci = V.inv(C, positive=True); aR = 1 / (sum(Ci[i][j] for i in range(3) for j in range(3)) / 3)
    print(data['crystal'])
    print("3 kappa_V =", aV, "=", float(aV), "   3 kappa_R =", aR, "=", float(aR))
    ends = {}; ok = True
    V.CHECKS.clear()
    for st in data['structures']:
        side, eta = st['side'], st['eta']
        if side not in (-1,1) or eta not in (-1,1) or (side,eta) in ends:
            raise ValueError('expected one structure for each pair of signs')
        assert any(st['quat']) and any(st['axis']) and any(st['root_normal'])
        assert 0 <= Fr(*st['theta']) <= 1
        a0 = aV if side > 0 else aR
        K = V.rotate(C, V.quat_rot(st['quat']))
        K = V.twin(K, st['axis'], Fr(*st['theta']), side)
        K = V.pipe(K, side)
        t = [sum(K[i][j] * V.ONE[j] for j in range(6)) for i in range(6)]
        exact = (t == [a0, a0, a0, 0, 0, 0])
        ends[(side, eta)] = V.froot(K, st['root_normal'], a0)
        ok &= exact
        print("side %+d eta %+d: L e = a_H e exactly: %s" % (side, eta, exact))
    ok &= all(V.CHECKS)
    print("all %d layer jump conditions exact: %s" % (len(V.CHECKS), all(V.CHECKS)))
    inner = {}
    for side, name, a0 in ((1, "kappa_V", aV), (-1, "kappa_R", aR)):
        blo = ends[(side, 1)][1]; bhi = ends[(side, -1)][0]
        low, high = decimal(blo / 2, 4, upward=True), decimal(bhi / 2, 4)
        if Fr(low) > Fr(high):
            low, high = str(blo / 2), str(bhi / 2)
        ok &= Fr(low) <= Fr(high)
        print(f"at the exact bulk {name} = {a0 / 3} every shear in [{low}, {high}] is attainable")
        inner[side] = (Fr(low), Fr(high))
    if ok and support_path:
        scale, quadratics = energy_certificates(C, support_path, aR)
        from bulk_slice_computation import bounds_between_witnesses
        bulks = [aR / (3*scale), aV / (3*scale)]
        anchors = [tuple(x / scale for x in inner[side]) for side in (-1,1)]

        def bounds(lo, hi):
            rows = bounds_between_witnesses(bulks, anchors, quadratics, lo, hi)
            return [(scale * lb, scale * ub) for lb, ub in rows]

        queries = list(dict.fromkeys(bulks))
        if at_bulk is not None:
            queries.append(Fr(at_bulk) / scale)
        for k in queries:
            minimum, maximum = bounds(k, k)
            ok &= all(lb <= ub for lb, ub in (minimum, maximum))
            text = [f'[{decimal(lb,4)}, {decimal(ub,4,upward=True)}]' for lb,ub in (minimum, maximum)]
            print(f'at bulk {scale*k} minimum shear in {text[0]} and maximum shear in {text[1]}')
        worst = [Fr(0), Fr(0)]
        k0, k1 = bulks
        for i in range(64):
            lo, hi = [k0+(k1-k0)*j/64 for j in (i,i+1)]
            for j, (lb, ub) in enumerate(bounds(lo, hi)):
                ok &= lb <= ub
                worst[j] = max(worst[j], ub-lb)
        print(f'enclosure widths at every bulk are at most {decimal(worst[0],4,upward=True)} for the minimum and {decimal(worst[1],4,upward=True)} for the maximum')
    print("ALL CHECKS PASSED" if ok else "FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    if len(sys.argv) not in (2, 3, 4):
        sys.exit('usage: verify_endpoint.py endpoint.json [support.json [exact_bulk]]')
    sys.exit(main(*sys.argv[1:]))
