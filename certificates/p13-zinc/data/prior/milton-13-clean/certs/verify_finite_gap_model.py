"""Verify the finite orthogonal model of the rejected Reuss corner in MOMENT_GAP.md."""

import itertools
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

from verify_endpoint_example import inv, matmul, quat_rot, transpose


INDICES = list(itertools.combinations_with_replacement(range(3), 4))
F_ENTRIES = {(0,0,0,0):17, (1,1,1,1):-12, (2,2,2,2):9,
             (0,0,1,1):2, (0,0,2,2):-5, (1,1,2,2):-4}
G_ENTRIES = {(0,2,2,2):14}


def cubic_actions():
    for perm in itertools.permutations(range(3)):
        inversions = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))
        for signs in itertools.product((-1,1), repeat=3):
            if signs[0]*signs[1]*signs[2] != (-1)**inversions:
                continue
            yield [(INDICES.index(tuple(sorted(perm[i] for i in alpha))),
                    signs[alpha[0]]*signs[alpha[1]]*signs[alpha[2]]*signs[alpha[3]])
                   for alpha in INDICES]


ACTIONS = list(cubic_actions())


def orbit(quaternion, material):
    # Both sets of rows are scaled by 14. Integer rotation entries postpone division.
    if len(quaternion) != 4 or not any(quaternion) or any(type(q) is not int for q in quaternion):
        raise ValueError('expected a nonzero integer quaternion')
    rotation = quat_rot(quaternion)
    norm = sum(q*q for q in quaternion)
    k = [[int(v*norm) for v in row] for row in rotation]
    entries = F_ENTRIES if material else G_ENTRIES
    terms = [(p,value) for alpha,value in entries.items() for p in set(itertools.permutations(alpha))]
    tensor = [sum(value*k[a][i]*k[b][j]*k[c][l]*k[d][m] for (i,j,l,m),value in terms)
              for a,b,c,d in INDICES]
    return [[sign*tensor[i] for i,sign in action] for action in ACTIONS], norm**4


def site_weights(items, material):
    sites = {}
    rational_rows = []
    for item in items:
        weight = F(item['weight'])
        assert weight > 0
        rows, denom = orbit(item['quaternion'], material)
        distinct = set()
        for row in rows:
            tensor = tuple(F(v, denom) for v in row)
            if not material:
                tensor = min(tensor, tuple(-v for v in tensor))
            sites[tensor] = sites.get(tensor, F(0)) + weight / len(rows)
            distinct.add(tensor)
        amplitudes = list(map(F, item['site_amplitudes']))
        assert len(distinct)*sum(a*a for a in amplitudes) == weight
        for tensor in sorted(distinct):
            assert sum(tensor[INDICES.index(tuple(sorted((i,i,j,j))))] for i in range(3) for j in range(3)) == 0
            for a in amplitudes:
                # Double trace zero determines the omitted 3333 component.
                rational_rows.append([a if material else F(0)] + [a*t for t in tensor[:-1]])
    assert sum(sites.values()) == 1
    return sites, rational_rows


def check_mode_product(left, right, diff, inverse_moment):
    """Certify one nonzero third moment for three noncoplanar wave directions."""
    prime = 1000000007
    def residue(value):
        return value.numerator * pow(value.denominator, -1, prime) % prime
    factors = [[residue(v) for v in row] for row in diff]
    middle = [[residue(v) for v in row] for row in inverse_moment]
    rows, tensors = [], []
    for i in (1, 5, 9):
        z = matmul([factors[i]],middle)[0]
        rows.append([(int(i==j)-sum(a*b for a,b in zip(z,r))) % prime for j,r in enumerate(factors)])
        # Restore 3333 using the vanishing double trace.
        t = list(map(residue,right[i][1:]))
        t.append(-sum(t[INDICES.index(tuple(sorted((a,a,b,b))))] for a in range(3) for b in range(3)
                      if (a,b)!=(2,2)) % prime)
        tensors.append(t)
    product = sum(a*b*c*pow(residue(l[0]),-1,prime) for a,b,c,l in zip(*rows,left)) % prime
    perms = [(v,(-1)**sum(v[i]>v[j] for i in range(3) for j in range(i+1,3)))
             for v in itertools.permutations(range(3))]
    cubic = 0
    for terms in itertools.product(perms,repeat=4):
        indices = [INDICES.index(tuple(sorted(perm[j] for perm,_ in terms))) for j in range(3)]
        cubic += math.prod(sign for _,sign in terms)*math.prod(t[k] for t,k in zip(tensors,indices))
    assert product == 122624714 and cubic % prime == 48304196
    return {'mode_indices':[1,5,9], 'prime':prime, 'scalar_product_mean_residue':product,
            'alternating_contraction_residue':cubic % prime}


def verify(data, entry=None):
    material, left = site_weights(data['material'], True)
    wave, modes = site_weights(data['wave'], False)
    for i in range(15):
        assert sum(w*t[i] for t,w in material.items()) == 0
        for j in range(i+1):
            assert sum(w*t[i]*t[j] for t,w in material.items()) == sum(w*t[i]*t[j] for t,w in wave.items())
    right = [[F(1)] + [F(0)]*14, *modes]
    size = max(len(left),len(right))
    for rows in (left,right):
        rows.extend([[F(0)]*15 for _ in range(size-len(rows))])
    diff = [[a-b for a,b in zip(l,r)] for l,r in zip(left,right)]
    dt = transpose(diff)
    moment = matmul(dt,left)
    gram = matmul(dt,diff)
    assert gram == [[moment[i][j]+moment[j][i] for j in range(15)] for i in range(15)]
    inv(gram,positive=True)  # strict positivity also implies moment is invertible
    inverse_moment = inv(moment)
    result = {'material_sites': len(material), 'wave_sites': len(wave),
              'orthogonal_model_sites': max(len(material),len(wave)+1),
              'fully_rational_model_sites': size, 'mixing_matrix_update_rank': 15,
              'incompatible_spatial_triple': check_mode_product(left,right,diff,inverse_moment),
              'exact_relaxed_bulk_and_shear': ['1/3','1/2']}
    if entry is not None:
        i,j = entry
        if not 0 <= i < size or not 0 <= j < size:
            raise ValueError('mixing indices must be in the model site range')
        correction = matmul(matmul([diff[i]],inverse_moment),transpose([diff[j]]))[0][0]
        result['mixing_entry'] = str(int(i==j)-correction)
    return result


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('run with Python assertions enabled')
    data = json.loads(Path(__file__).with_name('finite_gap_model.json').read_text())
    entry = None
    if sys.argv[1:]:
        if len(sys.argv)!=4 or sys.argv[1]!='--mixing-entry':
            sys.exit('usage: verify_finite_gap_model.py [--mixing-entry i j]')
        entry = tuple(map(int,sys.argv[2:]))
    print(json.dumps(verify(data,entry), indent=2))
