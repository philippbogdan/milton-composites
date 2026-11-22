"""Rational upper bound for the physical minimum shear of the (1,1,1/2) cubic crystal."""

import json
import math
import sys
from fractions import Fraction
from pathlib import Path

from verify_cubic_periodic import COMPONENT, IDX, SCALE, grid_dft, independent, pi_bounds, roots
from verify_so2_trees import quat_rot


PAIRS = ((0, 0), (1, 1), (2, 2), (1, 2), (0, 2), (0, 1))
MULT = (1, 1, 1, 2, 2, 2)


def strain_fields(trial, basis):
    radius = trial["frequency_radius"]
    potential_den = trial["potential_denominator"]
    assert type(radius) is int and radius > 0 and type(potential_den) is int and potential_den > 0
    den = 6*potential_den
    fields = [[] for _ in PAIRS]
    for load, entries in enumerate(fields):
        mean = [0]*6
        if load < 3:
            mean[:3] = [-2*potential_den]*3
            mean[load] = 4*potential_den
        else:
            mean[load] = 3*potential_den
        entries.append((0, 0, mean, [0]*6))
    seen = set()
    for u, v, values in trial["modes"]:
        assert type(u) is int and type(v) is int and max(abs(u), abs(v)) <= radius
        assert (u > 0 or (u == 0 and v > 0)) and (u, v) not in seen
        assert len(values) == 36 and all(type(value) is int for value in values)
        seen.add((u, v))
        n = [u*i+v*j for i, j in zip(*basis)]
        for load, entries in enumerate(fields):
            w = values[6*load:6*load+6]
            re = [3*(n[i]*w[2*j]+n[j]*w[2*i]) for i, j in PAIRS]
            im = [3*(n[i]*w[2*j+1]+n[j]*w[2*i+1]) for i, j in PAIRS]
            entries.append((u, v, re, im))
            entries.append((-u, -v, re, [-a for a in im]))
    return fields, den


def correlations(fields, radius):
    """Exact coefficients of the products, by signed integer polynomial multiplication."""
    identity = bound = 0
    for weight, entries in zip(MULT, fields):
        one_norm = 0
        for _, _, re, im in entries:
            one_norm += sum(c*(abs(a)+abs(b)) for c, a, b in zip(MULT, re, im))
            identity += weight*sum(c*(a*a+b*b) for c, a, b in zip(MULT, re, im))
        bound += weight*one_norm**2
    width = max(1, ((2*bound+1).bit_length()+7)//8)
    bits = 8*width
    side = 4*radius+1
    sums = [[0, 0] for _ in IDX]
    for weight, entries in zip(MULT, fields):
        real = [0]*6
        imag = [0]*6
        for u, v, re, im in entries:
            shift = bits*(u+radius+side*(v+radius))
            for i in range(6):
                real[i] += re[i] << shift
                imag[i] += im[i] << shift
        for i, pair in enumerate(PAIRS):
            for j in range(i, 6):
                index = COMPONENT[tuple(sorted(pair+PAIRS[j]))]
                multiplicity = weight*MULT[i]*MULT[j]*(1 if i == j else 2)
                sums[index][0] += multiplicity*(real[i]*real[j]-imag[i]*imag[j])
                sums[index][1] += multiplicity*(real[i]*imag[j]+imag[i]*real[j])

    # All true coefficients have absolute value < base/2, so adding base/2
    # to each signed digit gives ordinary unsigned digits with no carry.
    offset = 1 << (bits-1)
    offset_polynomial = int.from_bytes(offset.to_bytes(width, "little")*side**2, "little")
    blocks = [[(part+offset_polynomial).to_bytes(width*side**2, "little") for part in group]
              for group in sums]
    return identity, blocks, width, offset


def sinc_samples(size, limit, angles):
    """Signed sinc centers and a rational error on the needed range |j| <= size."""
    assert 0 <= limit <= size
    pi_lo, pi_hi = pi_bounds()
    values = [SCALE]
    error = Fraction(0)
    for j in range(1, limit+1):
        sample = -angles[j][1]
        lo = max(0, Fraction((sample-2)*size, SCALE*j)/pi_hi)
        hi = min(1, Fraction((sample+2)*size, SCALE*j)/pi_lo)
        center = math.floor((lo+hi)*SCALE/2)
        assert 0 <= lo <= hi <= 1 and 0 <= center <= SCALE
        values.append(center)
        error = max(error, abs(Fraction(center, SCALE)-lo), abs(Fraction(center, SCALE)-hi))
    return values, error


def certify(texture, trial):
    size = texture["size"]
    basis = texture["reciprocal_basis"]
    assert type(size) is int and size >= 2 and len(basis) == 2 and "site_map" not in texture
    assert all(len(b) == 3 and all(type(v) is int for v in b) for b in basis)
    assert independent(basis) and len(texture["quaternions"]) == size**2
    fields, den = strain_fields(trial, basis)
    radius = trial["frequency_radius"]
    identity, blocks, width, offset = correlations(fields, radius)
    angles = roots(2*size)
    dft = grid_dft(texture["quaternions"], size, 2, angles[::2])
    windows, window_error = sinc_samples(size, 2*radius, angles)
    component_error = Fraction(math.ceil(82+4*window_error*SCALE), SCALE)
    product = product_norm = position = 0
    for v in range(-2*radius, 2*radius+1):
        for u in range(-2*radius, 2*radius+1):
            re, im = dft[(u % size)*size + v % size]
            window = windows[abs(u)]*windows[abs(v)]
            for i, (real_block, imag_block) in enumerate(blocks):
                a = int.from_bytes(real_block[position:position+width], "little")-offset
                b = int.from_bytes(imag_block[position:position+width], "little")-offset
                material_re = re[i]*window // SCALE**2
                material_im = im[i]*window // SCALE**2
                product += material_re*a+material_im*b
                product_norm += abs(a)+abs(b)
            position += width
    # C_R = (I + sum_a (R e_a)^tensor4)/2, and shear is the five-load trace / 10.
    center = (identity+Fraction(product, SCALE))/(20*den**2)
    error = component_error*product_norm/(20*den**2)
    return center+error, error


def check_example():
    """Integrate one sine strain on a single rotated phase cell analytically."""
    size = 4
    q0, q1 = [1, 0, 0, 0], [2, 1, 0, 1]
    cells = [q0]*(size*size)
    cells[1*size+2] = q1
    basis = [[1, 1, 0], [1, 0, 1]]
    texture = {"size": size, "reciprocal_basis": basis, "quaternions": cells}
    potential = [2, -1, 1]
    packed = [0, 2, 0, -1, 0, 1] + [0]*30
    trial = {"frequency_radius": 1, "potential_denominator": 7, "modes": [[1, 1, packed]]}
    upper, error = certify(texture, trial)

    # E = X - 2 V sin(2 pi (t1+t2)) on load xx. In the rotated cell,
    # mean(sin) = -8/pi^2, and mean(sin^2) = (1+4/pi^2)/2.
    x = [[Fraction(3*(i == 0)-1, 3) if i == j else 0 for j in range(3)] for i in range(3)]
    normal = [i+j for i, j in zip(*basis)]
    v = [[Fraction(normal[i]*potential[j]+normal[j]*potential[i], 14)
          for j in range(3)] for i in range(3)]

    def energy(q, left, right):
        def along(matrix, axis):
            return sum(a*b*matrix[i][j] for i, a in enumerate(axis) for j, b in enumerate(axis))
        pairing = sum(left[i][j]*right[i][j] for i in range(3) for j in range(3))
        return (pairing+sum(along(left, axis)*along(right, axis) for axis in zip(*quat_rot(q))))/2

    dvv = energy(q1, v, v)-energy(q0, v, v)
    dxv = energy(q1, x, v)-energy(q0, x, v)
    assert dxv != 0
    constant = Fraction(7, 20) + energy(q0, v, v)/5 + dvv/80
    coefficient = dxv/5 + dvv/20
    exact = [constant + coefficient/pi**2 for pi in pi_bounds()]
    assert upper-2*error <= min(exact) <= max(exact) <= upper
    print("The directed enclosure contains the independently integrated single-cell sine trial.")


def cubic_constants(texture, trial, plus):
    """Directed coefficients for optimizing the amplitude of this trial on any cubic crystal."""
    minus = dict(trial, modes=[[u, v, [-i for i in packed]] for u, v, packed in trial["modes"]])
    plus_hi, plus_error = plus
    minus_hi, minus_error = certify(texture, minus)
    plus_lo = plus_hi-2*plus_error
    minus_lo = minus_hi-2*minus_error
    fields, den = strain_fields(trial, texture["reciprocal_basis"])
    identity = 0
    hydro = 0
    for weight, entries in zip(MULT, fields):
        for u, v, re, im in entries:
            if (u, v) != (0, 0):
                identity += weight*sum(c*(a*a+b*b) for c, a, b in zip(MULT, re, im))
                hydro += weight*(sum(re[:3])**2+sum(im[:3])**2)
    identity = Fraction(identity, den**2)
    hydro = Fraction(hydro, 3*den**2)

    # Here 20 times each trial energy is (5+identity) + (2 +/- 2 L + Q_T).
    gain = 5*(minus_lo-plus_hi)
    assert gain > 0
    diagonal_lo = 10*(plus_lo+minus_lo) - 7 - identity - hydro
    diagonal_hi = 10*(plus_hi+minus_hi) - 7 - identity - hydro
    off_diagonal_hi = identity-hydro-diagonal_lo
    assert min(hydro, diagonal_hi, off_diagonal_hi) >= 0
    scale = 10**9
    return (Fraction(math.floor(gain*scale), scale),
            *(Fraction(math.ceil(x*scale), scale) for x in (hydro, diagonal_hi, off_diagonal_hi)))


if __name__ == "__main__":
    if sys.argv[1:] == ["--check-example"]:
        check_example()
        sys.exit(0)
    args = sys.argv[1:]
    all_cubic = args[:1] == ["--all-cubic"]
    if all_cubic:
        args = args[1:]
    path = Path(args[0]) if args else Path(__file__).with_name("cubic_periodic_trial.json")
    trial = json.loads(path.read_text())
    texture = json.loads((path.parent/trial["texture"]).read_text())
    result, error = certify(texture, trial)
    print(f"Physical minimum shear <= {math.ceil(result*10**12)}/10^12", flush=True)
    print(f"Fourier-coefficient rounding allowance <= {math.ceil(error*10**15)}/10^15", flush=True)
    if all_cubic:
        constants = cubic_constants(texture, trial, (result, error))
        for name, value in zip(("abs(L) >=", "Q_J <=", "Q_d <=", "Q_o <="), constants):
            print(f"{name} {int(value*10**9)}/10^9")
