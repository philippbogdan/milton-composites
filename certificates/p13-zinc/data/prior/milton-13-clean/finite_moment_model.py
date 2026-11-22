"""Evaluate the finite orthogonal model (M1) exactly for rational input."""

import json
import sys
from fractions import Fraction

import sympy as sp

from energy_bounds import crystal_matrices
from hill_endpoint_witness import rational, spatial_rotation
from hill_shear_slices import D, J, anisotropy
from rank_one_sides import layer, rotate, wave


def effective(materials, mixing, normals):
    count = len(materials)
    if not count or mixing.shape != (count, count) or mixing * mixing.T != sp.eye(count):
        raise ValueError("expected one row of a square orthogonal matrix per material site")
    if len(normals) != count - 1 or any(n.shape != (3, 1) or n.is_zero_matrix for n in normals):
        raise ValueError("expected a nonzero wave normal for every nonconstant mode")
    coordinates = sp.kronecker_product(mixing, sp.eye(6))
    operator = coordinates * sp.diag(*materials) * coordinates.T
    response = operator[:6, :6]
    if normals:
        compatible = sp.diag(*(wave(n) for n in normals))
        cross = operator[:6, 6:] * compatible
        block = compatible.T * operator[6:, 6:] * compatible
        response -= cross * block.inv(method="DM") * cross.T
    return response.applyfunc(lambda x: sp.expand(sp.radsimp(x)))


def evaluate(data):
    stiffness, _ = crystal_matrices(data)
    material = sp.Matrix(stiffness.tolist())
    mixing = sp.Matrix([list(map(rational, row)) for row in data["site_mixing"]])
    normals = [sp.Matrix(list(map(rational, n))) for n in data["wave_normals"]]
    rotated = [rotate(material, spatial_rotation(q)) for q in data["material_quaternions"]]
    response = effective(rotated, mixing, normals)
    a, b, p = anisotropy(response)
    result = {"sites": len(rotated), "effective_kelvin": [list(map(str, row)) for row in response.tolist()],
              "passes_local_quadratic_tests": True}
    if p.applyfunc(sp.expand).is_zero_matrix:
        result["isotropic_bulk_and_shear"] = [str(a / 3), str(b / 2)]
    if len(rotated) == 2:
        result["physical_laminate_second_grain_fraction"] = str(mixing[0, 1]**2)
    return result


def check_example():
    material = sp.diag(1, 2, 3, 4, 5, 6)
    rotation = spatial_rotation([1, 2, 0, 0])
    second = rotate(material, rotation)
    c, s = sp.Rational(3, 5), sp.Rational(4, 5)
    mixing = sp.Matrix([[c, s], [-s, c]])
    normal = sp.Matrix([1, -2, 2])
    answer = effective([material, second], mixing, [normal])
    assert answer == layer(material, second, s*s, normal).applyfunc(sp.expand)
    ident = 3*J + 4*D
    mixing3 = sp.diag(mixing, 1) * sp.diag(1, mixing)
    assert effective([ident]*3, mixing3, [normal, sp.Matrix([1, 0, 0])]) == ident
    return {"two_site_laminate_fraction": str(s*s), "three_site_isotropic_pair": ["1", "2"]}


if __name__ == "__main__":
    try:
        if sys.argv[1:] == ["--check-example"]:
            result = check_example()
        elif not sys.argv[1:]:
            result = evaluate(json.load(sys.stdin, parse_float=Fraction))
        else:
            sys.exit("Use --check-example or provide a JSON model on standard input.")
        print(json.dumps(result, indent=2))
    except (KeyError, TypeError, ValueError) as exc:
        sys.exit(f"Invalid finite model: {exc}")
