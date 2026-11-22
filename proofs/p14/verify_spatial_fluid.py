"""Exact corner laminates and stress trials for the spatial fluid-edge results."""

import sympy as sp

from verify_bounds import LOADS, Q, off_diagonal, shifted_mean
from verify_near_shear import matrix_pair


def laminate(matrix, core, core_fraction):
    return tuple(sp.cancel(x) for x in matrix_pair(3, matrix, core, core_fraction))


def check_complementary_corners(fraction, a, b, m, l):
    r = sp.Symbol("r", positive=True)
    solid, fluid = (a*r**2, m), (l, b*r**2)
    upper_bulk = (1-fraction)*l*(4*m/3)/(4*m/3+fraction*l)
    upper_shear = 2*fraction*m/(5-3*fraction)
    upper = laminate(solid, fluid, 1-fraction)
    lower = laminate(fluid, solid, fraction)
    replacement = laminate(fluid, solid, r)
    outer_solid = (fraction-r)/(1-r)
    assert sp.cancel(outer_solid + (1-outer_solid)*r - fraction) == 0
    left = laminate(solid, replacement, 1-outer_solid)
    core_solid = fraction/(1-r)
    assert sp.cancel(core_solid*(1-r) - fraction) == 0
    right = laminate(fluid, laminate(solid, fluid, 1-core_solid), 1-r)
    for pair, target, power in [
        (upper, (upper_bulk, upper_shear), 2), (lower, (0, 0), 2),
        (left, (0, upper_shear), 1), (right, (upper_bulk, 0), 1),
    ]:
        for actual, limit in zip(pair, target):
            assert actual.subs(r, 0) == limit
            assert sp.cancel((actual-limit)/r**power).subs(r, 0).is_finite
    return upper_bulk, upper_shear


def check_minimum_bulk_trials():
    K, A = sp.symbols("K A", positive=True)
    v = sp.ones(3, 1)
    costs = []
    for load in (*LOADS, sp.eye(3)):
        total_energy = 0
        mean_stress = sp.zeros(3)
        for i in range(3):
            j, k = (i+1)%3, (i+2)%3
            shear_direction = off_diagonal(j, k)
            part = load[j, k]*shear_direction
            stress = sp.diag(*((load-3*part)*v)) + 3*part
            assert stress*v == load*v
            mean_stress += stress/3
            difference = sp.zeros(3)
            difference[j, j], difference[k, k] = 1, -1
            d, t = (stress[j, j]-stress[k, k])/2, stress[j, k]
            base = stress - d*difference - t*shear_direction
            first, second = base+2*d*difference, base+2*t*shear_direction
            assert (first+second)/2 == stress
            assert first[:, i] == second[:, i]
            assert first.is_diagonal()
            rotation = sp.eye(3)
            rotation[j, j] = rotation[k, k] = 1/sp.sqrt(2)
            rotation[j, k], rotation[k, j] = -1/sp.sqrt(2), 1/sp.sqrt(2)
            assert (rotation.T*second*rotation).is_diagonal()
            for grain_stress in (first, second):
                pressure = grain_stress.trace()/3
                dev = grain_stress-pressure*sp.eye(3)
                total_energy += (pressure**2/K+(dev.T*dev).trace()/(2*A))/6
        assert mean_stress == load
        costs.append(sp.cancel(total_energy/(load.T*load).trace()))
    assert costs[:2] == [3/(4*A)]*2
    assert all(sp.cancel(cost-4/(9*K)-41/(12*A)) == 0 for cost in costs[2:5])
    assert costs[5] == 1/(3*K)
    attained = sp.factor(5/(2*sum(costs[:5])))
    assert attained == 30*K*A/(141*K+16*A)
    f, k, l, m = Q(1, 2), Q(1), Q(1, 2), Q(1)
    limit_a = f*m/(1+2*(1-f)*m/(3*l))
    limit_bulk = shifted_mean(k, l, f, 0)
    assert attained.subs({K: limit_bulk, A: limit_a}) == Q(15, 247)


def check_traceless_stack():
    axes = [sp.eye(3)[:, i] for i in range(3)]
    projectors = [e*e.T for e in axes]
    hmode = projectors[0]-projectors[1]
    t12, t13, t23 = LOADS[2:]
    v = sp.ones(3, 1)
    reflect = sp.Matrix([[3, 4, 0], [4, -3, 0], [0, 0, 5]])/5
    flip = sp.diag(1, -1, 1)

    def check_split(target, first, second, first_fraction, normal):
        assert first.trace() == second.trace() == 0
        assert (first-second)*normal == sp.zeros(3, 1)
        assert first_fraction*first + (1-first_fraction)*second == target

    def axis_cost(stress, i):
        j, k = (i+1)%3, (i+2)%3
        assert stress[:, i] == stress[i, i]*axes[i]
        normal_mode, shear_mode = projectors[j]-projectors[k], off_diagonal(j, k)
        d, t = (stress[j, j]-stress[k, k])/2, stress[j, k]
        base = stress-d*normal_mode-t*shear_mode
        first, second = base+2*d*normal_mode, base+2*t*shear_mode
        check_split(stress, first, second, Q(1, 2), axes[i])
        assert first.is_diagonal()
        assert second[j, j] == second[k, k] and second[:, i] == second[i, i]*axes[i]
        return ((first**2).trace() + (second**2).trace())/2

    def three_mode_cost(stress):
        assert stress[0, 1] == 0 and stress[0, 2] == 2*stress[1, 2]
        difference = 3*stress[1, 2]*(hmode+t23-t13)
        first, second = stress+2*difference/3, stress-difference/3
        check_split(stress, first, second, Q(1, 3), v)
        return (axis_cost(first, 0) + 2*axis_cost(second, 1))/3

    def four_mode_cost(stress):
        assert stress[0, 2] == 2*stress[1, 2]
        b, h = stress[0, 1], (stress[0, 0]-stress[1, 1])/2
        base = stress-h*hmode-b*t12
        first, second = base+(2*h+7*b/12)*hmode, base+(25*b/12)*hmode
        check_split(stress, first, reflect*second*reflect.T, Q(1, 2), axes[2])
        return (three_mode_cost(first) + three_mode_cost(second))/2

    ratios = []
    for stress in LOADS:
        a, c = 2*stress[1, 2], stress[0, 2]/2
        difference = sp.diag(c, a, -a-c) + a*t13 + c*t23 - (a+c)*t12
        plus, minus = stress+difference, stress-difference
        check_split(stress, plus, minus, Q(1, 2), v)
        cost = (four_mode_cost(plus) + four_mode_cost(flip*minus*flip.T))/2
        ratios.append(cost/(stress**2).trace())
    assert ratios == [Q(5, 2), Q(7, 4), Q(1685, 576), Q(14681, 2304), Q(5393, 144)]
    assert 5/sum(ratios) == Q(3840, 39167)
    assert Q(3, 8)*5/sum(ratios) == Q(1440, 39167)


def verify_spatial_fluid():
    upper = check_complementary_corners(Q(1, 2), Q(1), Q(1), Q(1), Q(1))
    assert upper == (Q(4, 11), Q(2, 7))
    check_complementary_corners(Q(3, 5), Q(5, 3), Q(2, 3), Q(2), Q(4, 3))
    f = sp.Symbol("f")
    gap = sp.factor(2*f/(5-3*f) - 4*(1-f)/(4+3*f))
    assert sp.simplify(gap.subs(f, (10-sp.sqrt(70))/3)) == 0
    assert gap.subs(f, Q(3, 4)) > 0 > gap.subs(f, Q(1, 2))
    check_minimum_bulk_trials()
    check_traceless_stack()
    print("Spatial complementary-phase corner limits are (0,0), (0,2/7), (4/11,0), (4/11,2/7).")
    print("All six minimum-bulk stress trials pass; their half-fraction limiting shear bound is 15/247.")
    print("The all-traceless stack carries five independent shear loads, with shear at least 3840 A/39167.")


if __name__ == "__main__":
    verify_spatial_fluid()
