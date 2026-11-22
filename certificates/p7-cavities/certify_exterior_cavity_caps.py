import json, os
from pathlib import Path
# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "python-flint>=0.7"]
# ///
"""Force cavities in two real balls, and certify incompatible directions for their labels."""
from fractions import Fraction
from itertools import product
from tempfile import TemporaryDirectory

import numpy as np
from flint import arb, ctx
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack, vstack
from scipy.special import roots_legendre

from certify_cavity_locations import AXES, chebyshev, support_radii
from certify_physical_obstacle import DATA, rational
from certify_real_ray_extension import (CENTER, HERE, KAPPA, WORK, ResidualIntegral, Values,
                                       exact, geometric_tail, measurements, moments, parameters)


def proposed_weights(table, obs):
    mu, weights = roots_legendre(270)
    order = np.arange(311)
    legs = np.polynomial.legendre.legvander(mu,310)
    quadrature = ((2*order+1)*legs).T*weights/2
    a,b = [np.array(row[:,:311], dtype=float) @ quadrature for row in table]
    both = csr_matrix(np.block([[a,a],[b,-b]]))
    positive = hstack([eye(len(mu)), eye(len(mu)), csr_matrix((len(mu),1))])
    tests = hstack([vstack([both,-both]), csr_matrix(-np.ones((2*both.shape[0],1)))])
    intervals = obs[0]+obs[1]
    upper = [float(val.upper()) for val in intervals]
    lower = [float(val.lower()) for val in intervals]
    res = linprog(np.r_[np.zeros(2*len(mu)),1], A_ub=vstack([tests,positive]),
                  b_ub=np.r_[upper,-np.array(lower),np.ones(len(mu))],
                  bounds=[(0,1)]*(2*len(mu))+[(None,None)], method="highs",
                  options={"primal_feasibility_tolerance":1e-10,"dual_feasibility_tolerance":1e-10})
    assert res.success, res.message
    n = len(intervals)
    candidate = res.ineqlin.marginals[:n]-res.ineqlin.marginals[n:2*n]
    return np.rint(candidate.reshape(2,-1)*10**12).astype(np.int64)


def check_cap(evaluator, table, integral, rings, tails, radius, body_diagonal, name,
              mass_budget=None):
    # The extra azimuthal-tail budget also covers the harmonic potential
    # obtained by restoring the cavity source from a slightly larger ball.
    obs = measurements(evaluator,rings,radius,arb(3),body_diagonal=body_diagonal)
    adjusted = [row.copy() for row in obs]
    if mass_budget is not None:
        for j, (p, s) in enumerate(rings):
            p, s = exact(p), exact(s)
            budget = min((1/(s*s*(1-p*p)*p)).upper(), (2/p**3).upper())
            budget *= mass_budget/(arb.pi()*radius**3)
            for row in adjusted:
                row[j] += arb(0,budget)
    # The integral comparison below validates any rational weights. Freeze
    # the actual integer proposal so replay is independent of the LP version.
    folder=Path(__file__).resolve().with_name('cap_weights')
    weight_file=folder/(name.replace(' ','_')+'.json')
    if weight_file.is_file():
        weights=np.asarray(json.loads(weight_file.read_text()),dtype=np.int64)
        assert weights.shape==(2,len(rings))
    else:
        weights=proposed_weights(table,adjusted)
        if os.environ.get('SAVE_CAP_WEIGHTS')=='1':
            folder.mkdir(exist_ok=True)
            weight_file.write_text(json.dumps(np.asarray(weights).tolist())+'\n')
    samples, error, measured = [], arb(0), arb(0)
    signed_kernel_norm = arb(0)
    order = np.array([2*l+1 for l in range(WORK+1)],dtype=object)
    for mode in (0,1):
        coeff = np.array([arb(0)]*(WORK+1),dtype=object)
        tail = arb(0)
        for j, integer in enumerate(weights[mode]):
            if integer:
                w = arb(int(integer))/10**12
                coeff += w*table[mode,j]
                tail += abs(w)*tails[j]
                measured += w*obs[mode][j]
        values, err = integral.samples_and_error(coeff*order,tail)
        samples.append(values)
        error += err
        signed_kernel_norm += integral.trapezoid(np.abs(values)) + err
    # The three vertices in (S,J) are (0,0), (1,1) and (1,-1).
    top = integral.trapezoid(np.maximum(0,samples[0]+np.abs(samples[1]))) + error
    gap = measured-top
    print(name, "cavity-free ball excluded at",float(radius),
          "measurement >",float(measured.lower()),"Poisson maximum <",float(top.upper()),
          "gap >",float(gap.lower()),flush=True)
    assert gap > rational("1e-8")
    if name == "body tighter":
        assert gap > rational("3.5e-8")
    if name == "meridian 0.38":
        assert gap > rational("1.45e-7")
    # Geometry uses the positive gap, independent of the normalization
    # of the LP's two terms. Check the conservative margins printed in
    # this edition directly on unrounded balls.
    cutoffs={'meridian 0.18':'4.20e-8','meridian 0.64':'7.4e-8',
             'meridian 0.72':'2.3e-7','meridian 0.80':'1.6e-7'}
    if name in cutoffs: assert gap > rational(cutoffs[name])
    cap_volume(weights, rings, radius, gap, signed_kernel_norm, name)


def cap_volume(weights, rings, radius, gap, signed_kernel_norm, name):
    """Turn the strict harmonic separation into a bound on actual cavity volume."""
    # In the face and body tests, positive axial displacement gives an
    # additional lower bound on the distance to the cavity set. The other
    # tests use tilted axes and only need the rearrangement estimate.
    supporting_plane = name.split()[0] in ("face", "body")
    strips = []
    for j, (p, s) in enumerate(rings):
        weight = arb(int(abs(weights[0,j]))+int(abs(weights[1,j])))/10**12
        if not weight:
            continue
        p = exact(p)
        ring_radius_sq = radius**2*exact(s)**2*(1-p*p)
        strips.append((weight, ring_radius_sq, radius*p if supporting_plane else arb(0)))
    # Enlarge the resulting radii by .000001 in the statement to move
    # from each numerical center to the true diagonal surface point.
    widths = (".000999", ".004999") if supporting_plane else (".001", ".005")
    reported = {"face shifted": ("1.16e-12", "2.62e-11"),
                "body shifted": ("1.26e-12", "1.17e-11"),
                "meridian 0.38": ("7.47e-18", "7.63e-18")}
    for index, width in enumerate(map(rational, widths)):
        ball_volume = 4*arb.pi()*width**3/3
        def defect(mass):
            average_hessian_error = (mass/ball_volume).sqrt()
            assert average_hessian_error < 1
            potential = (3*mass/(4*arb.pi()))**(arb(2)/3)/2
            obs_error = arb(0)
            for weight, r2, clearance in strips:
                bound = 4*potential/r2
                if clearance > 0:
                    bound = min(bound.upper(), (mass/(arb.pi()*clearance*r2)).upper(),
                                (2*mass/(arb.pi()*clearance**3)).upper())
                obs_error += weight*bound
            return obs_error + arb(2).sqrt()*signed_kernel_norm*average_hessian_error
        # Each successful inequality separately certifies its assumed mass.
        low, high = arb(0), ball_volume/2
        for _ in range(120):
            mid = (low+high)/2
            if defect(mid) < gap:
                low = mid
            else:
                high = mid
        assert low > rational("1e-22") and defect(low) < gap
        if name in reported:
            assert low > rational(reported[name][index])
        print(name, "radius", float(radius+width), "cavity volume >", float(low.lower()),
              "dual kernel L1 <", float(signed_kernel_norm.upper()), flush=True)


class MeridianValues:
    """Map exterior rings to a rationally rotated frame in the X1=X2 plane."""
    def __init__(self, evaluator, graph, t, abscissa, half_angle, radius):
        self.evaluator = evaluator
        t, abscissa, angle = rational(t), rational(abscissa), rational(half_angle)
        trial = chebyshev(graph,arb(1),t*t)
        assert (abs(abscissa-trial)+rational("4.0e-8"))*(2+t*t).sqrt() < rational("0.000004")
        assert 0 <= t <= 1 and abscissa+radius < rational("0.5")
        self.co = float((1-angle**2)/(1+angle**2))
        self.si = float(2*angle/(1+angle**2))
        self.x, self.z = float(arb(2).sqrt()*abscissa), float(t*abscissa)

    def interval(self, x, u, z):
        d = x-float(CENTER)
        axial = self.x+self.co*d-self.si*z
        vertical = self.z+self.si*d+self.co*z
        # Only the exterior readings use the chamber polynomial. Its largest
        # Cartesian coordinate exceeds .27 even when the full comparison
        # ball extends farther inward.
        largest = np.maximum((abs(axial)+abs(u))/np.sqrt(2),abs(vertical))
        assert np.min(largest) > .27000001
        low, high = self.evaluator.interval(axial, u, vertical)
        # Positivity at every quadrature point proves it is in the matrix.
        # The azimuthal tail concerns the harmonic cavity field in the ball.
        assert np.min(low) > 3e-12
        return low, high


def distance_to_interval(point, lo, hi):
    return max(arb(0),(lo-point).lower(),(point-hi).lower())


def label_directions(radii, body):
    which = AXES[2 if body else 1]
    P = [radii[which]*j/arb(sum(which)).sqrt() for j in which]
    cutoff = rational("0.065001" if body else "0.043001")
    ratio = rational("0.50" if body else "0.30")
    root2,root3 = arb(2).sqrt(),arb(3).sqrt()
    end = rational("0.404")
    assert radii[AXES[0]] < end
    stack = [(0,0,0,0)]
    cells, level = 0, 0
    while stack:
        ix,iy,iz,k = stack.pop()
        cells += 1
        level = max(k,level)
        step = end / 2**k
        x,y,z = [i*step for i in (ix,iy,iz)]
        if y > x+step or z > y+step:
            continue
        if (body and z > ratio*(x+step)) or (not body and z+step < ratio*x):
            continue
        dist = min((radii[AXES[0]]-x).upper(),(radii[AXES[1]]-(x+y)/root2).upper(),
                   (radii[AXES[2]]-(x+y+z)/root3).upper())
        if dist < 0:
            continue
        a = sum(distance_to_interval(p,l,l+step)**2 for p,l in zip(P,(x,y,z))).sqrt()
        if a > 0 and (1+KAPPA)*a-(1-KAPPA)*dist**2/a > 2*cutoff:
            continue
        assert k < 15, (which,ix,iy,iz,k)
        stack.extend((2*ix+i,2*iy+j,2*iz+l,k+1) for i,j,l in product(range(2),repeat=3))
    print(which,"excluded label region up to distance",float(cutoff),"boxes",cells,
          "maximum level",level,flush=True)


def radial_point(graph, y, z):
    trial = chebyshev(graph,y*y,z*z) + arb(0,rational("4.0e-8"))
    return trial, trial*y, trial*z


def meridian_orbits(graph, radii):
    face, body = (tuple(radii[d]*j/arb(sum(d)).sqrt() for j in d) for d in AXES[1:])
    small = radial_point(graph,arb(1),rational("0.24"))
    large = radial_point(graph,arb(1),rational("0.53"))
    stations = [(face, rational("0.043001")), (small, rational("0.044004")),
                (large, rational("0.049004")), (body, rational("0.065001"))]
    surface = [radial_point(graph,arb(i)/4,arb(j)/4) for i in range(5) for j in range(i+1)]
    numeric = np.array(surface,dtype=float)
    end = rational("0.404")
    root2,root3 = arb(2).sqrt(),arb(3).sqrt()

    def cover(family, tests, ratio_side=None):
        # For the two-point exclusions, projection to X1=X2 reduces all
        # distances to the stations and increases distance to the boundary.
        paired = family in ("projected","two-small")
        stack = [(0,0,0)]
        count, level = 0, 0
        while stack:
            ia,ib,k = stack.pop()
            count += 1
            level = max(level,k)
            if paired and ib > ia+1:
                continue
            step = end/2**k
            a, b = ia*step, ib*step
            if ratio_side == "low" and b > rational("0.27")*(a+step):
                continue
            if ratio_side == "high" and b+step < rational("0.60")*a:
                continue
            if paired:
                lo = (a,b,b) if family=="two-small" else (a,a,b)
                widths = (step,step,step)
            else:
                lo = tuple(a*i for i in family)
                widths = tuple(step*i for i in family)
            x,y,z = lo
            dist = min((radii[AXES[0]]-x).upper(),(radii[AXES[1]]-(x+y)/root2).upper(),
                       (radii[AXES[2]]-(x+y+z)/root3).upper())
            if dist < 0:
                continue
            # The floating calculation only selects a boundary point. Bound
            # its distance to every label in this box by interval arithmetic.
            mid = np.array([float(l+w/2) for l,w in zip(lo,widths)])
            j = np.argmin(np.sum((numeric-mid)**2,axis=1))
            dist = min(dist, sum((abs(p-l-w/2)+w/2)**2
                                 for p,l,w in zip(surface[j],lo,widths)).sqrt().upper())
            for index in tests:
                P, cutoff = stations[index]
                gap = sum(distance_to_interval(p,l,l+w)**2
                          for p,l,w in zip(P,lo,widths)).sqrt()
                if gap > 0 and (1+KAPPA)*gap-(1-KAPPA)*dist**2/gap > 2*cutoff:
                    break
            else:
                assert k < 18, (family,tests,ia,ib,k)
                stack.extend((2*ia+i,2*ib+j if paired else 0,k+1)
                             for i in (0,1) for j in ((0,1) if paired else (0,)))
        print("label exclusions",family,tests,ratio_side,"boxes",count,"maximum level",level,flush=True)

    for family in AXES:
        cover(family,(1,))
        cover(family,(2,))
    cover("projected",(0,2))
    cover("projected",(1,3))
    cover("two-small",(1,))
    cover("projected",(1,2),"low")
    cover("projected",(1,2),"high")


def main():
    ctx.prec = 145
    rings = parameters()
    table = np.array([moments(p,s) for p,s in rings],dtype=object).transpose(1,0,2)
    etas = [(exact(p)**2 + exact(s)**2*(1-exact(p)**2)).sqrt() for p,s in rings]
    tails = [geometric_tail(eta,WORK+1) for eta in etas]
    integral = ResidualIntegral()
    graph = np.load(DATA,allow_pickle=False)["g"].astype(object)
    with TemporaryDirectory(dir=HERE) as tmp:
        evaluator = Values(tmp,sharp=True)
        check_cap(evaluator,table,integral,rings,tails,rational("0.043"),False,"face")
        check_cap(evaluator,table,integral,rings,tails,rational("0.065"),True,"body")
        check_cap(evaluator,table,integral,rings,tails,rational("0.064"),True,"body tighter")
        # Moving the first measuring plane outward avoids a nearly singular
        # Newton kernel at the axial center of the tangent plane.
        shifted = [(p or Fraction(3, 100), s) for p, s in rings]
        shifted_table = table.copy()
        shifted_tails = tails.copy()
        for j, ((p, s), old) in enumerate(zip(shifted, rings)):
            if (p, s) != old:
                shifted_table[:,j] = moments(p, s)
                eta = (exact(p)**2 + exact(s)**2*(1-exact(p)**2)).sqrt()
                shifted_tails[j] = geometric_tail(eta, WORK+1)
        for name, radius, body, budget in (("face shifted", ".055", False, "1e-11"),
                                           ("body shifted", ".075", True, "1e-14")):
            check_cap(evaluator,shifted_table,integral,shifted,shifted_tails,rational(radius),
                      body,name,mass_budget=rational(budget))
        for t, a, tilt, d in [("0.18","0.344440657","0.0229245","0.0435"),
                              ("0.24","0.34364957","0.03184","0.044"),
                              ("0.38","0.34072277","0.05748","0.046"),
                              ("0.53","0.33553579","0.09587","0.049"),
                              ("0.64","0.330087783","0.1334434","0.051"),
                              ("0.72","0.325149158","0.1664366","0.054"),
                              ("0.80","0.319363294","0.2042816","0.0565")]:
            oriented = MeridianValues(evaluator,graph,t,a,tilt,rational(d))
            check_cap(oriented,table,integral,rings,tails,rational(d),False,"meridian "+t)
    radii = support_radii(graph)
    assert rational("0.488491616") < CENTER < rational("0.488491555")+rational("0.000001")
    assert radii[AXES[2]] < rational("0.522104") < radii[AXES[2]] + rational("0.000001")
    label_directions(radii,False)
    label_directions(radii,True)
    meridian_orbits(graph,radii)


if __name__ == "__main__":
    main()
