# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint>=0.7"]
# ///
"""Certify cavity covers, orbit exclusions and mirror sections in a cubic cell."""
from itertools import product

import numpy as np
from flint import arb, ctx

from certify_cavity_locations import AXES, chebyshev, support_radii
from certify_physical_obstacle import DATA, rational


def ordered_positive(point):
    # Order interval coordinates without a convention for near-ties.
    high = max(x.upper() for x in point)
    low = max(x.lower() for x in point)
    largest = low.union(high)
    smallest = min(x.lower() for x in point).union(min(x.upper() for x in point))
    return largest, sum(point) - largest - smallest, smallest


def inscribed_disk(graph, top, radius):
    """A regular polygon in the plane contains the required full disk."""
    root2, root3, root6 = (arb(i).sqrt() for i in (2, 3, 6))
    sides = 48
    circumradius = radius / (arb(1)/sides).cos_pi()
    for j in range(sides):
        angle = arb(2*j) / sides
        h = circumradius * angle.cos_pi() / root2
        v = circumradius * angle.sin_pi() / root6
        point = [top/root3 + h + v, top/root3 - h + v, top/root3 - 2*v]
        x, y, z = ordered_positive(point)
        assert z > 0
        outer = chebyshev(graph, (y/x)**2, (z/x)**2)
        assert x < outer - rational("4e-8")


def boundary_samples(graph):
    samples = []
    for i in range(17):
        for j in range(i + 1):
            y, z = arb(i)/16, arb(j)/16
            x = chebyshev(graph, y*y, z*z) + arb(0, rational("4e-8"))
            samples.append((x, y*x, z*x))
    return samples, np.array(samples, dtype=float)


def verify_cap(graph, radii, samples, numeric, kappa, spec):
    name, bottom, top, radius, tangent_scale, ratio, projection, mass_bound = spec
    bottom, top, radius, e, ratio, projection = map(
        rational, (bottom, top, radius, tangent_scale, ratio, projection))
    normal_scale = 1 - kappa / (1 - 2*kappa/(1-e))
    h = normal_scale
    assert 0 < e < h < 1
    inscribed_disk(graph, top, radius)
    root2, root3 = arb(2).sqrt(), arb(3).sqrt()
    axial, face, pole = (radii[direction] for direction in AXES)
    depth = (pole - bottom).upper()
    extent = rational(".404")
    stack = [(0, 0, 0, 0)]
    visits = 0
    deepest = 0
    while stack:
        i, j, k, level = stack.pop()
        visits += 1
        deepest = max(deepest, level)
        step = extent / 2**level
        x, y, z = [index*step for index in (i, j, k)]
        if y > x+step or z > y+step:
            continue
        clearance = min((axial-x).upper(), (face-(x+y)/root2).upper(),
                        (pole-(x+y+z)/root3).upper())
        if clearance < 0:
            continue
        # Upper axial projection over every sign choice we want to exclude.
        # A nonpositive coordinate gives the first bound. The second
        # excludes low projections. A positive octant site with small
        # coordinate ratio may attain the full third bound.
        sum_upper = (x+y+z+3*step)/root3
        bad_projection = max(((x+y+2*step-z)/root3).upper(),
                             min(sum_upper.upper(), projection.upper()))
        if not z > ratio*(x+step):
            bad_projection = sum_upper.upper()
        gap = max(arb(0), (pole - bad_projection - depth).lower())
        transverse = max(arb(0), ((x-z-step)/root2 - radius).lower())
        demand = h*(gap**2-depth**2) + e*(transverse**2-radius**2)
        if demand > (1-kappa)*clearance**2:
            continue
        mid = [a+step/2 for a in (x, y, z)]
        nearest = int(np.argmin(np.sum((numeric-np.array(mid,dtype=float))**2, axis=1)))
        cap = sum((abs(q-c)+step/2)**2 for q,c in zip(samples[nearest],mid))
        if demand > (1-kappa)*cap:
            continue
        assert level < 18, (name, i, j, k, level)
        stack.extend((2*i+a, 2*j+b, 2*k+c, level+1)
                     for a,b,c in product((0, 1), repeat=3))
    volume = arb.pi() * (e*radius)**2 * h*(top-bottom)
    assert volume > rational(mass_bound)
    print(name, "boxes", visits, "depth", deepest, "image radius", e*radius,
          "axial length", h*(top-bottom), "mass per octant >", float(volume.lower()),
          "all eight >", float((8*volume).lower()), flush=True)
    return volume


def endpoint_orbits(graph, radii, samples, numeric, kappa, axial_endpoint):
    root2, root3 = arb(2).sqrt(), arb(3).sqrt()
    axial, face, body = (radii[direction] for direction in AXES)
    def meridian(ratio):
        ratio = rational(ratio)
        x = chebyshev(graph, arb(1), ratio**2) + arb(0, rational("4e-8"))
        return (x, x, ratio*x)
    tests = {
        "face": [((face/root2, face/root2, arb(0)), rational(".043001"))],
        "body": [((body/root3,)*3, rational(".064001"))],
        "middle": [(meridian(".24"), rational(".044004")),
                   (meridian(".53"), rational(".049004"))],
    }
    e = rational(".26")
    h = 1 - kappa / (1 - 2*kappa/(1-e))
    assert h > e and 0 < e
    def square_lower(x):
        return max(arb(0), abs(x).lower())**2
    # The tilted test has rank one. Its direction need not be the exact
    # supporting normal since t is itself on the true outer boundary.
    tilt = rational(".47")
    norm = (1+2*tilt**2).sqrt()
    rank_scale = (1-3*kappa)/(1-2*kappa)
    body_e = rational(".34")
    body_h = 1 - kappa / (1 - 2*kappa/(1-body_e))
    assert rank_scale > body_h > body_e > 0
    v = rational(".75")
    pole_x = chebyshev(graph, v*v, v*v) + arb(0, rational("4e-8"))
    pole_projection = pole_x*(1+2*tilt*v)/norm
    body_cut = rational(".252")
    assert rank_scale*pole_projection**2 > (1-kappa)*axial**2
    assert body_h*body**2 > (1-kappa)*axial**2
    rho_root = (1-3*kappa).root(3)
    pressure_gain = 8*kappa**2/(3*rho_root)
    assert kappa < rho_root/2 and pressure_gain < 1-kappa
    extent = rational(".404")
    for name, observations in tests.items():
        stack = [(0, 0, 0)]
        visits = deepest = 0
        while stack:
            i, j, level = stack.pop()
            visits += 1
            deepest = max(deepest, level)
            step = extent / 2**level
            a = (i*step).union((i+1)*step)
            if name == "face":
                b = arb(0)
            elif name == "body":
                b = a
            else:
                b = (j*step).union((j+1)*step)
                if b < rational(".27")*a or b > rational(".60")*a:
                    continue
            c = (a, a, b)
            clearance = min((axial-a).upper(), (face-root2*a).upper(),
                            (body-(2*a+b)/root3).upper())
            if clearance < 0:
                continue
            mid = np.array([float(v.mid()) for v in c])
            j0 = int(np.argmin(np.sum((numeric-mid)**2, axis=1)))
            d2 = min((clearance**2).upper(),
                     sum(abs(q-v).upper()**2 for q, v in zip(samples[j0], c)).upper())
            budget = (1-kappa)*d2
            if axial_endpoint:
                if h*square_lower(axial-a) + e*(square_lower(a)+square_lower(b)) > budget:
                    continue
            else:
                farthest = (body + (2*a*a+b*b).nonnegative_part().sqrt()).upper()
                delta = d2.sqrt()
                budget -= pressure_gain*delta**3/(delta+farthest)
                if name == "body" and a < body_cut:
                    # Exclude the wrong signs only. A correctly signed
                    # body site below the cutoff is the desired winner.
                    candidate = (a/norm).upper()
                else:
                    candidate = ((a+tilt*(a+b))/norm).upper()
                gap = max(arb(0), (pole_projection-candidate).lower())
                tilted_demand = rank_scale*gap**2
                if name == "body":
                    # At the diagonal itself all wrong sign choices have
                    # projection at most a/sqrt(3). The right sign wins.
                    diagonal_gap = max(arb(0), (body-a/root3).lower())
                    transverse_sq = arb(0)
                else:
                    diagonal_gap = max(arb(0), (body-(2*a+b)/root3).lower())
                    transverse_sq = 2*square_lower(a-b)/3
                if (tilted_demand > budget and rank_scale*diagonal_gap**2 > budget
                        and body_h*diagonal_gap**2 + body_e*transverse_sq > budget):
                    continue
            for point, width in observations:
                dist = sum(square_lower(q-v) for q, v in zip(point, c)).sqrt()
                if dist > width and dist*((1+kappa)*dist-2*width) > budget:
                    break
            else:
                assert level < 20, (name, a, b, d2)
                stack.extend((2*i+di, 2*j+dj, level+1)
                             for di in (0,1) for dj in ((0,1) if name=="middle" else (0,)))
        print("axis" if axial_endpoint else "three body site tests", name, "boxes", visits, "depth", deepest,
              flush=True)
    if not axial_endpoint:
        # Images of the three cyclically permuted stations form an
        # equilateral triangle in the matching body-diagonal cavity.
        transverse = (1-tilt)*arb(2).sqrt()/(arb(3).sqrt()*norm)
        displacement = rank_scale*(pole_projection - body_cut*(1+2*tilt)/norm)
        circumradius = displacement*transverse
        assert circumradius > rational(".02286")
        segment = (rank_scale-body_h)*(body-root3*body_cut)
        cavity_volume = root3*circumradius**2*segment/4
        assert segment > rational(".01361")
        assert cavity_volume > rational("3.0836e-6")
        print("body site coordinate <", body_cut, "physical triangle circumradius >",
              float(circumradius.lower()), "axial segment length >", float(segment.lower()),
              "cavity volume >", float(cavity_volume.lower()), flush=True)
        return
    vertex = h * axial
    assert vertex > rational(".23592")
    assert 4*vertex**3/3 > rational(".01750844")
    print("forced central octahedron axis", vertex, "volume >", float((4*vertex**3/3).lower()))


def independent_axis_orbit(graph, radii, samples, numeric, kappa):
    """Test every sorted label, including generic 48-point orbits."""
    axial, face, body = (radii[direction] for direction in AXES)
    root2, root3 = arb(2).sqrt(), arb(3).sqrt()
    stations = [((face/root2, face/root2, arb(0)), rational(".043001")),
                ((body/root3,)*3, rational(".064001"))]
    for t, width in ((".24", ".044004"), (".53", ".049004")):
        ratio = rational(t)
        outer = chebyshev(graph, arb(1), ratio**2) + arb(0, rational("4e-8"))
        stations.append(((outer, outer, ratio*outer), rational(width)))
    e = rational(".135")
    h = 1-kappa/(1-2*kappa/(1-e))
    rho_root = (1-3*kappa).root(3)
    gain = 8*kappa**2/(3*rho_root)
    assert h > e > 0 and gain < 1-kappa and kappa < rho_root/2
    def positive_lower(v):
        return max(arb(0), v.lower())
    extent = rational(".404")
    stack = [(0, 0, 0, 0)]
    visits = deepest = 0
    while stack:
        i, j, k, level = stack.pop()
        visits += 1
        deepest = max(deepest, level)
        step = extent/2**level
        if j > i+1 or k > j+1:
            continue
        low = [index*step for index in (i, j, k)]
        x, y, z = low
        clearance = min((axial-x).upper(), (face-(x+y)/root2).upper(),
                        (body-(x+y+z)/root3).upper())
        if clearance < 0:
            continue
        axial_cost = h*positive_lower(axial-x-step)**2 + e*(y*y+z*z)
        if axial_cost > (1-kappa)*clearance**2:
            continue
        mid = [c+step/2 for c in low]
        nearest = int(np.argmin(np.sum((numeric-np.array(mid,dtype=float))**2,axis=1)))
        delta2 = min((clearance**2).upper(),
                     sum((abs(q-c)+step/2)**2 for q,c in zip(samples[nearest],mid)).upper())
        delta = delta2.sqrt()
        far = body + sum((c+step)**2 for c in low).sqrt()
        budget = (1-kappa)*delta2 - gain*delta**3/(delta+far)
        if axial_cost > budget:
            continue
        for point, width in stations:
            distance = sum(positive_lower(abs(q-c)-step/2)**2 for q,c in zip(point,mid)).sqrt()
            if not distance > width or not distance*((1+kappa)*distance-2*width) > budget:
                break
        else:
            continue
        assert level < 20, (i,j,k,level)
        stack.extend((2*i+di,2*j+dj,2*k+dk,level+1)
                     for di,dj,dk in product((0,1),repeat=3))
    vertex = h*axial
    volume = 4*vertex**3/3
    assert vertex > rational(".25927")
    assert volume > rational(".0232396")
    print("axial winner cannot supply any of four exterior stations", visits, "boxes, depth",
          deepest, "central vertex >", float(vertex.lower()), "octahedron volume >",
          float(volume.lower()), flush=True)


def mirror_sections(graph, radii, samples, numeric, kappa):
    """Bound octant clearances at every count and classify mirror sections at 45 and 49."""
    axial, face, body = (radii[direction] for direction in AXES)
    root2, root3 = arb(2).sqrt(), arb(3).sqrt()
    stations = [
        ((face/root2, face/root2, arb(0)), rational(".043001")),
        ((body/root3,)*3, rational(".064001")),
    ]
    for ratio, width in ((".24", ".044004"), (".53", ".049004"),
                         (".38", ".046004"), (".38", ".047004")):
        t = rational(ratio)
        x = chebyshev(graph, arb(1), t*t) + arb(0, rational("4e-8"))
        stations.append(((x, x, t*x), rational(width)))
    gain = 8*kappa**2/(3*(1-3*kappa).root(3))
    extent = rational(".404")
    def check_group(name, tests, repeat_large, admitted, projected=False):
        stack = [(0, 0, 0)]
        visits = deepest = 0
        while stack:
            i, j, level = stack.pop()
            visits += 1
            deepest = max(deepest, level)
            if j > i+1:
                continue
            step = extent/2**level
            a = (i*step).union((i+1)*step)
            b = (j*step).union((j+1)*step)
            if admitted(a,b):
                continue
            c = (a,a,b) if repeat_large else (a,b,b)
            clearance = min((axial-a).upper(), (face-(c[0]+c[1])/root2).upper(),
                            (body-sum(c)/root3).upper())
            if clearance < 0:
                continue
            mid = np.array([float(v.mid()) for v in c])
            nearest = int(np.argmin(np.sum((numeric-mid)**2,axis=1)))
            delta2 = min((clearance**2).upper(),
                         sum(abs(q-v).upper()**2 for q,v in zip(samples[nearest],c)).upper())
            budget = (1-kappa)*delta2
            if not projected:
                delta = delta2.sqrt()
                far = body + sum(abs(v).upper()**2 for v in c).sqrt()
                budget -= gain*delta**3/(delta+far)
            for point, width in tests:
                distance = sum(max(arb(0),abs(q-v).lower())**2 for q,v in zip(point,c)).sqrt()
                if distance > width and distance*((1+kappa)*distance-2*width) > budget:
                    break
            else:
                assert level < 22, (name, a, b)
                stack.extend((2*i+di,2*j+dj,level+1) for di,dj in product((0,1),repeat=2))
        print(name, visits, "boxes, depth", deepest, flush=True)

    def low(a,b):
        return a > rational(".215") and b > rational(".002") and b < rational(".27")*a

    def high(a,b):
        return (a > rational(".183") and b > rational(".135")
                and b > rational(".59")*a and b < rational(".97")*a)

    for name, observations, admitted in (("low", [stations[0],stations[2]], low),
                                         ("high", [stations[1],stations[3]], high)):
        check_group("49 two large "+name, observations, True, admitted)
        check_group("49 two small "+name, observations, False, lambda a,b: False)
    # Every sorted site (x,y,z) projects to (a,a,b), a=(x+y)/2, b=z.
    # Both measurements and the clearance constraint weaken on projection.
    for index, height, gap in ((2,".0008",".090"), (3,".075",".002"), (1,".130",None),
                               (4,".039",".0455"), (5,".0375",".043")):
        def separated(a,b):
            return b > rational(height) and (gap is None or a-b > rational(gap))
        check_group("all counts station "+str(index), [stations[index]], True, separated, projected=True)
    assert kappa*rational(".0008") > rational(".000156")
    assert kappa*rational(".075") > rational(".01467")
    assert kappa*rational(".130") > rational(".02543")
    assert kappa*(arb(2)/3).sqrt()*rational(".090") > rational(".01437")
    assert kappa*min(rational(".039"),(arb(2)/3).sqrt()*rational(".0455")) > rational(".00726")
    assert kappa*min(rational(".0375"),(arb(2)/3).sqrt()*rational(".043")) > rational(".00686")
    probe = stations[4][0]
    assert min(2*probe[2], root2*(probe[0]-probe[2])) > rational(".25")
    assert kappa*rational(".002") > rational(".000391")
    assert kappa*rational(".135") > rational(".0264")
    assert kappa*rational(".215") > rational(".04205")
    assert kappa*(rational(".183")**2+rational(".135")**2).sqrt() > rational(".0444")
    transverse = (arb(2)/3).sqrt()
    assert kappa*transverse*rational(".215")*rational(".73") > rational(".0250")
    assert kappa*transverse*rational(".183")*rational(".03") > rational(".000876")
    # At count 45 the face, body and intermediate sites already have
    # two equal largest components. One observation per orbit suffices.
    for point, width, cutoff, equal_body in (
            (*stations[0], ".185", False), (*stations[1], ".131", True),
            (*stations[2], ".185", False)):
        for i in range(512):
            a = rational(cutoff)*arb(2*i+1,1)/1024
            distance = (point[0]-a)*(root3 if equal_body else root2)
            assert distance > width
            assert distance*((1+kappa)*distance-2*width) > (1-kappa)*(axial-a)**2
    assert min(kappa*rational(".185"),root2*kappa*rational(".131")) > rational(".03618")
    central_radius = (3*rational(".149")/(4*arb.pi())).root(3)
    slope = rational(".02617")
    assert central_radius-slope < rational(".302707")
    face_reach = (central_radius**2-slope**2/2).sqrt()-slope/root2
    assert face_reach < rational(".309851")


def verify():
    ctx.prec = 120
    graph = np.load(DATA, allow_pickle=False)["g"].astype(object)
    radii = support_radii(graph)
    samples, numeric = boundary_samples(graph)
    filled = 832 / (778 + 285*arb(17).sqrt())
    kappa = 1 / (12*filled)
    for spec in (
            ("wide", ".5122", ".5168", ".044", ".15", ".50", ".168", "4.0133e-7"),
            ("rim", ".5202", ".5210", ".020", ".14", ".60", ".19", "1.2632e-8"),
            ("far", ".5209", ".5215", ".014", ".03", ".48", ".204", "2.2347e-10")):
        verify_cap(graph, radii, samples, numeric, kappa, spec)
    independent_axis_orbit(graph, radii, samples, numeric, kappa)
    mirror_sections(graph, radii, samples, numeric, kappa)
    for axial_endpoint in (True, False):
        endpoint_orbits(graph, radii, samples, numeric, kappa, axial_endpoint)


if __name__ == "__main__":
    verify()
