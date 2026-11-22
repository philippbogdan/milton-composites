"""Interior shear intervals from the twofold spatial and tenfold planar cells."""

from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path


PLANAR_FILE = "planar_inward_tenfold.npz"
SPATIAL_FILE = "spatial_inward_cells.npz"
# Each box contains both effective moduli of a single rotation aggregate.
PLANAR = {
    "high_0.06": ("4.092573","4.099592","3.171114","3.177152"),
    "high_0.15": ("3.935136","3.941943","3.137563","3.143106"),
    "high_0.25": ("3.608016","3.614523","3.053858","3.058916"),
    "high_0.3": ("3.487897","3.493812","3.013697","3.018456"),
    "high_0.35": ("3.424261","3.430049","2.983295","2.988044"),
    "high_0.5": ("3.242683","3.250120","2.924442","2.930013"),
    "high_0.7": ("3.069143","3.080430","2.840126","2.848277"),
    "high_1": ("2.920631","2.935874","2.735033","2.747017"),
    "opp_up_-0.9": ("2.412038","2.416126","3.140601","3.146298"),
    "opp_up_-1.2": ("2.568734","2.575048","2.983855","2.990982"),
    "opp_up_-1.6": ("3.962876","3.993380","2.136082","2.146637"),
    "opp_up_-2.2": ("4.101653","4.133686","2.111598","2.122374"),
    "opp_up_-3": ("4.111761","4.145121","2.112096","2.123333"),
    "opp_lo_0": ("4.176304","4.183687","2.031263","2.033501"),
    "opp_lo_0.2": ("3.845309","3.873699","2.062053","2.070822"),
    "opp_lo_0.4": ("3.111160","3.142327","2.175418","2.192291"),
    "opp_lo_0.6": ("2.705945","2.734500","2.257467","2.276928"),
    "opp_lo_0.8": ("2.547309","2.577415","2.293514","2.315341"),
    "opp_lo_1.1": ("2.464328","2.495092","2.312185","2.332525"),
    "opp_lo_2": ("2.405911","2.437395","2.318125","2.337501"),
}
# Source file, hydrostatic enclosure, one-sided shear and number of trial nodes per axis.
# The h2lA cells test a shear ceiling; h2uB cells test a shear floor.
SPATIAL = {
    "h2lA_cK-0.86": ("1.41923036","1.41997930","1.40377089",32,
                     "bc52dcff300448242b47c583cbf691706ae71ccbdef39351e7e48902a544ff6b"),
    "h2lA_cK-0.95": ("1.42596051","1.42688492","1.40883263",64,
                     "08e7a7681700169c7fed78bcab28e902773d1d370a5f7a304ce241b82e20796b"),
    "h2lA_cK-1.1": ("1.43008156","1.43179540","1.41353943",32,
                     "78e310b71c1d21541e0036135777d1e4b0071de96e7f95933a2f7a152d77419a"),
    "h2lA_cK-1.3": ("1.43349575","1.43535875","1.41731815",32,
                     "ddf1579a32c02cdd93703ac79228c79d92892d67f1a2648589504fce9f67dbb0"),
    "h2uB_cK0.95": ("1.42612002","1.42664612","1.41515962",64,
                    "188f985f7759b2da591a79dcbfd9191b27bf6833a67da304bb6487c0b38dc656"),
    "h2uB_cK1.05": ("1.41979699","1.42089500","1.41001198",32,
                    "87a23cd7b12b055535e0eff01079b7040434c3663263432559fd4da8aec75b24"),
    "h2uB_cK1.2": ("1.41699306","1.41842775","1.40718163",32,
                   "dee5801d5d02019dd693c7a8c2677baa35085a3e43738348e2dcc4013f0f6a3d"),
}
# A second geometry on the same integer data, interpolating the unnormalized coating measure.
REFINED = {
    "h2lA_cK-0.86": ("1.41932915","1.41951561","1.40330419"),
    "h2lA_cK-0.95": ("1.42556179","1.42591256","1.40789855"),
    "h2lA_cK-1.1": ("1.42945678","1.42986425","1.41150223"),
    "h2lA_cK-1.3": ("1.43245617","1.43288923","1.41467326"),
    "h2uB_cK0.95": ("1.42680208","1.42700149","1.41571837"),
    "h2uB_cK1.05": ("1.42102394","1.42128999","1.41106801"),
    "h2uB_cK1.2": ("1.41837286","1.41872135","1.40841743"),
}


def spatial_boxes():
    for name, row in SPATIAL.items():
        yield name, row[:3]
    yield from REFINED.items()


@lru_cache(maxsize=2)
def planar_recipes(ordered):
    from finite_staircase_sections import edge
    from verify_aligned_honeycomb_edge import attained_with_tiles
    from verify_planar_rank_two_cells import mixture_recipes
    from verify_planar_tenfold_cells import BOXES

    phases = ((F(1), F(1)), (F(10), F(10))) if ordered else ((F(10), F(1)), (F(1), F(10)))
    edges = [edge(2, a, b, F(1, 2), statistic=attained_with_tiles, certified_cells=True)
             for a, b in (phases, phases[::-1])]
    paths = []
    for upper in (False, True):
        rows = [box for name, box in PLANAR.items() if ordered == name.startswith("high_")
                and upper != name.startswith("opp_lo_")]
        if ordered:
            rows += [box for name, box in BOXES.items() if upper != name.startswith("lower")]
        boxes = [tuple(map(F, row)) for row in rows]
        for k, low, high in edges:
            shear = high if upper else low
            boxes.append((k, k, shear, shear))
        paths.append(mixture_recipes(boxes, upper, allow_decreasing=not ordered))
    return paths


@lru_cache(maxsize=None)
def direct(dimension, ordered, bulk):
    if dimension == 2:
        from verify_planar_rank_two_cells import direct_band
        return direct_band(bulk, *planar_recipes(ordered))
    from spatial_support_sections import grain_witness, ordinary_band
    lo, hi = ordinary_band(bulk)
    for name, row in spatial_boxes():
        upper = name.startswith("h2uB")
        value = grain_witness(bulk, row[:3], upper)
        if upper:
            hi = max(hi, value)
        else:
            lo = min(lo, value)
    return lo, hi


@lru_cache(maxsize=3)
def knots(dimension, ordered):
    if dimension == 2:
        ends = {F(31, 13), F(130, 31)}
        rows = [row for name, row in PLANAR.items() if ordered == name.startswith("high_")]
    else:
        from spatial_support_sections import ordinary_knots
        ends = {k for k, _, _ in ordinary_knots()}
        rows = [row for _, row in spatial_boxes()]
    ends.update(F(x) for row in rows for x in row[:2])
    return [(k, *direct(dimension, ordered, k)) for k in sorted(ends)]


@lru_cache(maxsize=None)
def section(dimension, ordered, bulk):
    from finite_staircase_sections import angular_join, at_bulk
    low, high = direct(dimension, ordered, bulk)
    points = knots(dimension, ordered)
    for left, right in zip(points, points[1:]):
        if left[0] <= bulk <= right[0]:
            for a, b in ((left, right), (right, left)):
                low = min(low, at_bulk(dimension, a[:2], b[:2], bulk))
                high = max(high, at_bulk(dimension, (a[0], a[2]), (b[0], b[2]), bulk))
            if dimension == 3:
                for index, nodes in enumerate(spatial_anchors()):
                    values = [shear for k, shear in nodes if k == bulk]
                    for i, a in enumerate(nodes):
                        for b in nodes[i+1:]:
                            if a[0] < bulk < b[0]:
                                values.extend((angular_join(3, a, b, bulk)[index],
                                               angular_join(3, b, a, bulk)[index]))
                    if index:
                        high = max(high, *values)
                    else:
                        low = min(low, *values)
            return low, high
    raise ValueError("Bulk outside the physical interval")


@lru_cache(maxsize=1)
def spatial_anchors():
    result = []
    for upper in (False, True):
        bulks = {F(24, 17), F(36, 25)}
        for name, row in spatial_boxes():
            if upper == name.startswith("h2uB"):
                bulks.add(F(row[1 if upper else 0]))
        result.append([(k, direct(3, True, k)[int(upper)]) for k in sorted(bulks)])
    return result


def import_geometries():
    """Rebuild both local integer archives from the two independent sets of source cells."""
    from hashlib import sha256
    import numpy as np
    from verify_planar_tenfold_cells import save_cells
    from verify_spatial_support_cells import quantize

    here = Path(__file__).resolve().parent
    partner = here.parent/"milton-14-clean-fable"/"tools"
    sources = {}
    for name in PLANAR:
        direction, tag = name.rsplit("_", 1)
        if direction == "high":
            group = "a" if tag in ("0.5", "0.7") else "c" if tag == "1" else "b"
            sources[name] = ("c10Bm2"+group+"_cK"+tag, 10)
        else:
            upper = direction == "opp_up"
            sources[name] = (("o10A2" if upper else "o10B2")+"_cK"+tag, 1 if upper else 10)
    save_cells(partner/"runs_xpu2d", sources=sources, destination=PLANAR_FILE, prefix="")
    records = {}
    for name, row in SPATIAL.items():
        source = partner/"runs_xpu3d"/(name+".npz")
        assert sha256(source.read_bytes()).hexdigest() == row[-1]
        for suffix, values in zip(("density", "atoms", "mass"), quantize(source)):
            records[name+"_"+suffix] = values
    archive = here/SPATIAL_FILE
    temporary = archive.with_suffix(".new.npz")
    np.savez_compressed(temporary, **records)
    temporary.replace(archive)


def check_geometry(name):
    if name in PLANAR:
        from verify_graded_twofold import conforming_bounds
        from verify_planar_opposed_cells import tensor
        from verify_planar_rank_two_cells import pixel_tensor
        opposed = name.startswith("opp_")
        local = tensor if opposed else pixel_tensor
        (kl, ku), (ml, mu) = conforming_bounds(lambda strain: local(name, strain, 10, PLANAR_FILE),
                                               1, 2e-4 if opposed else 2e-5, contrast=10)
        a, b, c, d = map(float, PLANAR[name])
        assert a < kl <= ku < b and c < ml <= mu < d
    else:
        import numpy as np
        from verify_spatial_support_elasticity import voxel_energies
        refined = name.endswith("_refined")
        source_name = name.removesuffix("_refined")
        a, b, shear = REFINED[source_name] if refined else SPATIAL[source_name][:3]
        n = 64 if refined else SPATIAL[source_name][3]
        with np.load(Path(__file__).with_name(SPATIAL_FILE)) as archive:
            data = tuple(archive[source_name+"_"+s] for s in ("density", "atoms", "mass"))
        hard = source_name.startswith("h2lA")
        kl, ku, m = voxel_energies(data, hard, refined, n=n, lower_shear=not hard)
        assert float(a) < kl <= ku < float(b)
        assert m < float(shear) if hard else m > float(shear)
    print("Verified", name, flush=True)


def comparison(dimension, ordered, k):
    if dimension == 3:
        from finite_staircase_sections import shifted
        from planar_translation_vertices import inverse_shift
        from verify_envelope import shear_envelope
        shifts = shear_envelope(inverse_shift(F(1, 2), F(1), F(2), k))
        return tuple(shifted(F(1, 2), F(1), F(2), value) for value in shifts)
    if ordered:
        from verify_planar_tenfold_cells import outer
        return outer(k)
    return 5*(887*k-1679)/(2257*k-4435), 10*(4030-7*k)/(3557*k+4030)


def check_sections():
    from verify_planar_tenfold_cells import coverage
    left, right = F(24, 17), F(36, 25)
    for dimension, ordered, start, end, target in (
        (2, True, F(2651, 806), F(130, 31), F(".855")),
        (2, False, F(31, 13), F(130, 31), F(".714")),
        (2, False, F(4573, 1612), F(6031, 1612), F(".73")),
        (3, True, left, right, F(".578")),
        (3, True, (3*left+2*right)/5, (2*left+3*right)/5, F(".6165")),
    ):
        inside = lambda k: section(dimension, ordered, k)
        outside = lambda k: comparison(dimension, ordered, k)
        count = coverage(start, end, target, grid=knots(dimension, ordered),
                         inside=inside, comparison=outside)
        print(dimension, "ordered" if ordered else "opposed", "coverage >", target, "on", count,
              "rational subintervals", flush=True)
    from finite_staircase_sections import attainable_interval
    for d, ordered, phases, k, low, high, share in (
        (2, True, ((1, 1), (10, 10)), F(2651, 806), "2.193761", "2.938910", ".8551"),
        (2, False, ((10, 1), (1, 10)), F(2651, 806), "2.139140", "2.489513", ".7369"),
        (3, True, ((1, 1), (2, 2)), F(606, 425), "1.40819511", "1.41480718", ".6576"),
    ):
        ol, oh = comparison(d, ordered, k)
        il, ih = attainable_interval(d, *phases, F(1, 2), k, certified_cells=True)
        assert ol < il <= F(low) < F(high) <= ih < oh
        assert ih-il > F(share)*(oh-ol)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--sections"]:
        check_sections()
    elif sys.argv[1:] == ["--import"]:
        import_geometries()
    else:
        for cell in sys.argv[1:] or [*PLANAR, *SPATIAL, *(name+"_refined" for name in REFINED)]:
            check_geometry(cell)
