"""Rebuild or compare a sorted per-node input and receipt manifest. Use Python without -O.

Legacy receipts contain exact profile mean squares and inverse filenames.
Modern receipts also identify the two inputs by digest. A new manifest fixes
the current inputs for future comparisons; it cannot establish how a legacy
receipt was originally generated.
"""
import argparse
import csv
from fractions import Fraction
import hashlib
import io
import json
from pathlib import Path

import iv_family

ROOT = Path(__file__).resolve().parent
GROUPS = ("c1", "c2", "c3", "c3b", "c4", "col25", "q1")
COLUMNS = ("group", "piece", "node", "specification", "inverse", "profile", "receipt", "original_dual_hash")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rows():
    for group in GROUPS:
        pieces = json.loads((ROOT / "iv" / (group + "_certificates.json")).read_bytes())
        for piece in pieces:
            name = piece["name"]
            folder = ROOT / "iv" / group
            spec_data = (folder / (name + ".json")).read_bytes()
            spec = json.loads(spec_data)
            sp_sha = sha(spec_data)
            inverse = folder / (name + "_A.npz")
            inv_sha = sha(inverse.read_bytes())
            if "grid" in spec:
                grid = spec["grid"]
                points = [(i, j) for i in grid["sigma1"] for j in grid["sigma2"]]
            else:
                points = spec["nodes"]
            for index, point in enumerate(points):
                if "grid" in spec:
                    a, b = map(Fraction, point)
                    profile = iv_family.rounded(iv_family.family2(spec["family2"], a, b))
                    area, ratio = iv_family.targets2(spec["family2"], Fraction(spec["b"]), a, b)
                    node_parameter = ",".join(point)
                    suffix = f"_n{index:05d}.json"
                else:
                    profile = list(map(Fraction, point["coeffs"]))
                    area, ratio = Fraction(point["area"]), Fraction(point["ratio"])
                    node_parameter = point["s"]
                    suffix = f"_n{index:03d}.json"
                path = folder / (name + suffix)
                data = path.read_bytes()
                receipt = json.loads(data)
                fingerprint = iv_family.profile_sha(profile)
                assert receipt["done"] and receipt["inverse_file"] == inverse.name, path
                assert receipt["s"] == node_parameter and receipt["b"] == spec["b"], path
                assert Fraction(receipt["area"]) == area and Fraction(receipt["ratio"]) == ratio, path
                assert receipt["strip"] == spec["strip"] and receipt["settings"] == spec.get("settings", {}), path
                assert Fraction(receipt["mean_square"]) == profile[0]**2 + sum(x*x for x in profile[1:])/2, path
                assert receipt.get("profile_sha", fingerprint) == fingerprint, path
                assert receipt.get("inverse_sha", inv_sha) == inv_sha, path
                dual = int("profile_sha" in receipt and "inverse_sha" in receipt)
                yield group, name, index, sp_sha, inv_sha, fingerprint, sha(data), dual


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write a new TSV; default verifies the bundled TSV")
    args = parser.parse_args()
    buffer = io.StringIO()
    writer = csv.writer(buffer, delimiter="\t", lineterminator="\n")
    writer.writerow(COLUMNS)
    count = hashes = 0
    for row in rows():
        writer.writerow(row)
        count += 1
        hashes += row[-1]
    assert count == 22576 and hashes == 202, (count, hashes)
    data = buffer.getvalue().encode()
    if args.write:
        args.write.write_bytes(data)
    else:
        assert data == (ROOT / "node-bindings.tsv").read_bytes()
    print(f"{count} nodes, {hashes} original dual hashes, SHA256 {sha(data)}")


if __name__ == "__main__":
    main()
