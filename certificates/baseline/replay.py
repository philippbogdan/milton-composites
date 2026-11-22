"""Run the manuscript's finite certificates, including the inputs to the final spatial strip."""
from pathlib import Path
import subprocess
import sys


CHECKS = (
    "p04.py",
    "p07/optical.py",
    "p07/certify_star_solid.py",
    "p12.py",
    "p13obstruction/verify.py",
    "p14translation/certificate.py",
    "p14sections/sections.py",
    "p14planar/check.py",
    "p14sections/last_strip.py",
)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The certificate programs require Python assertions.")
    directory = Path(__file__).resolve().parent
    for name in CHECKS:
        print(f"Checking {name}", flush=True)
        subprocess.run([sys.executable, "-B", str(directory / name)], check=True)
    print(f"Passed all {len(CHECKS)} certificate programs.")
