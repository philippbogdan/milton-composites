# Reproducibility files for On fourteen problems in the theory of composites

This repository accompanies Philipp Bogdan’s 262-page referee edition dated 21 November 2026. It contains the verification programs, smaller inputs, and commands for the computational results in the article and mathematical supplement. Get the [verification data ZIP](https://github.com/philippbogdan/milton-composites/releases/download/v1.0.0/milton-composites-verification-data.zip) for the large inputs.

## Setup

Use Python 3.12 or newer with assertions enabled. Some runs also need a C compiler or a C++17 compiler with Boost.Multiprecision headers, as noted in [Verification commands](CHECKS.md).

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
```

The optional Problem 13 moment search uses `cvxpy`. Generating the Problem 14 planar quarter-cell plot uses `matplotlib`.

Extract the verification data ZIP into the repository root, keeping its paths. The archive contains the large finite-element enclosure for Problem 5, the saved planar interval data for Problem 7, and the C15 mesh and witness for Problem 14. See [Verification commands](CHECKS.md) for entry points and scope.

```sh
python certificates/p11-stroke/verify.py
python certificates/p12-rubber/verify.py
```

The copyright notice in [LICENSE](LICENSE) applies to the software and its documentation. The article has its own arXiv license.
