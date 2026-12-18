"""Run every check of the paper and print one line per check. Exit status 1 if any fails.

  python main.py           run all checks
  python main.py --table   rewrite TABLE.md from the register
"""
import os
import sys
import time
import traceback
import warnings

# numpy 2.2 with Apple's Accelerate can raise spurious floating-point flags inside matmul; the float
# checks below carry their own tolerances and residuals, so these warnings are silenced.
warnings.filterwarnings("ignore", message=".*encountered in matmul", category=RuntimeWarning)

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import registry  # noqa: E402
from registry import CHECKS, Fail, need, check, where_in_tex  # noqa: E402
import s1_intro, s2_setup, s3_p5, s4_p2, s5_p1, s6_one, s7_lean  # noqa: E402,F401

TABLE = os.path.join(registry.CHECKS_DIR, "TABLE.md")


@check("M.1", "every row of TABLE.md names a snippet that is printed in paper.tex")
def meta_snippets():
    missing = [(c.cid, s) for c in CHECKS for _, _, s in c.rows if where_in_tex(s) < 0]
    need(not missing, f"not found in paper.tex: {missing[:5]}")
    return f"{sum(len(c.rows) for c in CHECKS)} rows, all found"


@check("M.2", "TABLE.md is the table generated from these checks")
def meta_table():
    with open(TABLE, encoding="utf-8") as fh:
        need(fh.read() == registry.table_markdown(), "TABLE.md is out of date: run python main.py --table")
    return "up to date"


def main():
    if "--table" in sys.argv:
        with open(TABLE, "w", encoding="utf-8") as fh:
            fh.write(registry.table_markdown())
        print("wrote", TABLE)
        return 0
    only = [a for a in sys.argv[1:] if not a.startswith("-")]
    npass = nfail = 0
    t0 = time.time()
    for c in CHECKS:
        if only and not any(c.cid.startswith(o) for o in only):
            continue
        t = time.time()
        try:
            detail = c.fn() or ""
            status = "PASS"
            npass += 1
        except Fail as e:
            status, detail = "FAIL", str(e)
            nfail += 1
        except Exception:
            status, detail = "FAIL", "error: " + traceback.format_exc().strip().splitlines()[-1]
            nfail += 1
        print(f"{c.cid:<6} {status}  {c.what}  [{detail}] ({time.time() - t:.1f} s)", flush=True)
    print(f"\n{npass} passed, {nfail} failed, {npass + nfail} checks in {time.time() - t0:.0f} s")
    return 1 if nfail else 0


if __name__ == "__main__":
    sys.exit(main())
