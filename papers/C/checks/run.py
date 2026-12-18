"""Run every check: one line per check with PASS or FAIL, then the count. Exit status 1 on any failure."""
import importlib
import os
import sys
import time
import traceback

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from common import REGISTRY, CheckFail  # noqa: E402

MODULES = ["c1_results", "c2_setting", "c3_bound", "c4_frame", "c5_rigid", "c6_closure", "c7_onecell", "c8_moduli"]


def main(argv):
    only = argv[1:]
    for mod in MODULES:
        if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)), mod + ".py")):
            importlib.import_module(mod)
    names = [n for n, _, _ in REGISTRY]
    assert len(names) == len(set(names)), "duplicate check names"
    npass = nfail = 0
    t0 = time.time()
    for name, what, fn in REGISTRY:
        if only and not any(name.startswith(o) for o in only):
            continue
        t = time.time()
        try:
            info = fn()
            print(f"PASS  {name}  [{time.time()-t:.1f}s]  {what}" + (f"  : {info}" if info else ""), flush=True)
            npass += 1
        except CheckFail as e:
            print(f"FAIL  {name}  {what}  : {e}", flush=True)
            nfail += 1
        except Exception:
            print(f"FAIL  {name}  {what}  : exception:\n" + traceback.format_exc(), flush=True)
            nfail += 1
    print(f"\n{npass} passed, {nfail} failed, {npass + nfail} checks, {time.time()-t0:.0f}s", flush=True)
    return 1 if nfail else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
