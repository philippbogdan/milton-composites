"""Run every item (or those named on the command line), one line per item, exit 1 if any fails."""
import sys
import time

from items import ITEMS

want = set(sys.argv[1:])
fails = 0
t_all = time.time()
for ident, fn in ITEMS:
    if want and ident not in want:
        continue
    t0 = time.time()
    try:
        ok, info = fn()
    except Exception as exc:  # a crash is a failure
        ok, info = False, f"error: {exc!r}"
    print(f"{ident:<3} {'PASS' if ok else 'FAIL'}  {info}  [{time.time() - t0:.1f} s]", flush=True)
    fails += not ok
print(f"{'all items pass' if not fails else str(fails) + ' item(s) FAIL'}  [{time.time() - t_all:.0f} s]")
sys.exit(1 if fails else 0)
