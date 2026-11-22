# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Run the checker on every interval or patch of a config, several at a time, and collect the certificates.
usage: iv_checkall.py CONFIG.json [PROCESSES]        (bookkeeping only; the checkers decide)"""
import sys, os, json, subprocess
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
cfgfile = sys.argv[1]
P = int(sys.argv[2]) if len(sys.argv) > 2 else 8
cfg = json.load(open(cfgfile))
D = cfg["dir"]
two = "patches" in cfg
items = [dict(cfg.get("defaults", {}), **x) for x in cfg["patches" if two else "intervals"]]


def one(x):
    name = x["name"]
    if two:
        cmd = ["iv2_check.py", "%s/%s.json" % (D, name), "%s/%s_n%%05d.json" % (D, name), "%s/%s_A.json" % (D, name)]
        cert = "%s/%s_n_certificate.json" % (D, name)
    else:
        cmd = ["iv_check.py", "%s/%s.json" % (D, name), "%s/%s_n%%03d.json" % (D, name), "%s/%s_A.json" % (D, name)]
        cert = "%s/%s_n_certificate.json" % (D, name)
    if os.path.exists(cert):
        os.remove(cert)
    q = subprocess.run([sys.executable] + cmd, capture_output=True, text=True)
    line = (q.stdout.strip().splitlines() or [q.stderr.strip()[-600:]])[-1 if q.returncode else 0]
    ok = q.returncode == 0 and os.path.exists(cert)
    return name, ok, line, (json.load(open(cert)) if ok else None)


certs = []
with ThreadPoolExecutor(P) as ex:
    for name, ok, line, c in ex.map(one, items):
        print(name, "CERTIFIED" if ok else "NOT CERTIFIED", line[:300], flush=True)
        if ok:
            certs.append(dict(name=name, **c))
json.dump(certs, open(cfgfile.replace(".json", "_certificates.json"), "w"), indent=1)
print("%d of %d certified" % (len(certs), len(items)))
