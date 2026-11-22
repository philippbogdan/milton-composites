# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Driver for a batch of interval certificates (bookkeeping only).

usage: iv_run.py CONFIG.json plan      write the task list CONFIG_plan.json   (one iv_plan.py per interval)
       iv_run.py CONFIG.json own       write CONFIG_own.json   (a few nodes per interval, each proposing its own inverse)
       iv_run.py CONFIG.json fit       fit the polynomial inverses (run here) and write CONFIG_nodes.json (all nodes)
       iv_run.py CONFIG.json check     run iv_check.py on every interval and collect the certificates
Each task list is run with:  xpu -n NT --cores-only uv run iv_task.py LIST.json '$XPU_TASK' NT
CONFIG.json: {"dir": "iv/NAME", "defaults": {...}, "intervals": [{"name":, "s_c":, "h":, ...}, ...]} with the keys
  strip, settings, nodes, deg, modes, colloc, path, cauchy, invdeg, own (number of nodes that propose an inverse)."""
import sys, os, json, subprocess
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
cfgfile, what = sys.argv[1], sys.argv[2]
cfg = json.load(open(cfgfile))
D = cfg["dir"]; os.makedirs(D, exist_ok=True)
base = cfgfile.replace(".json", "")
ivs = [dict(cfg.get("defaults", {}), **iv) for iv in cfg["intervals"]]


def spec(iv): return "%s/%s.json" % (D, iv["name"])
def rec(iv, tag): return "%s/%s_%s%%03d.json" % (D, iv["name"], tag)


if what == "plan":
    tasks = []
    for iv in ivs:
        cmd = ["iv_plan.py", spec(iv), iv["s_c"], iv["h"], "--deg", str(iv.get("deg", 9)), "--nodes", str(iv["nodes"]),
               "--modes", str(iv.get("modes", 76)), "--colloc", str(iv.get("colloc", 768)), "--strip", iv["strip"],
               "--settings", json.dumps(iv.get("settings", {})), "--cauchy", iv.get("cauchy", "6,7,8,10,12,16,20,40,80,160")]
        if "path" in iv:
            cmd += ["--path"] + iv["path"]
        tasks.append(dict(cmd=cmd, out=spec(iv)))
    json.dump(tasks, open(base + "_plan.json", "w"))
    print("%d plans -> %s_plan.json" % (len(tasks), base))
elif what == "own":
    tasks = []
    for iv in ivs:
        n = len(json.load(open(spec(iv)))["nodes"])
        m = iv.get("own", 9)
        for i in range(m):
            j = round(i * (n - 1) / (m - 1))
            tasks.append(dict(cmd=["iv_node.py", spec(iv), str(j), rec(iv, "o") % j, "own"], out=rec(iv, "o") % j))
    json.dump(tasks, open(base + "_own.json", "w"))
    print("%d nodes -> %s_own.json" % (len(tasks), base))
elif what == "fit":
    tasks = []
    for iv in ivs:
        a = "%s/%s_A.npz" % (D, iv["name"])
        if not os.path.exists(a):
            p = subprocess.run([sys.executable, "iv_fit.py", spec(iv), rec(iv, "o").replace(".json", ""), str(iv.get("invdeg", 5)), a], capture_output=True, text=True)
            print(iv["name"], p.stdout.strip() or p.stderr[-300:])
        s = json.load(open(spec(iv)))
        if s.get("inverse") != a:
            s["inverse"] = a
            json.dump(s, open(spec(iv), "w"))
        for j in range(len(s["nodes"])):
            tasks.append(dict(cmd=["iv_node.py", spec(iv), str(j), rec(iv, "n") % j], out=rec(iv, "n") % j))
    json.dump(tasks, open(base + "_nodes.json", "w"))
    print("%d nodes -> %s_nodes.json" % (len(tasks), base))
elif what == "check":
    certs = []
    for iv in ivs:
        p = subprocess.run([sys.executable, "iv_check.py", spec(iv), rec(iv, "n"), "%s/%s_A.json" % (D, iv["name"])] + sys.argv[3:], capture_output=True, text=True)
        line = (p.stdout.strip().splitlines() or [p.stderr[-300:]])[0 if p.returncode == 0 else -1]
        print(iv["name"], line[:400])
        fn = "%s/%s_n_certificate.json" % (D, iv["name"])
        if p.returncode == 0 and os.path.exists(fn):
            certs.append(dict(name=iv["name"], **json.load(open(fn))))
    json.dump(certs, open(base + "_certificates.json", "w"), indent=1)
    print("%d of %d intervals certified" % (len(certs), len(ivs)))
