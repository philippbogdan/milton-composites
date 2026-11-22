# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "python-flint==0.9.0"]
# ///
"""Driver for a batch of patch certificates (bookkeeping only).

usage: iv2_run.py CONFIG.json plan | own | fit | check
       plan:  write CONFIG_plan.json  (one iv2_plan.py per patch)
       own:   write CONFIG_own.json   (a tensor subgrid of nodes per patch, each proposing its own inverse)
       fit:   fit the polynomial inverses (run here) and write CONFIG_nodes.json (all nodes)
       check: run iv2_check.py on every patch and collect the certificates
Each task list is run with:  xpu -n NT --cores-only uv run iv_task.py LIST.json '$XPU_TASK' NT
CONFIG.json: {"dir": "iv/NAME", "defaults": {...}, "patches": [{"name":, "f_c":, "h1":, "r_c":, "h2":, ...}, ...]} with keys
  strip, settings, nodes [N1, N2], deg [M1, M2], modes, colloc, cauchy, invdeg [D1, D2], own [O1, O2]."""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE)
cfgfile, what = sys.argv[1], sys.argv[2]
cfg = json.load(open(cfgfile))
D = cfg["dir"]; os.makedirs(D, exist_ok=True)
base = cfgfile.replace(".json", "")
ps = [dict(cfg.get("defaults", {}), **p) for p in cfg["patches"]]
spec = lambda p: "%s/%s.json" % (D, p["name"])
rec = lambda p, tag: "%s/%s_%s%%05d.json" % (D, p["name"], tag)

if what == "plan":
    tasks = []
    for p in ps:
        cmd = ["iv2_plan.py", spec(p), p["f_c"], p["h1"], p["r_c"], p["h2"], "--deg"] + [str(x) for x in p.get("deg", [9, 9])] + ["--nodes"] + [str(x) for x in p["nodes"]] + \
              ["--modes", str(p.get("modes", 76)), "--colloc", str(p.get("colloc", 768)), "--strip", p.get("strip", "21/20"),
               "--settings", json.dumps(p.get("settings", {})), "--cauchy", p.get("cauchy", "2,3,4,5,6,7,8,10,12,16,20,40,80")]
        tasks.append(dict(cmd=cmd, out=spec(p)))
    json.dump(tasks, open(base + "_plan.json", "w"))
    print("%d plans -> %s_plan.json" % (len(tasks), base))
elif what == "own":
    tasks = []
    for p in ps:
        g = json.load(open(spec(p)))["grid"]
        n1, n2 = len(g["sigma1"]), len(g["sigma2"])
        o1, o2 = p.get("own", [7, 7])
        for i in range(o1):
            for j in range(o2):
                J = round(i * (n1 - 1) / (o1 - 1)) * n2 + round(j * (n2 - 1) / (o2 - 1))
                tasks.append(dict(cmd=["iv_node.py", spec(p), str(J), rec(p, "o") % J, "own"], out=rec(p, "o") % J))
    json.dump(tasks, open(base + "_own.json", "w"))
    print("%d nodes -> %s_own.json" % (len(tasks), base))
elif what == "fit":
    tasks = []
    for p in ps:
        a = "%s/%s_A.npz" % (D, p["name"])
        if not os.path.exists(a):
            d1, d2 = p.get("invdeg", [5, 5])
            q = subprocess.run([sys.executable, "iv2_fit.py", spec(p), rec(p, "o").replace(".json", ""), str(d1), str(d2), a], capture_output=True, text=True)
            print(p["name"], q.stdout.strip() or q.stderr[-300:])
        s = json.load(open(spec(p)))
        if s.get("inverse") != a:
            s["inverse"] = a
            json.dump(s, open(spec(p), "w"))
        n = len(s["grid"]["sigma1"]) * len(s["grid"]["sigma2"])
        for J in range(n):
            tasks.append(dict(cmd=["iv_node.py", spec(p), str(J), rec(p, "n") % J], out=rec(p, "n") % J))
    json.dump(tasks, open(base + "_nodes.json", "w"))
    print("%d nodes -> %s_nodes.json" % (len(tasks), base))
elif what == "fittasks":
    tasks = []
    for p in ps:
        a = "%s/%s_A.npz" % (D, p["name"])
        d1, d2 = p.get("invdeg", [5, 5])
        tasks.append(dict(cmd=["iv2_fit.py", spec(p), rec(p, "o").replace(".json", ""), str(d1), str(d2), a], out=a.replace(".npz", ".json")))
    json.dump(tasks, open(base + "_fittasks.json", "w"))
    print("%d fits -> %s_fittasks.json" % (len(tasks), base))
elif what == "tune":
    tasks = []
    for p in ps:
        tasks.append(dict(cmd=["iv2_tune.py", spec(p), rec(p, "o"), "%s/%s_A.json" % (D, p["name"])], out="%s/%s_tuned.flag" % (D, p["name"])))
    json.dump(tasks, open(base + "_tune.json", "w"))
    print("%d tunings -> %s_tune.json" % (len(tasks), base))
elif what == "check":
    certs = []
    for p in ps:
        q = subprocess.run([sys.executable, "iv2_check.py", spec(p), rec(p, "n"), "%s/%s_A.json" % (D, p["name"])] + sys.argv[3:], capture_output=True, text=True)
        line = (q.stdout.strip().splitlines() or [q.stderr[-400:]])[-1]
        print(p["name"], line[:500])
        fn = rec(p, "n").replace("%05d.json", "") + "_certificate.json"
        if q.returncode == 0 and os.path.exists(fn):
            certs.append(dict(name=p["name"], **json.load(open(fn))))
    json.dump(certs, open(base + "_certificates.json", "w"), indent=1)
    print("%d of %d patches certified" % (len(certs), len(ps)))
