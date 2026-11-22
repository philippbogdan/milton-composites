"""Recheck every accepted parameter interval and rectangle from its stored node records.

Use --fresh sample to recompute one node per piece, or --fresh all to recompute
all nodes before applying the same interval tests. Use a new output directory.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
CONFIGS=("c1","c2","c3","c3b","c4","col25","q1")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--fresh",choices=("none","sample","all"),default="none")
    ap.add_argument("--jobs",type=int,default=2)
    args=ap.parse_args()
    out=args.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    env=dict(os.environ,OPENBLAS_NUM_THREADS="1",VECLIB_MAXIMUM_THREADS="1",OMP_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
    tasks=[]
    for group in CONFIGS:
        records=json.loads((ROOT/"iv"/(group+"_certificates.json")).read_text())
        tasks.extend((group,x) for x in records)
    def run_one(task):
        group,item=task
        label=item["name"]
        base=Path("iv")/group
        sub=out/group/label
        sub.mkdir(exist_ok=True,parents=True)
        spec=base/(label+".json")
        square=isinstance(item["nodes"],list)
        count=item["nodes"][0]*item["nodes"][1] if square else item["nodes"]
        pattern=label+("_n%05d.json" if square else "_n%03d.json")
        fresh=set(range(count)) if args.fresh=="all" else ({count//2} if args.fresh=="sample" else set())
        with (sub/"replay.log").open("w") as log:
            for j in range(count):
                dest=sub/(pattern%j)
                if dest.is_symlink(): dest.unlink()
                if j in fresh:
                    cmd=[sys.executable,str(ROOT/"iv_node.py"),str(spec),str(j),str(dest)]
                    subprocess.run(cmd,cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
                    rec=json.loads(dest.read_text())
                    assert rec["done"] and rec["profile_sha"] and rec["inverse_sha"]
                else:
                    if dest.exists(): raise ValueError("Use a separate output directory for this replay.")
                    dest.symlink_to(ROOT/base/(pattern%j))
            checker="iv2_check.py" if square else "iv_check.py"
            cmd=[sys.executable,str(ROOT/checker),str(spec),str(sub/pattern),str(base/(label+"_A.json"))]
            if not square:
                cmd += [item["kappa"],str(Fraction(item["rho0"]).denominator),str(Fraction(item["rhoh"]).denominator)]
            subprocess.run(cmd,cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        files=list(sub.glob("*certificate.json"))
        assert len(files)==1 and json.loads(files[0].read_text())["certified"], (group,label)
        print(group,label,count,len(fresh),"passed",flush=True)
        return {"family":group,"name":label,"nodes":count,"fresh":len(fresh)}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results=list(pool.map(run_one,tasks))
    print("Accepted pieces:",len(results),"nodes:",sum(r["nodes"] for r in results),"fresh:",sum(r["fresh"] for r in results))
    (out/"summary.json").write_text(json.dumps(results,indent=2)+"\n")

if __name__=="__main__":
    main()
