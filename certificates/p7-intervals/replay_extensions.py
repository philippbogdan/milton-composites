"""Recheck the eighteen post-freeze closed rectangles from their exact grid records."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import argparse,gzip,json,os,shutil,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parent

def replay(item,out,mode):
    name=item['name'];base=ROOT/'iv'/'q2';target=out/name;target.mkdir(parents=True,exist_ok=True)
    source=base/(name+'_records.jsonl.gz');spec=base/(name+'.json');inverse=base/(name+'_A.json')
    count=item['nodes'][0]*item['nodes'][1]; expected=item['tied']
    assert expected['profile_hash']==expected['inverse_hash']==count and expected['not_checked']==0
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1')
    with tempfile.TemporaryDirectory(dir=target) as tmp,(target/'log.txt').open('w') as log:
        scratch=Path(tmp)
        if mode=='none': records=source
        else:
            records=scratch/'nodes.jsonl.gz'
            with gzip.open(source,'rb') as inp,gzip.open(records,'wb',compresslevel=1) as dst:
                seen=0
                for i,line in enumerate(inp):
                    if mode=='all' or i==count//2:
                        fresh=scratch/'fresh.json'
                        subprocess.run([sys.executable,str(ROOT/'iv_node.py'),str(spec),str(i),str(fresh)],cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
                        new=json.loads(fresh.read_bytes());old=json.loads(line)
                        assert new['done'] and new['inverse_sha']==old['inverse_sha'] and new['profile_sha']==old['profile_sha']
                        if mode=='sample':shutil.copyfile(fresh,target/'fresh-node.json')
                        line=json.dumps(new,separators=(',',':')).encode()+b'\n'
                    dst.write(line);seen+=1
            assert seen==count
        report=target/'certificate.json'
        subprocess.run([sys.executable,str(ROOT/'iv2_check.py'),str(spec),str(records),str(inverse),'1',str(report),'0.555','0.339'],cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        result=json.loads(report.read_bytes())
        assert result['certified'] and result['tied']==expected and result['f_interval']==item['f_interval'] and result['r_interval']==item['r_interval']
        print(name,count,'passed',flush=True)
    return result

def main():
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--out',required=True,type=Path);a.add_argument('--fresh',choices=['none','sample','all'],default='none')
    a.add_argument('--jobs',type=int,default=1);v=a.parse_args()
    items=json.loads((ROOT/'iv/q2_accepted.json').read_bytes());out=v.out.resolve();out.mkdir(exist_ok=True,parents=True)
    with ThreadPoolExecutor(max_workers=v.jobs) as pool:results=list(pool.map(lambda x:replay(x,out,v.fresh),items))
    ranges={}
    for x in results:
        k=tuple(map(Q,x['f_interval']));ranges.setdefault(k,[]).append(tuple(map(Q,x['r_interval'])))
    want={(Q(1,10),Q(3,20)):(Q(1,50),Q(1,5)),(Q(3,20),Q(1,5)):(Q(1,50),Q(1,5)),(Q(1,5),Q(3,10)):(Q(1,50),Q(1,25))}
    assert set(ranges)==set(want)
    for k,pieces in ranges.items():
        pieces.sort()
        assert (pieces[0][0],pieces[-1][1])==want[k] and all(a[1]==b[0] for a,b in zip(pieces,pieces[1:]))
    assert len(results)==18 and sum(r['nodes'][0]*r['nodes'][1] for r in results)==66304
    (out/'summary.json').write_text(json.dumps(results,indent=1)+'\n')
    print('18 closed rectangles, 66304 nodes and exact endpoint coverage.',flush=True)
if __name__=='__main__':main()
