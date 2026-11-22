"""Tie the released positive records to archived executions and prestaging file versions."""
from pathlib import Path
from fractions import Fraction
import csv,hashlib,json
ROOT=Path(__file__).resolve().parent
def hashfile(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    runs=json.loads((ROOT/'provenance/jobs.json').read_bytes())
    expected={}
    commands={}
    for family,job in runs.items():
        assert job['argv'][-3]==f'iv/{family}_nodes.json'
        assert job['manifest']['cache_exact'] and job['manifest']['ctime_ns'] < int(job['started']*10**9)
        manifest_path=ROOT/'provenance'/f'{family}_nodes.json'
        assert hashfile(manifest_path)==job['manifest']['digest']
        versions=job['manifest']
        assert [versions[k] for k in ('bytes','mtime_ns','ctime_ns','digest')] in versions['cache_original_versions']
        commands[family]=json.loads(manifest_path.read_bytes())
        for piece,datum in job['inputs'].items():
            folder=ROOT/'iv'/family
            for name,suffix in [('spec','.json'),('inverse','_A.npz')]:
                v=datum[name]
                assert v['cache_exact'] and v['ctime_ns'] < int(job['started']*10**9)
                assert v['digest']==hashfile(folder/(piece+suffix))
                assert [v['bytes'],v['mtime_ns'],v['ctime_ns'],v['digest']] in v['cache_original_versions']
            spec=json.loads((folder/(piece+'.json')).read_bytes())
            assert spec['inverse']==f'iv/{family}/{piece}_A.npz',spec.get('inverse')
            for j in range(datum['nodes']):expected[family,piece,j]=folder/(f'{piece}_n{j:05d}.json' if 'grid' in spec else f'{piece}_n{j:03d}.json')
    count=dual=0
    with (ROOT/'provenance/executed.tsv').open() as stream:
        for row in csv.DictReader(stream,delimiter='\t'):
            fam,piece,j=row['family'],row['piece'],int(row['node'])
            p=expected.pop((fam,piece,j)); d=json.loads(p.read_bytes())
            assert row['receipt']==hashfile(p) and row['match']=='1' and d['done'] and d['s']==row['coordinate']
            assert str(d['inverse_file'])==piece+'_A.npz'
            relative=p.relative_to(ROOT).as_posix()
            command=commands[fam][int(row['task_index'])]
            assert command['cmd']==['iv_node.py',f'iv/{fam}/{piece}.json',str(j),relative]
            assert command['out']==relative
            attempt=int(row['attempt'].split('.')[0])
            assert int(row['task_index'])%runs[fam]['task_count']==attempt
            assert attempt>=0 and str(attempt) in runs[fam]['tasks']
            for field in ['residual','area_residual','derivative_error']:
                assert '%.3e'%float(Fraction(d[field]))==row[field]
            count+=1;dual+=int('profile_sha' in d and 'inverse_sha' in d)
    assert not expected and count==22576 and dual==202
    print(f'{count} recorded executions, 51 matched pre-submission specifications and inverses, {dual} in-record dual digests.')
if __name__=='__main__':main()
