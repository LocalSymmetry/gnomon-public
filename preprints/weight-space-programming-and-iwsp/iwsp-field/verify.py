"""Verify the portable experiment. Never contacts the network."""
import sys,os,subprocess,json,tempfile,hashlib,argparse
from pathlib import Path
HERE=Path(__file__).resolve().parent
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def read(name):
    return json.loads((HERE/name).read_text(encoding="utf8"))
def run(*args):
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONUTF8='1')
    return subprocess.check_output([sys.executable,'-B',*args],cwd=HERE,env=env,encoding='utf8')
def main():
    if not __debug__: raise SystemExit("Enable assertions")
    parser=argparse.ArgumentParser()
    parser.add_argument('--images',type=Path)
    parser.add_argument('--text',type=Path)
    opts=parser.parse_args()
    if bool(opts.images)!=bool(opts.text):parser.error('give both --images and --text or neither')
    assert all(digest(HERE/p)==h for p,h in read('SHA256.json').items())
    for name,sha in {'bank.json':'c1262294c946e73d9a30fdbcdbf621c2cdc029d6',
                     'budget.py':'8d05518a2b391e6dc28ade82d43974e58004d710',
                     'contrast.py':'4bc75e6541eec2dfcd4960edf7021bc8538be6b1',
                     'Complement.md':'0c4fc21edbd93e47a62efbb0cda3470072c8952e'}.items():
        content=(HERE/'published'/name).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()==sha
    print("Bundle checksums and four source blob IDs match")
    print(run('published/budget.py').splitlines()[-1])
    for name in ['support','layouts']:
        assert json.loads(run(name+'.py'))==read(name+'.json')
        print(name,'exact replay passed')
    print(run('sensors.py').strip())
    print(run('network.py').strip())
    from finite import small
    assert small()==read('finite.json')['small']
    print('Finite text exhaustive check passed')
    if not opts.images:
        print('No external datasets requested. Benchmark scores were not recomputed.')
        return
    opts0=['--images',str(opts.images.resolve()),'--text',str(opts.text.resolve())]
    orig=read('results.json')
    assert digest(HERE/'PREREGISTRATION.md')==orig['plan']
    assert digest(HERE/'network.py')==orig['mnist_64']['stress']['network_sha']
    assert digest(HERE/'weights.npz')==orig['mnist_64']['stress']['weights_sha']
    for folder,key,d in [(opts.images,'mnist_sha256',orig),(opts.text/'trec_raw','sha256',orig['trec']),
                         (opts.text/'banking77_raw','sha256',orig['banking77'])]:
        for file,sha in d[key].items():
            assert digest(folder/file)==sha,file+' does not match this benchmark'
    with tempfile.TemporaryDirectory() as work:
        out=Path(work)/'replay.json'
        print(run('bench.py',*opts0,'--out',str(out)).strip())
        obtained=json.loads(out.read_text(encoding='utf8'))
    for key in ['mnist_64','mnist_27','trec','banking77','banking77_balanced']:
        a,b=orig[key],obtained[key]
        assert b['control_flips']==0 and b['logit_control_maxabs']<1e-8 and b['hist_maxabs']<1e-12
        for model,r in a['scores'].items():
            q=b['scores'][model]
            assert all(q.get(field)==r.get(field) for field in ('correct','shifted_correct','subset_clean_correct'))
        for name,pair in a['paired'].items():
            assert all(pair[field]==b['paired'][name][field] for field in ('N','wins','losses'))
    z=obtained['mnist_64']['stress']
    assert z['two']['max_abs_moment_error']<1e-6 and z['two_jitter']['max_abs_moment_error']<1e-2
    assert abs(z['unprotected_two_max_abs_moment_error']-1.75)<1e-10
    assert json.loads(run('finite.py',*opts0))==read('finite.json')
    print('PASS. Source data, clean and shifted totals, paired flips, noise bounds and finite checks match.')
if __name__=='__main__':main()
