"""Fresh compilation, using only the bundled Lean files and pinned mathlib."""
import concurrent.futures as cf
import hashlib,os,re,subprocess,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
lean=os.environ.get("GNOMON_LEAN","lean")
allowed={'propext','Classical.choice','Quot.sound'}
def run(cmd,cwd,env):
    r=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                    text=True,encoding="utf-8")
    if r.returncode:raise RuntimeError(r.stdout)
    return r.stdout.strip()
def main():
    env=os.environ.copy()
    v=run([lean,"--version"],root,env)
    if "version 4.33.0," not in v:raise RuntimeError(v)
    print("Lean 4.33.0 | mathlib v4.33.0 | fresh compilation",flush=True)
    with tempfile.TemporaryDirectory(prefix="three-types-") as tmp:
        path=Path(tmp)
        env['LEAN_PATH']=tmp+os.pathsep+env.get('LEAN_PATH','')
        def compile_one(n):
            s=(root/(n+'.lean')).read_text(encoding='utf-8-sig')
            if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',s):raise ValueError(n)
            (path/(n+'.lean')).write_bytes(s.encode())
            out=run([lean,'-j2','-o',n+'.olean',n+'.lean'],path,env)
            reps=re.findall(r'depends on axioms: \[([^\]]*)\]',out)
            if 'warning:' in out or len(reps)!=s.count('#print axioms ') or not reps:raise ValueError(out)
            for r in reps:
                if not set(r.split(', '))<=allowed:raise ValueError(r)
            print('\n'.join((n,hashlib.sha256(s.encode()).hexdigest(),out)),flush=True)
            return len(reps)
        with cf.ThreadPoolExecutor(max_workers=2) as ex:
            def group(names):return sum(compile_one(n) for n in names)
            a=ex.submit(group,['Exchange','Centroid','Trim'])
            b=ex.submit(group,['VertexTree','Leaf','Sharp'])
            subtotal=a.result()+b.result()
            c=ex.submit(group,['Statement','Six','Ten'])
            d=ex.submit(group,['Radius','Support'])
            print("PASS",11,"modules",subtotal+c.result()+d.result(),"axiom reports")
if __name__=='__main__':main()
