"""Compare current public and R4 sources against their parents. No Lean verdicts."""
from pathlib import Path
import subprocess, sys, json, re, hashlib
root = Path(__file__).resolve().parents[1]
wd = root / ".local/current"
pin = '41d1bcab644d6c4e55896fe5f5b63046b409dfcb'
out = root / "research" / pin[:8]
S = 'ComplexityTheory.P_ne_NP.R2.H3.R2'
K = S + '.H1.R1'
def git(*args):
    return subprocess.check_output(['git','-C',str(wd),*args],text=True).strip()
def require(ok, why):
    if not ok:
        raise ValueError(why)
require(git('rev-parse','HEAD') == pin, 'wrong revision')
tree = {s.split('\t')[1]:s.split()[2] for s in
        git('ls-tree','-r',pin,'--','proofs/','reductions/').splitlines()
        if '/ComplexityTheory.P_ne_NP.' in s}
(out/'git-tree.json').write_text(json.dumps(tree,indent=2)+'\n')
files = {y["path"]:y['sha256'] for y in json.loads((out/'counting-map.json').read_bytes())}
for f in [f'reductions/{S}.lean',f'reductions/{K}.lean'] + [
        f'proofs/{node}.H{i}.lean' for node,i in [(S,2),(S,3),(K,1),(K,2)]]:
    require(git('hash-object','--no-filters',f)==tree[f],f)
    files[f]=None
res={}
for f,digest in files.items():
    data=(wd/f).read_bytes()
    if digest:
        require(hashlib.sha256(data).hexdigest()==digest and (root/f).read_bytes()==data, f)
    require(not re.search(rb'\b(sorry|sorryAx|admit|axiom|native_decide)\b',data), f)
    r=subprocess.run([sys.executable,'-X','utf8','-I','tools/lint.py',f,'data/catalog.json'],
                     cwd=wd,capture_output=True)
    if not r.stdout:
        raise RuntimeError(r.stderr.decode(errors='replace')[-1000:])
    j=json.loads(r.stdout)
    sig={k:j.get(k) for k in ('ok','target','imports','theorem','errors','hypotheses')}
    res[f]=sig
    node=Path(f).stem
    red=f.startswith("reductions/")
    parent,h=(node.rsplit('.',1)[0] if red else node).rsplit('.',1)
    module='R_'+parent.replace('.','_')
    parent_src=(wd/f'reductions/{parent}.lean').read_text(encoding='utf8')
    require('namespace OMA.'+module+'\n' in parent_src and 'def '+h+' : Prop :=' in parent_src, parent)
    expected='OMA.'+module+'.'+h
    if not red:
        require(re.search(r'theorem\s+OMA\.solution\s*:\s*'+re.escape(expected)+r'\s*:=',data.decode()), f)
    require(j.get('target')==expected and j.get('imports')=='OMAReductions.'+module, (f,sig))
    if r.returncode or not j.get('ok'):
        print(f,sig['errors'])
(out/'lint.json').write_text(json.dumps(res,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
print(len(tree),'Git paths.',sum(t['ok'] for t in res.values()),'/',len(res),'lint passes. Lean not run.')
require(all(t['ok'] for t in res.values()), 'lint failed')
