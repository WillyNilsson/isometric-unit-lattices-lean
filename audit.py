"""Audit the local source set and the exact printed kernel axiom lists.
No GitHub write, API credentials or third-party verification service is needed.
ChatGPT/Codex did the technical work, directed by Willy Nilsson.
"""
from pathlib import Path
import sys, subprocess, hashlib, re, json

PINS=dict((p,h) for h,p in (l.split('  ') for l in Path('Inputs.sha256').read_text().splitlines()))
def require(cond, text):
    if not cond: raise SystemExit('FAIL '+str(text))

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def screen(s):
    # This additional screen only handles the local source dialect.
    banned = r"\b(sorry|axiom|admit|native_decide|unsafe|extern|implemented_by|run_cmd|initialize)\b|#eval\b"
    return not re.search(banned,s)

def check_sources():
    for k,v in PINS.items():
        require(digest(k)==v,k)
    for k in PINS:
        if k.endswith(".lean"): require(screen(Path(k).read_text()),k)
    for sample in ['theorem x : False := by sorry','axiom x : False','example : True := by admit',
                   'example : True := by native_decide','unsafe def x := 0']:
        require(not screen(sample),sample)
    local={p[:-5].replace('/','.') for p in PINS if p.endswith('.lean')}
    found={str(p.with_suffix('')).replace('/','.') for p in Path("Twin").rglob("*.lean")}
    found|={p.stem for p in Path(".").glob("*.lean")}
    require(found==local and len(local)==24,"unexpected Lean module")
    seen=set()
    todo=['ExplicitTarget']
    libs=set()
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n)
        if n.startswith('Mathlib.'):
            libs.add(n)
            continue
        require(n in local,n)
        p=Path(n.replace('.','/')+'.lean')
        todo+=re.findall(r'^(?:public +)?import +([^\s/]+)',p.read_text(),re.M)
    require(local<=seen,'unreached modules')
    require(libs==set(Path('mathlib.list').read_text().splitlines()),'Mathlib direct imports')
    require(Path('lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1','toolchain')
    print('Local hashes, five negative controls, 24 local modules and',len(libs),'direct Mathlib imports passed.')

def check_pins():
    for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
        root=Path('.lake/packages')/p['name']
        def git(*args):
            return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
        require(git('rev-parse','HEAD')==p['rev'],p['name'])
        require(not git('status','--porcelain','--untracked-files=no'),p['name']+' tracked changes')
        print('Pinned',p['name'],p['rev'])

def reports(raw):
    names=Path("theorems.list").read_text().splitlines()
    allowed={'Classical.choice','propext','Quot.sound'}
    out={}
    for m in re.finditer(r"'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw):
        n=m[1]
        require(n not in out,'duplicate '+n)
        out[n]=set(a.strip() for a in (m[2] or '').split(',') if a.strip())
        require(out[n]<=allowed,n+' axioms '+repr(out[n]))
    require(len(names)==216 and set(names)==set(out),('reports',len(names),len(out),set(names)^set(out)))
    return sorted(set().union(*out.values()))

if __name__=="__main__":
    check_sources()
    if len(sys.argv)>1:
        check_pins()
        raw=Path(sys.argv[1]).read_text()
        print('216 local theorems checked.',reports(raw))
        try: reports(raw.replace('depends on axioms: [','depends on axioms: [extraAxiom,',1))
        except SystemExit: pass
        else: raise SystemExit('Negative control failed on axiom list')
        print('Extra axiom control rejected.')
