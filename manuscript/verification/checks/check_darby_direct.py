"""Check Darby69Direct.lean against the negative modules in the pinned archive.

Usage: python3 -B check_darby_direct.py /path/to/erdos-592-lean /path/to/prepared-lake-project
The second project supplies the pinned Mathlib and its packages. See the
archive's english/checking.md for the required Lean and Mathlib versions.
"""
from pathlib import Path
import os, re, shutil, subprocess, sys, tempfile, hashlib, json

HERE = Path(__file__).resolve().parent
REV = "b6c438f492801be37ade1e77672deb34932993a9"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
PREDICATE = "FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph"
IMP = re.compile(r"^(?:public |private |meta )?import ([A-Za-z0-9_.]+)\s*$", re.M)
TARGET = "Darby69Direct"

def require(ok, why):
    if not ok:
        raise SystemExit(why)

def check(project, base, tmp):
    lean = project / 'lean'
    git_rev = subprocess.check_output(['git','rev-parse','HEAD'],cwd=project,text=True).strip()
    require(git_rev == REV, 'Wrong proof archive revision')
    manifest = json.loads((base/'lake-manifest.json').read_text())
    require(any(a['name']=='mathlib' and a.get('rev')==MATHLIB for a in manifest['packages']),
            'The Lake project must use the Mathlib revision in english/checking.md')
    env = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.34.1')
    env.pop('LEAN_PATH', None)
    path = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=base,env=env,text=True)
    deps = [str((base/p).resolve()) for p in path.strip().split(os.pathsep) if p]
    # Exclude the base project's own output. Supply the original Ramsey predicate here.
    deps = [p for p in deps if Path(p)!=(base/'.lake/build/lib/lean').resolve()]
    for p in deps:
        for name in ('Grafos','UCompleto','Terminos592','Nucleo592','Darby69Direct'):
            require(not (Path(p)/(name+'.olean')).exists(),'Unexpected project object on dependency path')
    env['LEAN_PATH'] = os.pathsep.join([str(tmp)]+deps)
    ver = subprocess.check_output(['lean','--version'],cwd=tmp,env=env,text=True).strip()
    require('version 4.34.1,' in ver,'Unexpected Lean version')
    print(ver,flush=True)
    sources = {f.stem:f for f in lean.glob('*.lean')}
    sources[PREDICATE] = lean/'original/SimpleGraph.lean'
    sources[TARGET] = HERE/(TARGET+'.lean')
    order, seen = [], set()
    def visit(name):
        if name in seen: return
        seen.add(name)
        require(name not in {'UCompleto','Nucleo592','Colores592','Terminos592'},
                'The direct route must not import the full classification')
        source = sources[name]
        raw = source.read_bytes()
        if name != TARGET:
            original = subprocess.check_output(['git','show',REV+':'+str(source.relative_to(project))],cwd=project)
            require(original == raw, 'Modified source: '+name)
        for dep in IMP.findall(raw.decode()):
            if dep in sources: visit(dep)
            else: require(dep.startswith(('Mathlib.','Lean','Std','Init','Batteries.')), 'Unknown import: '+dep)
        local = Path(name.replace('.','/')+'.lean')
        (tmp/local).parent.mkdir(parents=True,exist_ok=True)
        (tmp/local).write_bytes(raw)
        order.append(local)
    visit(TARGET)
    require({'Grafos',PREDICATE}<=seen,'Missing required imports')
    print('Proof archive:',REV,'\nMathlib:',MATHLIB,flush=True)
    print('Direct source SHA-256:',hashlib.sha256(sources[TARGET].read_bytes()).hexdigest(),flush=True)
    print('Fresh local modules:',len(order)-1,'plus',TARGET,flush=True)
    for n,local in enumerate(order,1):
        print(n,local,flush=True)
        proc=subprocess.run(['lean','-j1','-s196608','-DwarningAsError=true','--root=.',
                             '-o',str(local.with_suffix('.olean')),str(local)],cwd=tmp,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if proc.returncode:
            sys.exit(proc.stdout)
        if local.stem==TARGET:
            print(proc.stdout.strip(),flush=True)
            for name in ['witness','refutation']:
                require("'"+TARGET+"."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in proc.stdout,
                        'Unexpected axiom report for '+name)
    print('Direct check passed without UCompleto or the coordination certificates.')

if __name__=='__main__':
    require(len(sys.argv)==3,__doc__)
    with tempfile.TemporaryDirectory(prefix='darby-direct-') as d:
        check(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(d).resolve())
