"""Direct independent check of the archived Challenge and Solution. No Lake build or Comparator."""
import os, pathlib, hashlib, subprocess, re, time
root=pathlib.Path(__file__).resolve().parent
src=root/'b1013f6-src'/'formalization'
out=root/'b1013f6-build'
mathlib=pathlib.Path('/workspace/mathlib437')
prefix=pathlib.Path('/workspace/lean-4.37.1-linux')
dep=[mathlib/'.lake/build/lib/lean'] + sorted((mathlib/'.lake/packages').glob('*/.lake/build/lib/lean'))
assert not out.exists()
out.mkdir()
os.chdir(src)
env=os.environ.copy()
env['LEAN_NUM_THREADS']='2'
env['TMPDIR']=str(out)
env.pop('LEAN_SRC_PATH',None)
deps=[]
def visit(name):
    if name in deps: return
    path=src/(name.replace('.','/')+'.lean')
    text=path.read_text()
    for depname in re.findall(r'(?m)^\s*(?:(?:public|meta)\s+)*import\s+(\S+)',text):
        if depname.startswith('Vacuum.'): visit(depname)
        elif not depname.startswith(('Mathlib.','Init','Lean','Std.')): raise ValueError(depname)
    deps.append(name)
visit('Challenge')
visit('Solution')
print(time.ctime(), subprocess.check_output([prefix/'bin/lean','--version'],text=True).strip())
print('Solution dependency ordering with independent Challenge:',len(deps),flush=True)
assert deps[0]=='Challenge'
for i,name in enumerate(deps):
    srcname=pathlib.Path(name.replace('.','/')+'.lean')
    dest=out/(name.replace('.','/')+'.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    env['LEAN_PATH']=':'.join(str(x) for x in (([] if i==0 else [out])+dep))
    print(i,name,hashlib.sha256(srcname.read_bytes()).hexdigest(),flush=True)
    subprocess.run([prefix/'bin/lean','-j2','-o',dest,srcname],env=env,check=True)
audit=out/'Ax.lean'
audit.write_text('import Solution\n#print axioms Marked.Extreme.uniform_extreme_estimate\n#print axioms Marked.Geometry.Lorentz.vacuum_junction\n')
subprocess.run([prefix/'bin/lean','-j2',audit],env=env,check=True)
print(time.ctime(),'done')
