#!/usr/bin/env python3
"""Manual snapshot of the named drafts on each run. Does not alter source files."""
import datetime as dt, hashlib
from pathlib import Path
home=Path(__file__).resolve().parent
sources=[('ImportCopy',Path('/workspace/cosmic-censorship/research/global-causality'),['GC-001-uniqueness.md']),('Import',Path('/workspace/global-causality'),['GC-001-uniqueness.md']),('MG',Path('/workspace/cosmic-censorship/manuscripts'),['maximal.tex','topology.tex','multiscale.tex','multiscale.pdf','ms/*.tex','ms/assemble.py']),('MS',Path('/workspace/cosmic-censorship/research/multiscale'),['*.md']),('GC',Path('/workspace/global-causality/multiscale'),['GC-011*.md','GC-016*.md','GC-017*.md'])]
now=dt.datetime.now(dt.timezone.utc)
directory=home/'snapshots'/now.strftime('%Y%m%dT%H%M%SZ')
directory.mkdir(exist_ok=True,parents=True)
with (home/'snapshots.tsv').open('a') as out:
 for id,base,patterns in sources:
  files=sorted(set(f for p in patterns for f in base.glob(p)))
  for f in files:
   payload=f.read_bytes()
   assert f.read_bytes()==payload
   digest=hashlib.sha256(payload).hexdigest()
   prior=next((p for p in (home/'snapshots').glob('*/'+f.name) if hashlib.sha256(p.read_bytes()).hexdigest()==digest),None)
   if prior:
    path=prior
   else:
    path=directory/f.name
    path.write_bytes(payload)
    print("New",str(path.relative_to(home)),len(payload),digest)
   print(now.isoformat(),id, str(f),str(path.relative_to(home)),digest,len(payload),sep='\t',file=out)
   latest=home/'latest'/(('working-' if id=='GC' and not f.name.startswith('GC-011') else '')+f.name)
   latest.parent.mkdir(exist_ok=True)
   if latest.is_symlink():latest.unlink()
   latest.symlink_to('../'+str(path.relative_to(home)))
if not any(directory.iterdir()):directory.rmdir()

