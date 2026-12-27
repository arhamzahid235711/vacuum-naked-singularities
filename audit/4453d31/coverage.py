#!/usr/bin/env python3
"""Audit elementary line coverage and archive/source provenance, independent of mathematics."""
from pathlib import Path
import collections, hashlib, re
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
d=Path(__file__).resolve().parent
src=d.parent/"frozen4453d31"/"manuscripts"
coverage=collections.defaultdict(dict)
files=sorted(d.glob('[0-1][0-9]-*.md'))
for note in files:
    for num,paragraph in enumerate(note.read_text().splitlines(),1):
        if not paragraph.startswith("**"):continue
        heading=paragraph[2:].split("**",1)[0]
        current=None
        for match in re.finditer(r'([a-z]+\.tex) |([0-9]+)–([0-9]+)',heading):
            tex,a,b=match.groups()
            if tex: current=tex
            elif current:
                for k in range(int(a),int(b)+1):coverage[current][k]=(note.name,num)
total=covered=0
for file in sorted(src.glob('*.tex')):
    lines=file.read_text().splitlines()
    missing=[i for i,t in enumerate(lines,1) if i not in coverage[file.name] and t.strip()]
    count=sum(bool(ln.strip()) for ln in lines)
    print(f'{file.name:20} {len(lines):4} total {count:4} nonblank {len(missing):4} uncovered', missing or '')
    total+=len(lines); covered+=count-len(missing)
    if missing: print('MISSING', [(n,lines[n-1]) for n in missing])
print(total, 'total lines;',covered,'nonblank covered')
with (d/'coverage.tsv').open('w') as stream:
    print('archived tex','source line','review file','review line',sep='\t',file=stream)
    for file in sorted(src.glob('*.tex')):
        for i,ln in enumerate(file.read_text().splitlines(),1):
            if ln.strip():print(file.name,i,*coverage[file.name].get(i,("missing",-1)),sep='\t',file=stream)
with (d/'urls.tsv').open('w') as stream:
    print('key','source','sha256','bytes',sep='\t',file=stream)
    for url in sorted((d/'sources').glob('*.url')):
        pdf=url.with_suffix(".pdf")
        assert pdf.read_bytes().startswith(b'%PDF')
        print(url.stem,url.read_text().strip(),sha(pdf),pdf.stat().st_size,sep='\t',file=stream)
with (d/'archive.sha256').open('w') as stream:
    for f in sorted(src.glob('*')):
        if f.is_file():print(sha(f),f.name,file=stream)

