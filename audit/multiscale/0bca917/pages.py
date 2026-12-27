"""Read outputs of a local no-shell-escape TeX recompile and compare with frozen PDF."""
from pathlib import Path
import collections, gzip, hashlib, re
import pymupdf
p=Path(__file__).resolve().parent
names={'1':'multiscale','80':'introduction','81':'body','86':'regular','87':'comparison','88':'references'}
entries=collections.defaultdict(set)
with gzip.open(p/'build/multiscale.synctex.gz','rt') as fi:
 for line in fi:
  a=re.match(r'^\{(\d+)',line)
  if a: page=int(a[1])
  b=re.match(r'^[^0-9](\d+),(\d+):',line)
  if b and b[1] in names: entries[(names[b[1]],int(b[2]))].add(page)
with (p/'pages.tsv').open('w') as f:
 for (n,j),pg in sorted(entries.items()):
  print(n,j,min(pg),max(pg),sep='\t',file=f)
with (p/'section-pages.tsv').open('w') as f:
 for n in names.values():
  lines=(p/('manuscripts' if n=='multiscale' else 'manuscripts/ms')/(n+'.tex')).read_text().splitlines()
  headings=[j for j,line in enumerate(lines,1) if re.match(r'\\(?:section|subsection|chapterline|step|begin\{thebibliography\})',line)]
  if not headings: headings=[1]
  for a,b in zip(headings,headings[1:]+[len(lines)+1]):
   pg=set().union(*(entries[n,j] for j in range(a,b)))
   if pg:print(n,str(a)+'-'+str(b-1),str(min(pg))+'-'+str(max(pg)),lines[a-1][:95],sep='\t',file=f)
orig=pymupdf.open(p/'manuscripts/multiscale.pdf')
copy=pymupdf.open(p/'build/multiscale.pdf')
assert len(orig)==len(copy)==188
with (p/'page-check.tsv').open('w') as f:
 for a,b in zip(orig,copy):
  assert a.get_text()==b.get_text()
  assert a.get_pixmap().digest==b.get_pixmap().digest
  spans=[s for block in a.get_text('dict')['blocks'] for x in block.get('lines',[]) for s in x['spans'] if s['text'].strip()]
  left=min(s['bbox'][0] for s in spans)
  right=max(s['bbox'][2] for s in spans)
  bot=max(s['bbox'][3] for s in spans)
  assert left>0 and right<a.rect.width and bot<a.rect.height
  print(a.number+1,len(spans),f'{left:.1f}',f'{right:.1f}',f'{bot:.1f}',a.get_pixmap().digest.hex(),sep='\t',file=f)
print('188 pages, matching text and pixels and in-bounds visible text')

