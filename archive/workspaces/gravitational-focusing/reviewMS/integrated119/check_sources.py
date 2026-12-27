"""Map the actual assembled TeX against independently frozen source material."""
from pathlib import Path
import re,difflib,collections
p=Path(__file__).resolve().parent
target=(p/'body.tex').read_text()
tlines=target.splitlines()
def norm(txt):
 txt=txt.replace("\\(","$").replace("\\)","$").replace("–","--").replace("\\S{}","§").replace("{split}","{aligned}").replace("{k\\choose i}","\\binom{k}{i}")
 txt=re.sub(r'\\(?:textbf|texttt|emph|(?:sub)*section)\{([^{}]*)\}',r'\1',txt)
 txt=re.sub(r'\\par\\noindent(?:\\hspace\{.5em\}\\textbullet)?(?:\\enspace)?|\\enspace','',txt)
 txt=re.sub(r'[\\]([&_#%])',r'\1',txt)
 return re.sub(r'[\s#*"\x27\x60“”]+','',txt)
out=[]
for f in sorted(p.glob('*.md')):
 if f.name.startswith(('working-', 'DEPENDENCIES','roadmap','GC-011-audit')): continue
 lines=f.read_text().splitlines()
 a=list(map(norm,lines));b=list(map(norm,tlines))
 matched={}; gaps=[]
 for i,j,k in difflib.SequenceMatcher(None,a,b,autojunk=False).get_matching_blocks():
  for l in range(k): matched[i+l]=j+l
 for i,l in enumerate(a):
  if i not in matched and l:gaps.append(i)
 spans=[]
 for i,j in sorted(matched.items()):
  if not a[i]:continue
  if spans and spans[-1][1]==i and spans[-1][-1]==j:spans[-1][1]=i+1;spans[-1][-1]=j+1
  else:spans.append([i+1,i+1,j+1,j+1])
 for a0,a1,b0,b1 in spans:out.append('\t'.join(map(str,[f.name,a0,a1,b0,b1])))
 missing=[]
 for i in gaps:
  if missing and missing[-1][1]+3>=i+1: missing[-1][1]=i+1
  else:missing.append([i+1,i+1])
 print(f.name,' '.join((str(x) if x==y else f'{x}–{y}') for x,y in missing))
(p/'source-lines.tsv').write_text('\n'.join(out)+'\n')
def math_exprs(s):
 return [norm(re.sub(r'\\(?:tag|label)\{[^}]+\}','',m[1])).strip('$') for m in re.finditer(r'(\\\[.*?\\\]|\\\(.*?\\\)|\$[^$]*?\$)',s,re.S)]
allmath=set()
for f in p.glob('*.md'):allmath.update(math_exprs(f.read_text()))
diff=[m for m in math_exprs(target) if m not in allmath]
print(len(diff),len(math_exprs(target)),'unmatched of total formulas')
print('\n'.join(diff)[:1100])

