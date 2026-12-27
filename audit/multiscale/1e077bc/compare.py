from pathlib import Path
from difflib import SequenceMatcher
base=Path('71449ec')
changed=Path('1e077bc')
def differences(path):
 print('FILE',path)
 old=(base/path).read_text().splitlines()
 new=(changed/path).read_text().splitlines()
 for op,i,j,l,m in SequenceMatcher(None,old,new,autojunk=False).get_opcodes():
  if op=='equal':continue
  print(f'Lines {i+1}-{j} -> {l+1}-{m}')
  a='\n'.join(old[i:j]).split()
  b='\n'.join(new[l:m]).split()
  for mark,i0,j0,l0,m0 in SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
   if mark=='equal':continue
   print(' ',' '.join(a[max(0,i0-4):i0]),'[-',' '.join(a[i0:j0]),'-][+',' '.join(b[l0:m0]),'+]',' '.join(a[j0:j0+4]))
for p in ['manuscripts/ms/body.tex','manuscripts/ms/assemble.py','manuscripts/multiscale.tex','research/multiscale/DEPENDENCIES.md']:
 differences(p)
