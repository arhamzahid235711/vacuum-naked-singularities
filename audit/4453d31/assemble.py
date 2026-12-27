#!/usr/bin/env python3
from pathlib import Path
import re
root=Path(__file__).resolve().parent
parts=[p.read_text().strip() for p in sorted(root.glob('[0-1][0-9]-*.md'))]
parts[0]=parts[0].replace('## Scope and reproducibility',(root/'executive.md').read_text().strip()+'\n\n## Scope and reproducibility')
plain='\n\n'.join(parts)+'\n'
(root/'referee3-4453d31.md').write_text(plain)
pdfdir=root/'format'
pdfdir.mkdir(exist_ok=True)
title,src=plain.split('\n',1)
src=src.replace('1022f5940d7c212be96017b44105b74d050ca600af6f988e1504dc73e9b3254c','1022f5940d7c212be96017b44105b74d 050ca600af6f988e1504dc73e9b3254c')
src=re.sub(r'(?m)^## ', '# ',src)
src=re.sub(r'(?m)^### ', '## ',src)
src=re.sub(r'(?m)^# (R3-)',r'\\clearpage\n\n# \1',src)
pdfdir.joinpath('review.md').write_text(src)

