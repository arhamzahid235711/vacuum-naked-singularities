from pathlib import Path
from urllib.request import urlopen
from concurrent.futures import ThreadPoolExecutor
import subprocess,sys
def getpaper(id):
 try:
  pdf=Path('papers')/(id+'.pdf')
  txt=pdf.with_suffix('.txt')
  if not pdf.exists():
   with urlopen('https://arxiv.org/pdf/'+id,timeout=60) as r:
    b=r.read()
    if b.startswith(b'%PDF'):
      pdf.write_bytes(b)
      with open('evidence/papers.tsv','a') as f: print(id,r.headers.get('Content-Disposition'),len(b),sep='\t',file=f)
    else: raise Exception(str(b[:80]))
  subprocess.run(['pdftotext','-layout',str(pdf),str(txt)],check=True)
  print(id,txt.stat().st_size,flush=True)
 except Exception as e:print(id,e)
with ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(getpaper,sys.argv[1:]))
