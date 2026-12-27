from pathlib import Path
from urllib.request import urlopen
from urllib.parse import urlencode
from xml.etree import ElementTree as ET
from datetime import datetime,timezone
import time
def qsearch(q,id,n=80):
 url='https://export.arxiv.org/api/query?'+urlencode({'search_query':q,'sortBy':'submittedDate','sortOrder':'descending','max_results':n})
 file=Path(f'evidence/aq{id}.xml')
 if not file.exists():
  try:
   with urlopen(url,timeout=50) as f: file.write_bytes(f.read())
   with open('evidence/arquery.tsv','a') as rec: print(datetime.now(timezone.utc).isoformat(),url,file,sep='\t',file=rec)
  except Exception as e: print(e,flush=True); return
 root=ET.fromstring(file.read_text())
 print(q,file,flush=True)
 for x in root.findall('{*}entry'):
  print(x.findtext('{*}id').split('/')[-1], ' '.join(x.findtext('{*}title').split()),', '.join(a.text for a in x.findall('{*}author/{*}name')),flush=True)
if __name__=='__main__':
 queries=['ti:"characteristic gluing"','ti:"null gluing"','ti:"event horizon gluing"','all:"vacuum naked singularities"','ti:"naked singularities" AND (cat:math.AP OR cat:gr-qc)','all:"twisted self-similar"','all:"Kerr stability" AND cat:math.AP','all:"gluing" AND au:"Unger"','all:"Einstein" AND all:"gluing" AND cat:math.AP','all:"singularities" AND all:"trapped surfaces" AND cat:math.AP']
 for i,q in enumerate(queries):
  qsearch(q,i)
  time.sleep(3.1)
