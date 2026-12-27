from arsearch import *
import json
def search(q,i):
 url='https://api.openalex.org/works?'+urlencode({'search':q,'per-page':20,'select':'id,title,doi,publication_year,open_access'})
 file=Path(f'evidence/oa{i}.json')
 if not file.exists():
  try:
   with urlopen(url,timeout=30) as r: file.write_bytes(r.read())
   with open('evidence/arquery.tsv','a') as rec: print(datetime.now(timezone.utc).isoformat(),url,file,sep='\t',file=rec)
  except Exception as e:print(str(e));return
 print(q)
 for o in json.loads(file.read_text())['results']: print(o['publication_year'],o['title'],o['doi'],o.get('open_access',{}).get('oa_url',''),flush=True)
for i,q in enumerate(['Propagation conormal singularities quasilinear wave equations caustic','Rauch Reed wave focus nonlinear wave conormal regularity','nonlinear wave interaction conormal point singularity light cone','Einstein vacuum equation regularity cone geodesic timelike angular regularity null L2 curvature','Paradifferential geodesic quasilinear hyperbolic operators propagation singularities']):
 search(q,i)
