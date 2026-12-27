from arsearch import *
import json,subprocess
for i,q in enumerate(['gluing','vacuum initial data','Bartnik','Kruskal','Schwarzschild','positive mass theorem','Einstein constraints','black hole interior','obstruction-free']):
 url='https://hexagonmath.org/api/v1/works?'+urlencode(dict(q=q,limit=100))
 file=Path(f'evidence/hxspc{i}.json')
 if not file.exists():
  try:
   file.write_bytes(subprocess.check_output(['curl','-fsSL','--max-time','20',url]))
   with open('evidence/arquery.tsv','a') as rec: print(datetime.now(timezone.utc).isoformat(),url,file,sep='\t',file=rec)
  except Exception as e:print(str(e));continue
 print(q)
 for o in json.loads(file.read_text())['works']: print(o['id'],o['title'],flush=True)
 time.sleep(1)
