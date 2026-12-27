from arsearch import *
import json
queries=['Bartnik mass interior extension vacuum initial data no horizons prescribed small','vacuum gluing arbitrary Schwarzschild mass large interior initial data','bags of gold spacelike Einstein vacuum initial data asymptotically Euclidean','vacuum initial data localized gluing obstruction energy momentum equality','big black holes small mass vacuum Einstein initial data','asymptotically flat Bartnik mass without horizon condition zero vacuum','prescribed Schwarzschild exterior vacuum initial data gluing']
for i,q in enumerate(queries):
 url='https://api.openalex.org/works?'+urlencode({'search':q,'per-page':23,'select':'id,title,doi,publication_year,open_access'})
 file=Path(f'evidence/oaspc{i}.json')
 if not file.exists():
  try:
   with urlopen(url,timeout=20) as r: file.write_bytes(r.read())
   with open('evidence/arquery.tsv','a') as rec: print(datetime.now(timezone.utc).isoformat(),url,file,sep='\t',file=rec)
  except Exception as e:print(str(e));continue
 print(q)
 for o in json.loads(file.read_text())['results']: print(o['publication_year'],o['title'],o['doi'],o.get('open_access',{}).get('oa_url',''),flush=True)
 time.sleep(1)
