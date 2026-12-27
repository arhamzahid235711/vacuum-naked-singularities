from urllib.parse import urlencode
from urllib.request import urlopen
import json
for q in ('naked','cosmic censorship','Shlapentokh','vacuum Einstein','black hole','characteristic gluing','trapped surfaces','Kerr','Einstein vacuum'):
 try:
  import subprocess; s=json.loads(subprocess.check_output(['curl','-fsSL','https://hexagonmath.org/api/v1/works?'+urlencode(dict(q=q,limit=100))]))
  open('hx-'+q+'.json','w').write(json.dumps(s))
  print(q,s['page']['total'],[(t.get('id'),t.get('title')) for t in s['works'][:15]])
 except Exception as e:print(e)
