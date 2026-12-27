from urllib.request import urlopen
from urllib.parse import quote, urlencode
from pathlib import Path
from datetime import datetime,timezone
q='twisted self-similar naked singularities instability vacuum Einstein'
q2='cosmic censorship nonlinear instability vacuum naked singularities AI proof 2026'
sites=dict(
arxiv='https://arxiv.org/search/?'+urlencode({'query':q,'searchtype':'all'}),
arxiv_new='https://arxiv.org/list/gr-qc/recent',
arxiv_export='https://export.arxiv.org/api/query?'+urlencode({'search_query':'all:"naked singularities" AND all:"vacuum"','sortBy':'submittedDate','sortOrder':'descending'}),
openalex='https://api.openalex.org/works?'+urlencode({'search':q,'sort':'publication_date:desc','per-page':20}),
inspire='https://inspirehep.net/api/literature?'+urlencode({'q':'title "naked singularities" and date > 2023','sort':'mostrecent'}),
crossref='https://api.crossref.org/works?'+urlencode({'query':q,'sort':'published','order':'desc'}),
semanticscholar='https://api.semanticscholar.org/graph/v1/paper/search?'+urlencode({'query':q}),
google='https://www.google.com/search?'+urlencode({'q':q2}),
bing='https://www.bing.com/search?'+urlencode({'q':q2}),
duckduckgo='https://duckduckgo.com/html/?'+urlencode({'q':q2}),
github='https://api.github.com/search/repositories?'+urlencode({'q':'"cosmic censorship" proof Einstein'}),
arxiv_ai='https://arxiv.org/search/?'+urlencode({'query':q2,'searchtype':'all'}),
)
with open('evidence/queries.tsv','w') as out:
 for name,url in sites.items():
  try:
   with urlopen(url,timeout=10) as response:
    b=response.read()
    Path('evidence/'+name+'.bin').write_bytes(b)
    message=f'{response.status} {len(b)} bytes'
  except Exception as e:
   message=str(e)
  print(datetime.now(timezone.utc).isoformat(),name,message,url,sep='\t',file=out,flush=True)
