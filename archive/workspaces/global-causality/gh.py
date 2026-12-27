import urllib.request as req, urllib.parse as parse,json
from pathlib import Path
def fetch(url,name):
 file=Path('evidence',name+'.json')
 if file.exists(): return json.loads(file.read_text())
 try:
  with req.urlopen(url,timeout=40) as response:
   b=response.read()
   obj = json.loads(b)
   file.write_bytes(b)
   with open('evidence/github.tsv','a') as f: print(name,url,len(b),sep='\t',file=f)
   return obj
 except Exception as e: print(url,e);return {}
def search(q,name,kind='repositories',n=12):
 url='https://api.github.com/search/'+kind+'?'+parse.urlencode({'q':q,'per_page':n})
 j=fetch(url,name)
 print(q,j.get('total_count'))
 for x in j.get('items',[]): print(' ',x.get('full_name') or x.get('path') or x.get('html_url'),(x.get('description') or x.get('title') or '')[:155],x.get('updated_at'))
if __name__=='__main__':
 for i,q in enumerate(['"naked singularities"','"cosmic censorship"','gr-qc arxiv daily','Einstein equations gr-qc arxiv','arxiv math.AP daily','arxiv metadata json daily all categories','"Shlapentokh-Rothman" in:readme','"twisted self-similar" in:readme','"vacuum naked singularities" in:readme','"cosmic censorship" AI in:readme','"vacuum naked singularities"','"instability of naked singularities"']):
  search(q,'query'+str(i))
 for i,q in enumerate(['"naked singularities" "vacuum"','"cosmic censorship" AI proof','"Shlapentokh-Rothman"']):
  search(q,'issues'+str(i),'issues')
