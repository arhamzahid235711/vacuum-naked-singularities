import sys,urllib.request,urllib.parse,html,json,re,time
def search(q,typ='repositories'):
 url="https://github.com/search?"+urllib.parse.urlencode({"q":q,"type":typ})
 try:
  page=urllib.request.urlopen(url,timeout=18).read().decode()
  s=re.search(r'<script type="application/json" data-target="react-app.embeddedData">(.*?)</script>',page).group(1)
  p=json.loads(s)['payload']; p=p.get('blackbirdSearchRoute',p); print(q,p.get("result_count"))
  for r in p.get("results",[]): print(re.sub('<[^<>]+>','',html.unescape(r.get('hl_name',''))),re.sub('<[^<>]+>','',html.unescape(r.get('hl_trunc_description','') or ''))[:180])
 except Exception as e: print(type(e),e)
if __name__=='__main__':
 for q in sys.argv[1:]:
  search(q);time.sleep(1.3)
