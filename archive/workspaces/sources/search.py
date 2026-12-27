import json,sys,urllib.request as u, urllib.parse as p,re
for term in sys.argv[1:]:
 try:
  page=u.urlopen("https://github.com/search?"+p.urlencode(dict(q=term,type="repositories"))).read().decode()
  data=json.loads(re.search(r'<script type="application/json" data-target="react-app.embeddedData">(.*?)</script>',page)[1])['payload']['blackbirdSearchRoute']
  print(term,data.get('result_count'),[(r['repo']['repository']['owner_login']+'/'+r['repo']['repository']['name'],re.sub('<.*?>','',r.get('hl_trunc_description') or '')[:90]) for r in data.get('results',[])])
 except Exception as e: print(e)
