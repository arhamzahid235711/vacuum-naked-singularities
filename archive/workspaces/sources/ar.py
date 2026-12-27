import sys,urllib.parse as p,urllib.request as u,bs4,os
for term in sys.argv[1:]:
 name='search-'+p.quote_plus(term)
 try:
  if not os.path.exists(name):
   html=u.urlopen("https://arxiv.org/search/?"+p.urlencode(dict(query=term,searchtype="all",order="-announced_date_first",size=50)),timeout=25).read()
   open(name,'wb').write(html)
  a=bs4.BeautifulSoup(open(name,'rb').read(),"html.parser")
  print(term, ' '.join(a.title.text.split()))
  for r in a.select('li.arxiv-result'):
   print(r.select_one('.list-title a').text,' '.join(r.select_one('.title').text.split()))
 except Exception as e: print(e)
