import sys,time,urllib.parse as p,urllib.request as u,bs4,os
terms=["Burnett Einstein vacuum reverse conjecture","null dust vacuum high frequency Einstein","geometric optics Vaidya Einstein vacuum","high frequency backreaction characteristic Einstein","Vaidya stability vacuum collapsing dust","Vaidya high frequency gravitational waves vacuum","geometric optics Einstein equations non symmetry","small data stability of Vaidya spacetime"]
for term in terms:
 name='search-'+p.quote_plus(term)
 try:
  if not os.path.exists(name):
   time.sleep(3)
   html=u.urlopen("https://arxiv.org/search/?"+p.urlencode(dict(query=term,searchtype="all",order="-announced_date_first",size=50)),timeout=25).read()
   open(name,'wb').write(html)
  a=bs4.BeautifulSoup(open(name,'rb').read(),"html.parser")
  print("SEARCH", term, ' '.join(a.title.text.split()),flush=True)
  for r in a.select('li.arxiv-result'):
   print(r.select_one('.list-title a').text,' '.join(r.select_one('.title').text.split()))
 except Exception as e: print(e,flush=True)

