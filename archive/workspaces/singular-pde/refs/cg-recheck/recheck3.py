import sys,time,urllib.parse as p,urllib.request as u,bs4,os
terms=["stability Minkowski borderline decay","Einstein equations critical Besov","Minkowski stability bounded L2 curvature","scale invariant Einstein equations global stability","vacuum Einstein global regularity small data","global characteristic existence Einstein vacuum null cone","small characteristic data Einstein vacuum stability","outgoing initial cone stability Minkowski","Minkowski stability weak asymptotic flatness","stability of Minkowski spacetime Shen","large data stability Minkowski Klainerman Nicolò"]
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

