import sys,time,urllib.parse as p,urllib.request as u,bs4,os
terms=["naked singularity vacuum","weak cosmic censorship Einstein equations","naked singularity instability","black hole formation vacuum","nonlinear stability Kerr","characteristic gluing vacuum","short pulse exterior stability","Shlapentokh-Rothman","An Wu naked singularity","asymptotic shielding black holes","affine Schwarzschild horizon gluing"]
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

