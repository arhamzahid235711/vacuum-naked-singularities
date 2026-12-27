from urllib.parse import urlencode
import urllib.request as u,bs4
for name,base,param in [('ddg','https://html.duckduckgo.com/html/?','q'),('bing','https://www.bing.com/search?','q'),('google','https://www.google.com/search?','q')]:
 for j,q in enumerate(['Hexagon AI mathematical research OpenAI Hexagon conjectures naked singularities','"vacuum naked" instability proof gluing censorship 2026','"vacuum naked" site:anthropic.com OR site:openai.com','site:comptes-rendus.academie-sciences.fr Shlapentokh Weak cosmic censorship']):
  try:
   r=u.urlopen(base+urlencode({param:q}),timeout=12).read()
   open(name+str(j)+'.html','wb').write(r)
   t=bs4.BeautifulSoup(r,'html.parser'); print(name,j,' '.join(t.stripped_strings)[:400])
  except Exception as e:print(e)
