from html.parser import HTMLParser
import re,pathlib,html,sys
for fname in sys.argv[1:]:
 a=pathlib.Path(fname).read_text();print(fname,len(a))
 for entry in re.split(r'<li class="arxiv-result">',a)[1:]:
  d=re.search(r'arxiv\.org/abs/(\d+\.\d+)',entry)
  title=re.search(r'<p class="title[^"]+">(.*?)</p>', entry, re.S)
  if d and title: print(d.group(1),html.unescape(' '.join(re.sub('<[^>]*>', '', title.group(1)).split())))
