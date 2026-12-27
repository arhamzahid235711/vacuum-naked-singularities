from gh import *
def raw(name,path,force=False):
 src=name.split('/')[0]
 sha=json.load(open('evidence/'+src+'tree.json'))['sha']
 file=Path('evidence',src,path)
 if file.exists() and not force:return file
 file.parent.mkdir(parents=True,exist_ok=True)
 url='https://raw.githubusercontent.com/'+name+'/'+sha+'/'+path
 try:
  with req.urlopen(url,timeout=30) as r:
   b=r.read()
   file.write_bytes(b)
   with open('evidence/github.tsv','a') as f: print(path,url,len(b),sep='\t',file=f)
   print(file,len(b),flush=True)
 except Exception as e: print(e)
 return file
if __name__=='__main__':
 for path in ['README.md','paper/tex/sec21_scope.tex','paper/tex/sec1_intro.tex','paper/tex/sec17_af1.tex','paper/tex/sec18_af2.tex','paper/tex/main.tex','paper/tex/sec2_setting.tex','paper/tex/sec14_trapped.tex','paper/tex/sec4_pulse.tex','paper/tex/sec16_generic.tex','paper/tex/sec15_collar.tex']:
  raw('OctopusTide/vacuum-naked-singularities',path)
