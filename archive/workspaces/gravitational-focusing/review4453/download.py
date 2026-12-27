from pathlib import Path
import re, subprocess, html
from concurrent.futures import ThreadPoolExecutor
f=Path(__file__).parent
root=f.parent/"frozen4453d31"/"manuscripts"
refs=(root/"references.tex").read_text()
def fetch(ref):
    bib,id=ref
    target=f/"sources"/bib
    for uri in [f"https://arxiv.org/pdf/{id}",f"https://arxiv.org/pdf/{id}.pdf",f"https://arxiv.org/pdf/{re.sub(r'v[0-9]+$','',id)}"]:
        try:
            res=subprocess.run(["curl","-L","-A","Mozilla/5.0  math-reference-check","--max-time","40","--connect-timeout","15","-sf",uri],capture_output=True)
            if res.stdout[:4]==b'%PDF':
                target.with_suffix(".pdf").write_bytes(res.stdout)
                target.with_suffix(".url").write_text(uri)
                subprocess.run(["pdftotext","-layout",str(target.with_suffix(".pdf")),str(target.with_suffix(".txt"))],capture_output=True)
                print(bib,id,len(res.stdout),uri,flush=True)
                return
        except Exception as e: print(bib,id,str(e),flush=True)
    print(bib,id,"FAILED",flush=True)
pairs=[]
for bib,body in zip(*[iter(re.split(r"\\bibitem\{([^}]+)\}",refs)[1:])]*2):
    m=re.search(r"\\arxiv\{([^}]+)\}",body)
    if m: pairs.append((bib,m.group(1)))
with ThreadPoolExecutor(max_workers=3) as ex:
    list(ex.map(fetch,pairs))

