from raw import *
from concurrent.futures import ThreadPoolExecutor
def gather(name,subroutine):
 tree=json.load(open('evidence/'+name.split('/')[0]+'tree.json'))
 with ThreadPoolExecutor(max_workers=4) as pool:
  list(pool.map(lambda path:raw(name,path),[x['path'] for x in tree['tree'] if x.get('size') and subroutine(x['path'])]))
if __name__=='__main__':
 gather('0thernes/unsolved-black-hole-problems',lambda x:'05-weak' in x)
 gather('rhm137/arxiv-gr-qc-daily',lambda x:'arxiv-gr-qc-' in x)
 gather('K4rl-M4rx/arXiv-daily',lambda x:x.startswith('2026') and x.endswith('.md'))
