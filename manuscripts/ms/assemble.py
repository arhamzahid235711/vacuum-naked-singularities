"""Typeset the nonduplicated parts of the multiscale proof notes.
Run from any directory. The displayed mathematics remains TeX, never MathML.
"""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = here.parents[1]
work = root / 'research' / 'multiscale'
output = []
def send(x):
    output.append(x.strip()+'\n')

def source(name, start=1, end=None, *, before=None, after=None):
    """Select a unique file. Use stable headings where a proof has other variants."""
    file, = work.glob(name+'*.md')
    s = '\n'.join(file.read_text().splitlines()[start-1:end])
    if before:
        assert before in s, (name, before)
        s = s.split(before,1)[0]
    if after:
        assert after in s, (name, after)
        s = s.split(after,1)[1]
    return s.strip()

def cleanup(s):
    replacements = {
      'front-traces.md':'the cut identities in GC-011f',
      'MS-2-geometry.md':'MS-2e',
      'MS-2-current.md':'MS-2a–c',
      'MS-2-current':'MS-2a–c',
      'current (11) of MS-2-energy.md':'transverse current in UE-002',
      'MS-2-energy.md':'MS-2d',
      'and MS-2g.':'and UE-002, step 4.',
      r'{k\choose i}':r'\binom{k}{i}',
      '[arXiv:1306.6204](https://arxiv.org/abs/1306.6204)':'arXiv:1306.6204v2',
      'Write $\\mathcal R$ for any smooth algebraic expression in':'Let $\\mathcal R$ denote a smooth algebraic function of',
      'as in (G10)':'as in UE-002',
      'MS-2h':'UE-002', 'MS-2i':'UE-002', 'MS-2j':'UE-003',
      'MS-3-comparison.md':'the comparison lemma',
      'as read at 01:39 UTC':'',
      'The proof below is submitted for a fresh audit.':'',
      'A source of the local identities is the adjacent MS-2 series copied on 27 December 2026.':'',
      'as in the note':'as above',
      'Arzelà':'Arzelà',
      ', or the interior cap construction at the end of this note':'',
      ' or the alternative compact-diamond argument of UE-005':'',
      'The optional issue of satisfying literally the auxiliary definition of an RSR regular four-tuple after conformal normalization is distinguished at the end.':'',
      'This is a proof of the constraint and launch step.':'',
      'Rescale to $L=1$ and use the notation of MS-1.':'Rescale to $L=1$. Write $\u005cPhi(g,K)=(R_g+(\u005coperatorname{tr}_g K)^2-|K|_g^2,\u005coperatorname{div}_gK-d_x\u005coperatorname{tr}_gK)$ in Cartesian components.',
      'This note proves':'This section proves',
      'in this note':'in this section',
      'this note':'this section',
      'MS-3a.':'GC-013a.',
      'in this directory':'in the cited arXiv source archives',
      "I verified the publication metadata, not the formulas in that edition.":"The journal formulas have not been checked against that version.",
      'The regularity input is RSR Proposition 5.4 near the initial axes,':'The needed regularity input is the one described in GC-016 near the initial axes,',
      'MS-2 and MS-4':'UE-002–003 and UE-005–006',
      'from MS-2, MS-4':'from UE-002–003, UE-005–006',
      'MS-1–4':'UE-001–006',
      'of MS-4 give':'of UE-005 give',
      'GC-016d are available':'GC-018c are available',
      'MS-3a':'GC-013a', 'MS-3b':'GC-014b', 'MS-3c':'GC-014c',
      'MS-3':'GC-014',
      'GC-014 and GC-014':'GC-014',
      'of MS-2a–g.':'of MS-2a–f.',
      'UE-006 §§1–3':'the longer variant of UE-006 §§1–3',
      'The later cutoff example of GC-017e and the version of UE-006 §1 are optional alternatives to (F).':'The version of UE-006 §1 is an optional alternative to (F).',
      'For the raw family of GC-017 §§a–e this replaces the rough local theorem and continuation hypothesis in GC-016 §§c,d,f.':'For the raw family of GC-017 §§a–e we construct the required regular strips directly.',

      'in MS-3b':'in GC-014b',
      'of MS-3b':'of GC-014b',
      'in MS-3c':'below',
      'of MS-3c':'used below',
      'of MS-3a':'of GC-013a',
    }
    for a,b in replacements.items():
        s=s.replace(a,b)
    s = s.replace('{split}','{aligned}')
    s = s.replace('Hölder','Hölder').replace('§','\\S{}')
    s = s.replace('“',chr(96)*2).replace('”',"''").replace('–','--')
    return s

TOK = re.compile(r'(\\\[.*?\\\]|\\\(.*?\\\)|\$[^$]*?\$)', re.S)
def rawmath(m):
    a=m.group()
    if a.startswith(r'\['):
        assert '\n\n' not in a.strip(),a
        if a.count(r'\tag{')>1:
            content = a[2:-2].strip()
            assert content.startswith(r'\begin{aligned}') and content.endswith(r'\end{aligned}')
            return content.replace('{aligned}', '{align*}')
        return re.sub(r'(\\tag\{[^}]+\})\s*(\\end\{(?:aligned|split|gathered)\})', r'\2\1',a)
    if a.startswith(r'\('):
        return '$'+a[2:-2]+'$'
    return a

def encode(s):
    math=[]
    def save(m):
        math.append(rawmath(m))
        return f'@@{len(math)-1}@@'
    s=TOK.sub(save,s)
    assert '$' not in s and r'\[' not in s and r'\]' not in s, s[:500]
    s = re.sub(r'([%&_#])',r'\\\1',s)
    s = re.sub(r'(?m)^\\#\\#\\# (.+)$',r'\\subsubsection{\1}',s)
    s = re.sub(r'(?m)^\\#\\# (.+)$',r'\\subsection{\1}',s)
    s = re.sub(r'(?m)^\\# (.+)$',r'\\section{\1}',s)
    s = re.sub(r'(?m)^\* ',r'\\par\\noindent\\hspace{.5em}\\textbullet\\enspace ',s)
    s = re.sub(r'(?m)^([0-9]+)\. ',r'\\par\\noindent\\textbf{\1.}\\enspace ',s)
    s = re.sub(r'\*\*([^*]+?)\*\*',r'\\textbf{\1}',s)
    s = re.sub(r'\*([^*\n]+?)\*',r'\\emph{\1}',s)
    s = re.sub(chr(96)+'([^'+chr(96)+']+)'+chr(96),r'\\texttt{\1}',s)
    s = re.sub(r'@@(\d+)@@',lambda m:math[int(m.group(1))],s)
    return s

def include(text):
    send(encode(cleanup(text)))

def chapter(title):
    send(r'\chapterline{'+title+'}')

include(source('MS-theorem'))
chapter('II. Evolution of the repaired spatial data')
include(source('UE-001'))
include('# MS-2. A conformal current and parallel frame\n\n'+source('MS-2-current',5))
include('## MS-2d. Norms on a single rescaled annulus\n\n'+source('MS-2-energy',5,37))
include(source('MS-2-geometry',5,before='Here and in MS-2g'))
include(source('MS-2-geometry',86,86))
include(source('UE-002'))
include(source('UE-003'))

chapter('III. Limiting comparison and the marked cone')
include(source('UE-004',before='To identify the exterior, fix'))
include(source('GC-013',1,1)+'\n\n'+source('GC-013',5))
include('# GC-014. The two sides of the front\n\n'+source('GC-014',5,45))
ann=source('GC-014',48,96)
ann=ann.replace(r'Let \(G\) be the sum specified in MS-3b, including',r'Let \(G\) be the sum of')
ann=ann.replace(r'Here is the precise lower-order comparison with (U1) established.',r'Given the common traces (U1),')
ann=ann.replace(r'The missing \(M(\delta\operatorname{tr}n)\) may also be included explicitly.',r'Include also \(M(\delta\operatorname{tr}n)\).')
ann=ann.replace('Given the common traces (U1), Work','Given the common traces (U1), work')
first,rest=ann.split('\n\n',1)
include('## GC-014b. Comparison on the positive annulus\n\n'+source('MS-3-comparison',25,29)+'\n\n'+first+'\n\nWe claim\n'+source('MS-3-comparison',31,34)+'\n\n'+rest)
include('## GC-014c. Comparison through the regular centre\n\n'+source('GC-014',99,116))
include(source('MS-3-comparison',63,63)+'\n\n'+source('MS-3-comparison',71,82))
include('In parallel frames along the tube geodesics we have\n'+source('MS-3-comparison',85,89))
tmp=source('GC-014',117).replace(r'\tag{7}',r'\tag{U7}').replace('(7) and','(U7) and')
tmp=tmp.replace(r'+|\delta\Gamma_A|\big) .',r'+|\delta\Gamma_A|\big) .\tag{U8}')
include(tmp)
include(source('GC-019'))
include('## UE-004. Strong transverse topology\n\n'+source('UE-004',after='## Strong transverse topology'))
include(source('UE-005',before='## 5.'))
include(source('MS-4-fixed'))
include(source('UE-006',before='## 1.'))
include("## 1. Choice of regular completion "+source('UE-006',before='## 5.',after='## 1. Choice of regular completion'))

include(source('MS-6-damping'))

chapter('IV. The future end and maximality')
include(source('GC-012',1,1)+'\n\n'+source('GC-012',5,before='## Further proposed steps'))
include(source('MS-5-slab'))
include(source('MS-5-end'))
include(source('MS-R-reference'))

send(r'\appendix')
chapter('Appendix I. The characteristic problem and the prescribed data')
include(source('GC-028',before='## GC-028d'))
include(source('GC-017',before='## GC-017d'))
include(source('GC-010',1,1)+'\n\n'+source('GC-010',5))
include(source('GC-016',1,1)+'\n\n'+source('GC-016',5,before='## GC-016c'))
include('## GC-016c. The outgoing constraint in the power chart\n\nUse the affine power variable'+source('GC-016',after='Use the affine power variable',before='To construct the compatible geometric prescription directly'))
include('## GC-016e'+source('GC-016',after='## GC-016e',before='## GC-016f'))
include((root/'research/global-causality/GC-001-uniqueness.md').read_text())
include(source('GC-018'))
include(source('GC-023-condensed'))
include(source('GC-037'))
include(source('GC-011-shells'))
include(source('GC-015'))
include('# GC-017d–e. Verification of the reference junction and cone\n\n## GC-017d'+source('GC-017',before='Here is an explicit choice of the regular completion.',after='## GC-017d'))
chapter('Appendix II. The exact incoming prescriptions')
include(source('GC-027',before='## GC-027b'))
include(source('UE-014-homogeneous',before='## G.'))
include('# UE-016. Stationary angular estimates\n\n'+source('UE-016-stationary',5))
include(source('MS-7'))
include('## GC-026c'+source('GC-026',after='## GC-026c',before='The same statement holds across the finite compactified slab'))
include('## GC-020b'+source('GC-020',after='## GC-020b',before='The exponent'))
include('# GC-027b–k. Testing the true cut and closing the inverse\n\n## GC-027b'+source('GC-027',after='## GC-027b'))

chapter('Appendix III. The entire outgoing cone and the exterior')
include('# GC-024c–e. The long completion\n\n## GC-024c'+source('GC-024',after='## GC-024c',before='MS-R4 then yields'))
include('# GC-028d–f. The exterior identification\n\n## GC-028d'+source('GC-028',after='## GC-028d',before='## GC-028g'))
include(source('MS-R5'))
include(source('MS-R6'))
include(source('UE-024'))
include(source('GC-040'))
include(source('MS-R7'))
include(source('GC-029'))
include(source('GC-030'))
chapter('Appendix IV. Regular comparison')
send(r'\input{ms/regular}')
(here/'body.tex').write_text('\n'.join(output))


# Insert the regular marked-comparison proof. The optical equations and notation
# used here are local to this appendix and agree with the separate first paper.
first = (here.parent/'bridge.tex').read_text()
appendix = (here.parent/'maximal.tex').read_text()
opt = first[first.index(r'Our notation translates'):first.index(r'\step{Function spaces.}')]
appendix = appendix[:appendix.index('The construction of VC')]+r"""

\step{Affine equations used only in this appendix.}
We use $g$ for the metric of a cut, and local letters $X,N,W$ for covariant
second forms. This changes notation from the parallel frame in the main text.
"""+opt+appendix[appendix.index(r'\begin{theorem}'):]

# Preserve the earlier paper verbatim. Here only the collar and its Cauchy
# property are reused. PC supplies the common spacetime for the three applications.
left, old = appendix.split('The interior Sobolev requirement allows the\n', 1)
_, collar = old.split(r'\step{Recovering the tangential connection.}', 1)
collar, _ = collar.split(r'\step{Passage to the maximal spacelike development.}', 1)
appendix = left + r"""At spatial Sobolev index six the interior metric is locally $C^4$
in the adapted charts as proved in MS-5h. We require no preservation
of the top slice norm under a change of time coordinate.

""" + r'\step{Affine equations used only in this appendix.}' + old.split(r'\step{Affine equations used only in this appendix.}',1)[1].split(r'\begin{theorem}',1)[0] + r"""\begin{lemma}[MG collar]
Two such regular developments of the same marked data have a common
collar containing a spacelike surface Cauchy in both interiors
and in that collar. For a single smooth attached solution the graph
argument needs only the regular collar and the past-endpoint condition.
\end{lemma}
\begin{proof}
\step{Recovering the tangential connection.}""" + collar + r"""\end{proof}
\input{ms/comparison}
"""
appendix=appendix.replace('The timelike collars can be shrunk to an embedded common collar','Shrink the timelike collars to an embedded common collar')
(here/'regular.tex').write_text('\n'.join(l.rstrip() for l in appendix.splitlines())+'\n')
refs = (here.parent/'references.tex').read_text()
keys=set('AL AW CB Chr ChrBH Chrusciel Cz HKM KLR Luk LR RSR SR Twist Review Zheng Zhou'.split())
items = re.findall(r'\\bibitem\{([^}]+)\}(.+?)(?=\\bibitem|\\end\{thebibliography\})',refs,re.S)
s=r'\begin{thebibliography}{99}'+'\n'
for key,body in items:
    if key in keys:
        s+=r'\bibitem{'+key+'}'+body
s+=r"""\bibitem{LR2} J. Luk and I. Rodnianski.
Nonlinear interaction of impulsive gravitational waves for the vacuum Einstein equations.
\arxiv{1301.1072v2}.
\bibitem{Minguzzi} E. Minguzzi.
Causality theory for closed cone structures with applications.
\arxiv{1709.06494v4}.
\bibitem{Sbierski} J. Sbierski. On the existence of a maximal Cauchy
development for the Einstein equations --- a dezornification.
\arxiv{1309.7591v3}.
\bibitem{Paetz} T.-T. Paetz.
Conformally covariant systems of wave equations and their equivalence
to Einstein's field equations. \arxiv{1306.6204v2}.
\end{thebibliography}
"""
(here/'references.tex').write_text(s)
