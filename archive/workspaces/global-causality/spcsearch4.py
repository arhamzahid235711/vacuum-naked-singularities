from arsearch import *
qs=['all:"arbitrary" AND all:"Schwarzschild exterior" AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)','all:"mass" AND all:"neck" AND all:"initial data" AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)','all:"vacuum initial data" AND all:"gluing" AND all:"mass"','ti:"Bartnik" AND (ti:"overview" OR ti:"review" OR ti:"conjectures")','all:"bags of gold" AND all:"Schwarzschild"','all:"gravitational shielding" AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)','all:"initial data" AND all:"gluing" AND (au:"Corvino" OR au:"Oh" OR au:"Hintz" OR au:"Tao" OR au:"Mao")','ti:"Schwarzschild" AND ti:"gluing"','all:"initial data" AND all:"Penrose" AND all:"vacuum" AND all:"mass" AND all:"gluing"']
for i,q in enumerate(qs):
 qsearch(q,i+52,40);time.sleep(3.3)
