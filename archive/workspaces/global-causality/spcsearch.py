from arsearch import *
queries=[
 'all:"bag of gold" AND (all:"initial data" OR all:"gluing" OR all:"Bartnik")',
 'all:"bags of gold" AND (all:"constraint" OR all:"initial data" OR all:"construction")',
 'all:"gluing" AND (all:"arbitrary mass" OR all:"prescribed mass") AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)',
 'all:"Bartnik" AND all:"horizon" AND all:"mass" AND (cat:math.AP OR cat:math.DG OR cat:gr-qc)',
 'all:"gluing" AND all:"asymptotically flat" AND all:"Schwarzschild" AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)',
 'ti:"initial data" AND (ti:"gluing" OR ti:"shielding" OR ti:"implant") AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)',
 'all:"trapped surfaces" AND all:"vacuum" AND all:"initial data" AND all:"gluing"',
 'all:"black holes" AND all:"initial data" AND all:"construction" AND all:"Mao"',
 'ti:"positive mass" AND (ti:"stability" OR ti:"counterexample")',
 'all:"vacuum" AND all:"prescribed" AND all:"asymptotic charges"',
 'ti:"Einstein" AND ti:"constraint" AND (cat:gr-qc OR cat:math.AP OR cat:math.DG)', 
 'all:"interior" AND all:"gluing" AND (au:"Chrusciel" OR au:"Corvino" OR au:"Carlotto" OR au:"Bieri")']
for i,q in enumerate(queries):
 qsearch(q,i+40,55)
 time.sleep(3.3)
