from arsearch import *
for i,q in enumerate(['ti:"characteristic" AND ti:"cone" AND all:"Einstein"','ti:"light-cone" AND au:"Chrusciel"','ti:"initial" AND ti:"cone" AND au:"Chrusciel"','all:"cone" AND all:"Cauchy" AND au:"Dossa"','all:"characteristic" AND all:"cone" AND all:"geometric uniqueness"','ti:"light cone" AND all:"Einstein" AND all:"data"','ti:"wave" AND ti:"Goursat"']):
 qsearch(q,i+20,26)
 time.sleep(3.2)
