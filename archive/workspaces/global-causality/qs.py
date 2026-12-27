from arsearch import *
for i,q in enumerate(['all:"quasilinear" AND all:"conormal" AND all:"wave"','all:"rough" AND all:"null cone" AND all:"Einstein"','all:"wave" AND all:"conormal" AND all:"caustic"','all:"low regularity" AND all:"eikonal" AND all:"Einstein"','all:"bicharacteristic" AND all:"quasilinear" AND all:"Sobolev"','all:"light cone" AND all:"low regularity" AND all:"Einstein"','all:"quasilinear" AND all:"null hypersurfaces" AND all:"regularity"']):
 qsearch(q,i+10,22)
 time.sleep(3.2)
