# GC-038. Technical check of MS-R7 for the direct prescriptions

**Verdict.** GC-001 applies to the small common rectangles of MS-R7b, including when the two old nonaffine clocks differ. I found no sign change or loss of derivatives needed. Read \(C^{64}\) on the regular sides locally off \(H\), with only the stated mixed norm uniform up to \(H\). In particular no bounded second pure affine derivative of the cut metric is required. The marking includes the crossing cut. This statement compares a supplied product with all the stated properties to either direct solution individually.

## Which coordinates have the 64 derivatives

In dilated units the reversed affine chart of GC-011a, not its depth shifted to vanish at the spatial slice, obeys
\[
             U=-v,\qquad z=-u,\qquad \omega=\Theta(\xi).
\]
Use the identity as the last map if the angles have already been returned to the original directions. Indeed at the fixed point the emitted unit ray reaches the edge at \(v=1\) with \(K=-N\), and has constant \(v,\omega\), \(\lambda=\Lambda(\omega)-u\) near the edge on the interior side by MS-7e. Homogeneity gives \(\lambda=\rho\Lambda(\omega)-u\) at \(v=\rho\). On the exterior this is the old outgoing affine normalization of GC-017d and GC-028d. Thus the offset is \(\Lambda_H=\Lambda\circ\Theta\) and there is **no angular differentiation of a variable radial displacement** in this transition at the seam. MS-7e gives the maps, inverses and offset with the needed reserves in \(H^j,\ j\le k-8\). In particular \(j\ge70\) is available. The mixed bound (SD6) of MS-6c, taking one fewer tangential order and smaller positive exponent in the limit, gives more than \(64\) tangential orders. The regular off-seam bounds follow on the annuli by the conormal estimates and on the old wedge by GC-018 with GC-027j. MS-R5a gives the full ordered product. MS-R5b away from this neighborhood only needs its low regularity choice for the marked-collar step. It is unnecessary to obtain 64 derivatives from the far compactified slab itself.

The proper half-turn and rotations preserve the marked crossing of the first solution by GC-027 and MS-7e. Hence its weighted first moment vanishes. Also \(\nabla F_{\rm hom}=\mathrm{Id}\) on the first axis by MS-7e, making the homothetically normalized tetrad parallel. The rotation in MS-R7a adds angular velocity \(k/\rho\), fixing the marking at \(U=-1\). It has no \(z\)-dependence and is smooth on every compact \(U\)-interval. The affine constraints used from MG are just the torsion, trace and trace-free second-form equations on open segments up to the nonconstant cut. The needed positivity of \(\phi'\) follows also from concavity and positive affine terminal slope.

## Optical rectangle check

In the \(z\) chart \(g^{Uz}=-1/2,\ g^{zz}=F,\ g^{zA}=P^A/2\). On \(H\), \(-2\nabla z\) has acceleration coefficient \(-F'(0)\), so GC-028b gives \(F'(0)=2\kappa/\rho>0\). In particular division by \(F/z\) is legitimate on a sufficiently short band at each fixed nonzero amplitude. The identities
\[
 \Gamma^z_{zA}=-\gamma_{AB}(P^B)'/4,\qquad
 \Gamma^z_{zU}=F'+P^A\Gamma^z_{zA}
\]
give the triangular recovery of \(P'',F''\) via \({\rm Ric}_{zi}\). The sole pure second transverse term of \({\rm Ric}_{AB}\) is \(-F\gamma_{AB}''/2\). The quantity \(F\gamma''\) has zero **boundary value** componentwise by the boundedness of \(\gamma'\), hence also after available tangential differentiation. This proves the initial step of the logarithmic induction. Even \(60-2j\) tangential orders on the first list and \(58-2j\) on the second suffice through \(j=16\).

The graph change gives \(g_{Uy}=-2Z_y\), \(g_{UA}=\gamma_{AB}P^B-2Z_A\), with \(g_{UU}\) equal to the squared shift by (R7.4). In GC-001 notation take \(\Omega^2=Z_y,\ b=-P+2\gamma^{-1}d_\xi Z\). The \(C^{13}\) coefficient check uses at most fifteen logarithmic derivatives including the two parameter slots. Through seven angular orders the worst lapse derivative is \(\partial_y\log\Omega=Z_{yy}/(2Z_y)\), bounded by the two-parameter estimate. For \(\bar\chi\) one needs \(b\) through eight angular derivatives, hence \(Z\) through nine, available from the eleven variations. Derivatives angular at fixed \(y\) of a coefficient at \(z=yW\) use just \(\partial_\xi|_z+(\partial_\xi\log W){\cal Z}\). All entries thus lie in the required \(L^\infty H^7\) class. The null equations hold on the open rectangle. No trace of \(Z_{yy}\) on \(y=0\) is needed.

On \(U=-1\) the cut \(y\) has old affine parameter \(\lambda=\Lambda_H(\xi)+y\). Derivatives of that displacement add only radical directions, so the marked metric is identical, and \(Z_y=1\) there. On \(y=0\) the common data are \((\gamma_0,-P_0,\Omega^2=\rho^{2\kappa})\) in metric, shift, lapse-squared order. Here subscripts denote boundary values in MS-R7b only. In fact
\[
 b_y|_{y=0}=-P'(0)\rho^{2\kappa}+2\gamma_0^{-1}d_\xi\rho^{2\kappa}.
\]
The common affine first jet therefore gives the common corner torsion by \(b_y=-4\Omega^2\zeta^\sharp\). GC-001 and integration of \(Z_y\) identify the two affine neighborhoods. Neither an old lapse comparison nor an extension of the graph coordinate to the whole exterior is being assumed.

**Source scope.** SR 213–22 states the interior homothety, lapse-renormalized chart and smooth central region. SR 234,246,254–59 and the specific construction statement 6496–99 concern the product and joined regularity. To apply MS-R7 to a supplied source solution use the latter regularity in the *joined affine* chart, with sufficient orders, true normalized axis and transported directions, attached product topology and same full marked data and cut. The words “a suitable coordinate system” alone do not verify this transition. RSR 195–98,213 give a double-null exterior and \(C^N\) boundary traces of metric and first derivative, which by themselves do not imply the uniform mixed affine bounds in a neighborhood or give an interior. Neither existential statement identifies the entire marked cone with either direct prescription. MS-R7 removes the earlier-piece and identical nonaffine-clock requirements of MS-R5 for these products. It does not identify two source outputs on seed equality alone.
