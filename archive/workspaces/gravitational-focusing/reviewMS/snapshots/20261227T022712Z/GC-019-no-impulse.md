# GC-019. The corrected trace and exclusion of impulsive Weyl curvature

**Scope.** This is a supplement to GC-011f and GC-013 for the comparison in the physical past. All statements are local on compact positive scale ranges, in the same affine marking. The last conclusion requires identification of **both** punctured sides by GC-014 and MS-3. It concerns the physical-past limit. In constructing the reference future end only its open regular negative side is retained, and no corresponding identification of the omitted positive side is used.

## 1. What the trace does

Use \(N=\partial_u,\ \mathcal P=C_{\bar m}B_m\), \(w=|u|/v\) and the conventions of MS-2a. The second equation of pair \(h=1\) reads exactly
\[
 N(W_2-\mathcal P)=\bar m W_1-2A_{\bar m}W_1-3 B_{\bar m}W_2
       -(N C_{\bar m})B_m+(\operatorname{tr} n)\mathcal P .     \tag{1}
\]
Indeed the term \(-C_{\bar m}W_0\) cancels by the trace-free Sachs identity \(N B_m=-W_0-(\operatorname{tr}n)B_m\). By the bounds in GC-013a the right side of (1) is \(O(1+\epsilon w^{-1/3})\) with the reserved tangential derivatives. Thus \(W_2-\mathcal P\) has a common trace in \(C^{m+2}_{v,\omega}\), bounded in \(C^{0,2/3}_u C^{m+2}_{v,\omega}\), and the smooth sequence converges subsequentially in \(C^{0,\beta}_u C^{m+1}_{v,\omega}\) for \(\beta<2/3\). For \(m=106\) these are orders 108 and 107. The geometric value for the reference is
\[
      r^{-2}(-K_0-C_0\mu_0/4-i\operatorname{curl}_0\eta_0)
\]
by GC-011 (12)–(13). In an adapted cut frame the same cancellation reads \(-K_{\rm cut}-(\operatorname{tr} n)(\operatorname{tr} l)/4+i(dh)_{12}\). It removes the trace-free transverse second fundamental form from that cut expression.

This determines the second entry in the **one corrected pair**, and hence one of the three potentially nonzero transverse current entries. In the uncommuted comparison current their limiting combination is
\[
 v\left( |\delta(W_2-\mathcal P)|^2+
             2|\delta W_3|^2+|\delta W_4|^2\right)\Big|_{u=0}.
\]
The other terms vanish in the cutoff limit by the weighted bounds and the \(O(w)\) normal velocities of \(L,m\), as in GC-013b–c. Thus matching all three traces kills this flux. In addition, the frame and regular connection traces and \(\operatorname{tr}n\) in (U1), with the stated tangential derivatives, supply zero initial differences in the transport part of (U3). The two-sphere Hodge estimate and the weighted primitive from a regular positive starting interval recover the difference of \(\widehat n\) on that side. A missing trace of \(\widehat n\) is never replaced by zero. The comparison further uses the bulk bounds for all five curvature components and the regular cap. In particular (1) by itself neither bounds \(B_m\) at the front nor identifies \(W_2\) or \(\mathcal P\) separately there.

## 2. Why a trace-free impulse requires a separate argument

For the smooth sequence \(B_{m,j}\to B_m\) strongly locally in \(L^p\) for all \(p<6\), including tangential derivatives at lower orders, and \(\operatorname{tr} n_j\) converges continuously. This is the deleted-strip argument of GC-013. Hence on every test density \(\varphi\,du\,dv\,d\omega\)
\[
 \lim_j\langle W_{0,j},\varphi\rangle
   =\int B_m\,\partial_u\varphi
       -\int (\operatorname{tr}n)B_m\,\varphi .                 \tag{2}
\]
The integrals on the right are with the indicated coordinate measure. Using the spacetime volume gives the corresponding differentiated volume factor. Thus there can be no *independent* measure added at the front. But, if a primitive had one-sided traces and integrable punctured derivatives with a jump \([B_m]\), the distribution already in (2) would contain \(-[B_m]\delta_{u=0}\). Ricci flatness alone need not exclude it.

For a local illustration take a planar screen and
\[
 g=-2(du\otimes dv+dv\otimes du)+(1+a u_+)^2\,dX^2
                                     +(1-a u_+)^2\,dY^2 ,
\]
on \(|au|<1/2\), with \(N=\partial_u,\ L=\partial_v\) and the normalized coordinate screen parallel along \(N\). Both open halves are flat. One has \(l=0,\ B_m=a\,{\bf 1}_{u>0}/(1-a^2u^2)\), and \(\operatorname{tr}n=-2a^2u_+/(1-a^2u_+^2)\) is continuous. Thus \(W_2-\mathcal P=W_3=W_4=0\), while the distributional Ricci tensor is zero and \(W_0=-a\delta_{u=0}\). Directly the only possible Ricci term is \(-f''/f-g_1''/g_1\), for the two factors \(f=1+a u_+,\ g_1=1-a u_+\); the two delta terms cancel. One can even approximate this locally by smooth vacuum metrics by solving \(f_j''=a\rho_j f_j,\ g_{1,j}''=-a\rho_j g_{1,j}\) from constant unit factors and zero derivatives to the past of a standard positive approximate identity \(\rho_j\). Integration shows bounded first derivatives, changes of size \(O(\delta_j)\) in the layer of width \(2\delta_j\), and outgoing slopes \(\pm a+O(\delta_j)\). The weighted squared extreme norm \(\int |u|^{4/3}|W_{0,j}|^2\,du\) is \(O(\delta_j^{1/3})\), although the extreme has a delta limit. This is a local illustration of the limitation of a trace or weighted bound, not a spherical filling satisfying the comparison hypotheses.

## 3. The conclusion after identifying the two sides

The exterior comparison gives the same \(f\), parallel screen and affine coordinates on the open negative side. The contraction in (U9) gives equality of the metric and frame components on the open positive annulus in these same coordinates, including \(B_m\) there. Only these two local statements are needed at the interface. The regular timelike charts farther in do not furnish the interface coordinates. Consequently \(B_m\), as the strong \(L^p\) limit just used in (2), equals the single glued SR reference coefficient almost everywhere on the full cylinder. The metric is the same continuous representative by the common metric trace. This conclusion uses equality of limit solutions. It requires no assertion of equality of any repaired metric with the reference.

For this actual reference the relevant regularity is GC-017 (19)–(21), including the **second** estimate of (21). In the reversed chart the normal coordinate is minus that affine coordinate, the tangential optical label is \(-U\), and the sphere relabeling is fixed and regular. On a compact positive-scale interval the metric has continuous first derivatives, and its second derivatives are bounded by \(C_\epsilon(1+|u|^{-1+\sigma})\) with \(\sigma>0\). All Christoffels therefore have common traces and locally integrable weak derivatives. The parallel frame has a common trace and bounded normal derivative by its linear transport with these continuous Christoffels. Since \(N=\partial_u\), \(B_m=\tfrac12 g(\nabla_m N,m)\) has a common trace and classical normal derivative bounded by \(C_\epsilon(1+|u|^{-1+\sigma})\) on both punctured halves. The last estimate is stronger than continuity of the trace and does not follow from a Hölder bound alone.

Integrate the first term on the right of (2) by parts separately on \(u<-\eta\) and \(u>\eta\). The boundary contributions converge to \((B_m(0^-)-B_m(0^+))\varphi(0)=0\). Dominated convergence for the classical derivative is now legitimate. Thus (2) is the locally \(L^1\) reference \(W_0\), with **no surface term**. Components \(W_1,\dots,W_4\) already converge strongly locally in \(L^p,\ p<6\), by the lower bounds of GC-013. Equivalently for the full coordinate tensor, the mixed-index formula \(\partial\Gamma+\Gamma\Gamma\) converges distributionally by strong \(L^p\) convergence of the connections for some \(p>2\). The two one-sided derivatives of the reference Christoffels are locally \(L^1\) and the boundary terms cancel by continuity. This gives the same conclusion for the entire Weyl tensor. None of these statements requires, or implies, uniform unweighted \(L^1\) convergence of the sequence of outgoing extreme curvatures.

