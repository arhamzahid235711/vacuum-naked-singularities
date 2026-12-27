# UE-006. Constraint-preserving continuation of the actual cone and preparation for MS-5

## Statement and hypotheses

Take the smooth genuine cones and the enclosed domains of UE-005. Work in the natural near-Minkowski marking until the final comparison. Assume that the chosen reference cone has a controlled regular completion after the spatial crossing, in the following precise sense. In the true marked affine parameter $\lambda$ and direction labels $\xi$, on a fixed segment from a neighborhood of the crossing through $\lambda=L_b+2$, its determinant-normalized metric $c$, with $\det_q c=1$, is $C^{87}$ close to the unit direction metric $q$ with size $C\varepsilon$. The affine factor $\phi$ is close to $\lambda$ there in $C^{86}$ with the same size. Require $c$ independent of $\lambda$ on $[L_b,\infty)$, with $\phi'$ positive there. Constants may depend on the chosen fixed $L_b$ and on the earlier parameters of the reference. Here $L_b$ is taken larger than the regular overlap. One can replace these assumptions by the equivalent controlled free conformal data on that finite interval and trace values of $\phi,\phi'$ from the preceding regular segment. Below we explain the choice of such a completion in the RSR construction. This is a choice on constructing the reference. Unspecified appended profiles with only angular smallness require separate verification of the radial estimates.

There are smooth outgoing free data from the true marked vertex, agreeing with the compact vacuum solution on an open crossing and corner overlap, with exact affine Raychaudhuri, a shear-free affine tail starting at a fixed parameter and positive slopes everywhere. They have
\[
 \begin{split}
 &\sup_{\lambda,\xi}\big(
          |c_j-c|+|\phi_j/\lambda-\phi/\lambda|+
               |\phi_j'-\phi'|\big)\longrightarrow0,\\
 &\sup_\xi\int_0^\infty\lambda\,|S_j-S|_q^2\,d\lambda
                  \longrightarrow0,\qquad
     \|\phi_j'(\infty)-\phi'(\infty)\|_{C^0_\xi}\longrightarrow0 .
 \end{split}                                                    \tag{O1}
\]
In fact $\sup_\xi\|S_j-S\|_{L^p_\lambda}\to0$ for $1\le p<6$. The topology here is that of the cone itself. These are characteristic data compatible with the vacuum corner and with the old compact solution. A solution of the further characteristic problem, such as the one required in MS-5, is needed to realize the entire future end. This note supplies its inputs, including a fixed two-sided overlap.

## 1. Choice of regular completion for a constructed RSR reference

Before the final constant dilation let $a_0$ denote the outgoing gluing parameter and write $U=-a_0^2$ for the cone being completed. On the compact overlap $a_0/2\le V_R\le a_0$ the ratio $V_R/(-U)$ is bounded above by the fixed number $a_0^{-1}$. The regular-strip estimates of GC-010 through this finite ratio, with sufficiently large derivative reserve, give small deviations from the flat values in any of the fixed orders required here. The change to the RSR angular gauge with shift along the other null direction is an ordinary transport on a compact regular region. Along $V_R$ fixed its trajectories run from $U=-V_R$ to $U=-a_0^2$. All ratios there are between $1$ and $a_0^{-1}$. The transport and its variational equations therefore give small high finite derivatives of the change and its inverse, allowing the constants to depend on $a_0$. Use also a few extra derivatives for the shift transformed by a first derivative of this map. Thus on the overlap the lapse, angular shift, and angular metric divided by $(V_R+a_0^2)^2$ have the requisite high-order smallness from $1,0,q$ in that gauge. This includes radial derivatives on this regular interval.

One can arrange the free appended profiles of RSR §8 as follows. Keep all data on the overlap. In this paragraph use the angular labels in which the outgoing generator is $D=\partial_{V_R}+b\partial_\theta$. Split the raw angular metric as $R^2c_0$ with $R=(\det_q\gamma)^{1/4}$ and $\det_q c_0=1$. Extend the logarithm $\log(q^{-1}c_0)$, the deviation $\log\Omega$, the shift $b$, and $R/(V_R+a_0^2)-1$ past $a_0$ in high finite $C^m$, with $m$ chosen larger than the orders being used. A finite linear combination of reflections with matching Taylor coefficients and a fixed-width cutoff gives such extensions, at cost depending on $a_0,m$. The logarithm is symmetric and trace-free in the reference metric $q$. Cut the first three deviations to zero on a fixed subsequent regular interval. Use the logarithm and exponential to preserve the normalized positive angular metric and lapse. For the raw conformal representative one can multiply the normalized metric by the square of any positive extension of $R$ agreeing on the original interval and equal to one after the cutoff; for example first extend $R/(V_R+a_0^2)-1$ as above and then use a separate positive radial transition of the background factor. Thus the raw gluing data agree exactly with the preceding solution and take the values $(q,1,0)$ beyond a fixed terminal parameter, which can be taken $\le2$ before dilation. Angular derivatives of the raw conformal factor remain controlled. The physical area factor is solved by the null constraint and is distinct from this arbitrary raw conformal representative.

In this gauge $D$ is proportional to the affine tangent and $\nabla_DD=2D(\log\Omega)D$: the null gradient of the retarded coordinate is affine and equals $\Omega^{-2}D$ up to its fixed normalization. The Lie labels are recovered by $d\theta/dV_R=b$, and $d\lambda/dV_R$ is a positive ray constant times $\Omega^2$ fixed from the old affine normalization. These are ODEs over a fixed compact interval with small high derivatives of their coefficients. The initial angular identification and clock are the ones from the preceding regular portion. In the original shift gauge $d\lambda/dV_R=\Omega^2$ with the unit vertex normalization of UE-004, unchanged by a pure angular coordinate change. This gives $1+O(\varepsilon)$ speed in scaled units, with high angular derivatives of its deviation, and the Lie-label map remains close to the identity. After the raw shift and lapse deviations vanish, the speed is constant on each ray and the Lie angular map is fixed. Pulling back the conformal class and normalizing its determinant gives precisely a $C^{87}$-small deviation in the marked variables on the required compact interval, with constant $c$ thereafter. Derivatives of the pullback require one additional derivative of the angular map. The affine origin at the crossing and its angular derivatives were fixed by the preceding regular geometry, including (R). Finally integrate $\phi''=-(1/2)\operatorname{tr}(S^2)\phi$ from the earlier regular segment. Gronwall and its differentiated equations on this fixed interval give the asserted regular bounds and positive radial derivative, by choosing the original small parameter sufficiently small after fixing $a_0,L_b$. The derivative remains constant thereafter.

This explicitly controlled choice is stronger than the angular estimate as printed in the RSR proposition on compatible outgoing gluing data (arXiv:1912.08478v2, §8, source lines 3772–3790). That angular estimate by itself does not imply small high radial derivatives. A rapidly oscillating high-frequency radial profile can have small angular derivatives of all orders with no small $C^{80}$ radial bound. The argument here uses the freedom to make a controlled choice, or assumes a fixed reference for which those bounds have been verified. The early data and their rough cut are unchanged.


## 2. A smooth approximation of the full preassigned profile

Use this on the whole reference with the regularity verified in GC-024c–d. The short prescription (F) uses only the overlap and §3. Choose $c_*>0$ as the constant called $c$ in UE-005 §4, decreasing it initially so that the available open regular collar of the true cones and the unchanged part of the preassigned reference both contain
\[
              2-4c_*\le\lambda\le 2+5c_*.
\]
The small data are chosen after this fixed interval, in particular $\varepsilon\ll c_*$. Set $V_0=1+c_*$. Write $c_j^{\rm true}$ for the normalized cone metric from the genuine null exponential map through that interval. By UE-005 this converges to the uncut reference germ in $C^{86}$ there. In the variant at issue here this is exactly the preassigned profile on this whole interval. In the sequel use
\[
              A_1=2+2c_*,\qquad A_2=2+3c_* .
\]
Keep all marked data through $A_1$, including the corner with the incoming face $v^+=V_0$ and a full neighborhood on both sides of it.

Approximate $H=\log(q^{-1}c)$ in $C^{85}$ on $[A_1,L_b+2]\times\mathbb S^2$ by smooth trace-free $q$-symmetric endomorphisms $H_j^\sharp$, constant in $\lambda$ after $L_b+1$. To see this explicitly first choose a smooth approximation of the constant tail matrix on $\mathbb S^2$. Subtract the true constant matrix using a fixed cutoff on the nonconstant interval and mollify the resulting compactly supported field on an extended finite interval in finitely many bundle charts, with smooth cutoffs and projection to the symmetric trace-free subbundle. Restore the cut-off smooth tail. Ordinary finite-order density holds with the spare derivatives. The resulting norms on the entire half-line, through order 85, are $O(\varepsilon)$ for all sufficiently late terms. Use the normalized round pullback specified below for the tail. The index $j$ can stand for any sufficiently small repair radius $a$ with the mollifiers taken at scale $a$ in fixed charts, or with a prescribed approximation tolerance tending to zero with $a$. None of the interpolations depends on the choice of a converging subsequence.

Choose a smooth $0\le\chi\le1$ equal to one near and below $A_1$ and zero near and above $A_2$. Define the new logarithm on this interval by
\[
 H_j=\chi\log(q^{-1}c_j^{\rm true})+(1-\chi)H_j^\sharp,
        \qquad c_j=q\,\exp H_j ,
\]
and use $q\exp H_j^\sharp$ afterwards. These are smooth positive normalized cut metrics. On the entire regular interval from the crossing onward they satisfy the smallness and convergence estimates in $C^{85}$ by the fixed-width interpolation. The derivatives of $\chi$ multiply differences tending to zero. Before $A_1$ there is no change from the true free data.

Set $S_j=c_j^{-1}\partial_\lambda c_j/2$ in this marking. Starting at $A_1$ with the exact $\phi_j,\phi_j'$ of the true cone there, solve
\[
                      \phi_j''=-\tfrac12\operatorname{tr}(S_j^2)\phi_j.
\]
On the initial constant-$\chi$ portion uniqueness gives the original $\phi_j$, so this is a smooth continuation of the actual cut metric $\gamma_j=\phi_j^2 c_j$. On $[A_1,L_b+2]$ the ODE and its differentiated versions through order 84 give
\[
 \|\phi_j-\lambda\|_{C^{84}}+\|\phi_j'-1\|_{C^{84}}\le C\varepsilon,
 \qquad \phi_j,\phi_j'\longrightarrow\phi,\phi'
                   \quad\text{in }C^{83}.
\]
For the angular derivatives the highest unknown solves a linear equation with the same bounded coefficient and the lower products are controlled by induction. Time derivatives follow from the system for $\phi_j,\phi_j'$. The initial values and convergence through high order follow from the actual regular geodesic segment, with one derivative spent on $\phi_j'$. On the tail,
\[
                  c_j=c_{\infty,j}(\xi),\qquad
                  \phi_j=A_j(\xi)\lambda+B_j(\xi) ,
\]
where $A_j-1,B_j$ are $C^{83}$ small and converge to the reference coefficients. In particular $A_j>0$. Earlier positivity including the vertex follows from UE-005 and this compact estimate. This proves global nonsingularity of the cuts at the level of the null constraint. Since both shears vanish past $L_b+1$, (M4) and the regular interpolation imply (O1) and the additional $L^p$ conclusions. The affine linear tail also gives uniform convergence of $\phi_j/\lambda$ on the unbounded interval by the two coefficient limits.

For exact round-cut asymptotic flatness one can use the following specific terminal approximation for GC-024d or the option of §1. Its Lie labels are related by a fixed sphere diffeomorphism $\Theta_\infty$ to the raw final round labels. The normalized tail is
\[
 c_\infty=(\det_q(\Theta_\infty^* q))^{-1/2}\Theta_\infty^*q .
\]
The map is close to identity in the ample finite orders. Smooth its logarithm in the exponential coordinates of $q$ at the identity map and exponentiate to get diffeomorphisms $\Theta_{\infty,j}$ converging in $C^{86}$, using the strict inverse margin and degree one. Use the analogous normalized pullback in the preceding tail approximation. This supplies a smooth Lie-propagated round $q_{r,j}=\Theta_{\infty,j}^*q$ and a fixed positive factor $D_j(\xi)$ with $c_{\infty,j}=D_j^2 q_{r,j}$. For general smooth terminal metrics the same existence follows from sphere uniformization. The variable $\widetilde v=D_j(A_j\lambda+B_j)$ is increasing and gives exactly $\widetilde v^2 q_{r,j}$ on the late cuts because moving a cut adds only multiples of the generator to its angular tangents. This change is used only for the round-cut assertion. The parameter of (O1) is still the original marked affine one.

## 3. The future clock, optical overlap and compactified regularity

On the true regular piece let $v_j^{\rm near}(\lambda,\xi)$ be the forward optical label $v^+$ restricted to $C_j$. Its difference from $\lambda-1$ is $O(\varepsilon)$ in $C^{86}$ in the indicated regular neighborhood, and $\partial_\lambda v_j^{\rm near}=1+O(\varepsilon)>0$. The optical and wave coordinate changes there are smooth with these bounds by UE-001–002 and the true geodesic estimates. On the whole *reference* sheet from this neighborhood outwards take $V$ to be its old optical label $V_R$ in the dilated units, including the specified shifted clock on the appended portion. In the spatial collar $v^+=V_R$ in the limit. Their values on the spatial slice are both its Cartesian radius divided by two. Their future-increasing eikonal equations have the same root there and their gradient rays are the same normal exponential flow. The old collar is available also strictly beyond the crossing. This proves $v_j^{\rm near}\to V$ there by regular continuous dependence. By GC-024c–d, $V-\lambda+1$ is small through order 87 and constant in $\lambda$ past $L_b$ with value $1-d(\xi)$. On $[A_1,\infty)$ use the same finite-interval smoothing as for $H_j^\sharp$ to approximate this scalar in $C^{85}$ by $H_j^{\rm clk}$, constant $1-d_j(\xi)$ past $L_b+1$. Set
\[
 V_j=\chi v_j^{\rm near}+(1-\chi)(\lambda-1+H_j^{\rm clk})
                         \quad(A_1\le\lambda\le A_2).
\]
Use the exact near label before this splice on the regular overlap, and the second clock afterwards. All derivatives of the fixed cutoff multiply small differences tending to zero. This clock is strictly increasing, agrees exactly with $v_j^{\rm near}$ on a neighborhood of the desired joining cut, and converges through order 85 to the selected reference clock. Only the regular part of the cone is being reparametrized. No uniform optical speed near the rough cut is required. The choice $H_j^{\rm clk}=0$ throughout gives the clock for (F) or the simpler auxiliary normalization of a regular completion. Only the choice converging to the original $V_R$ will be used for the full double-null identification in MS-R5.

Now make the constant length rescaling by $V_0$, so the physical metric in these units is $g^\sharp=V_0^{-2}g$. Write
\[
 v=V_j/V_0,\qquad \lambda^\sharp=\lambda/V_0,\qquad b_0=1/V_0,
 \qquad x=1-1/v,\qquad \Omega=1-x .
\]
Then $.9<b_0<1$ and on the regular part $\lambda^\sharp=v+b_0+O(\varepsilon)$ in $C^{85}$, exactly $\lambda^\sharp=v+d_j(\xi)/V_0$ past the beginning of the fixed tail. Use the true Lie labels $\xi$ throughout $C_j$. The nonaffinity of the vector $\partial_v$ is
\[
                 \kappa_{\rm ph}=\partial_v\log(\partial_v\lambda^\sharp).
\]
It is $C^{78}$ small in $x,\xi$ on $0\le x\le1$, zero on the affine part. Indeed the finite $v$ changes have bounded derivatives there, and the expression vanishes identically near infinity. The generator speed in the marked physical affine parameter has all indicated angular and mixed derivatives of its deviation from one of size $O(\varepsilon)$, and is exactly one in the common scaled units on the tail.

To check the nonaffine constraint directly put $\phi^\sharp=\phi_j/V_0$. In the $v$ clock the expansion is $2\partial_v\phi^\sharp/\phi^\sharp$ and the mixed shear is $\partial_v\lambda\,S_j$. Differentiating shows
\[
 \partial_v\theta_v+\tfrac12\theta_v^2+
       \operatorname{tr}\big((\partial_v\lambda\, S_j)^2\big)
                        =\kappa_{\rm ph}\theta_v .
\]
Since $\theta_v>0$ the prescribed nonaffinity is also forced by the metric and this constraint. Any resulting solution matching the corner and these cut metrics has the stated affine identification by the geodesic equation. The construction has changed the outgoing *free* data after a regular overlap. The remaining characteristic connection and curvature data are fixed by the corner and the characteristic hierarchy, and are not separately glued to the old reference.

On the compact interval before the constant tail the rescaled and compactified angular metric is
\[
 \bar\gamma_j(x,\xi)=\Omega^2\big(\phi_j(\lambda(v,\xi),\xi)/V_0\big)^2
                                        c_j(\lambda(v,\xi),\xi).
\]
It is $C^{80}$ close to $(1+b_0\Omega)^2q$ by the regular bounds and the clock inverse. Indeed $\lambda$ is the physical marked parameter, and moving the cuts by angle-dependent affine amounts contributes no additional terms to the induced metric. Fix $v_b$ large enough that both the affine and the constant conformal tails have begun for every $\xi,j$. It is independent of the repair. For $v\ge v_b$ the formula is exactly
\[
 \bar\gamma_j=\big(A_j+\Omega(A_j d_j+B_j)/V_0\big)^2 c_{\infty,j}.
                                                               \tag{O2}
\]
This is smooth to $x=1$ for each fixed filling, with the claimed uniform $C^{80}$ small deviation. The constants used on the remaining compact portion may depend on $v_b$ and hence on the fixed reference parameters. They do not depend on $a_{\rm fill}$.

To verify the full optical overlap, take $0<\rho<c_*/20$ sufficiently small and $\varepsilon\ll c_*$. For $|x|\le\rho$ the actual forward label satisfies $v^+=V_0/(1-x)>1+3c_*/4$. Consequently the cut of the true $C_j$ is strictly on the future side of its spatial crossing, in the known regular collar and before $A_1$. The full incoming segment from there to $u^\sharp=.195$, with $u^\sharp=u^+/V_0$, is available in the untrimmed UE-003 development. Indeed the upper ratio $.195/v$ is strictly below $1/5$ throughout this overlap, and the lower end to the fixed negative outer cut is in the known collar. The old solution is present on *both* sides of $v=1$. The restriction in UE-005 to a compact portion through that level does not discard the solutions used in this open comparison.

On these cuts $C_j$ has the graph $u^\sharp=U^\sharp_j(v,\omega^+)$ with $U^\sharp_j+b_0=O(\varepsilon)$ in $C^{85}$. The change between $\xi$ and $\omega^+$ on $C_j$ is $C^{85}$ close to the identity. Extend it constantly along the incoming rays. This is a function only of $v,\omega^+$, with the same bounds at all $u^\sharp$, since the original angular labels and the new labels are both transported by $N$. In the normalized metric the incoming affine vector is $N^\sharp=-2\nabla_{g^\sharp}v=\partial_{u^\sharp}$ on this overlap. The unshifted affine origin used for the exterior characteristic problem is
\[
       y_{\rm out}=u^\sharp-U^\sharp_j(v,\omega^+)-b_0 .
\]
At $C_j$ it equals $-b_0$. Its front value $f_{\rm out}=-U^\sharp_j-b_0$ is small with its derivatives, and **$y_{\rm out}-f_{\rm out}=u^\sharp$ exactly**. Thus no extra transverse derivative is introduced by changing the affine origin in the conormal norms. The angular map depends only on the tangential variables and preserves conormal bounds with the available finite reserve. The screen prescription on $C_j$ and parallel propagation give the same front-aligned screen up to an $SO(2)$ change constant along each incoming ray. Its scaled derivatives needed at the corner follow algebraically from the two frames on $C_j$, their positive square-root normalizations on regular cuts, and the angular change. The old aligned frame need only be taken through its regular collar here. Thus the physical corner including the clock, all transverse jets there and a full open overlap are supplied by the exact same smooth vacuum solution. For a simple derivative reserve take $k=300$ in UE-001–004, so the estimates through 240 in the original old gauge extend directly from $s=-c_o$ to the regular corner cut of $C_j$. Indeed on this small collar the unshifted coefficients have high ordinary bounds and the change of frame and origin uses $z,f$. The rotated connection costs at most one derivative of $z$, so even its further angular derivative through 240 costs at most 242 derivatives of $z,f$, inside the available reserve. The additional divided powers there are regular since $|s|$ is bounded below. Only the lower orders, through 80 for the regular angular map and through 30 for the incoming conormal traces, are used after conversion to the Lie labels. One does not assert a uniform $C^{240}$ bound on the map obtained by passing the marked rays through the rough band. The weighted incoming traces at lower orders include $W_0$ in the mixed norm, obtained by the original $v$ and angular Sobolev estimate with the weight inside the radial integral.

In particular the regular ball $t=1.1$ on the inside of $v=1$ in the scaled forward coordinates is available with the high ordinary bounds of UE-002. Its central portion has $V=5(1.1)/6<1$. In the annular portion $v\in[5(1.1)/6,1]$ and $u=1.1-v$ is between $.1$ and $.184$, separated from zero. Intersecting the compact domain of UE-005 with the portion before this regular spacelike cut changes the incoming joining segment to $U^\sharp_j(1,\omega^+)\le u\le .1$, with the corresponding spacelike ball as the other future face. It introduces no new past or lateral boundary. The temporal function from UE-003 agrees with this $t$ near the disk after the fixed dilation and near-identity label change. This verifies the compact-region hypotheses for the hyperboloidal continuation.


## 4. A different preassigned regular marking

Suppose the target marking at the same point is a different fixed future orthonormal tetrad. In the preceding direction sphere identify the new direction $\zeta$ with $\xi=\Psi(\zeta)$ by writing its unit null vector as $a(\zeta)$ times the preceding unit null vector, with smooth $a>0$. Then $a^2\Psi^*q=q$ by the null-cone tangent pairing in the tangent space. Use exactly the same Lorentz change in every approximating tetrad. The affine relation is $\lambda=a\widetilde\lambda$, and the new cone quantities are
\[
 \widetilde\phi=a^{-1}\phi(a\widetilde\lambda,\Psi),\quad
 \widetilde c=a^2\Psi^*c(a\widetilde\lambda,\cdot),\quad
 \widetilde S=a\Psi^* S(a\widetilde\lambda,\cdot).
\]
The last pullback is for an endomorphism. As elsewhere, angular variations of the affine value do not affect tangent pairings on the cone. The weighted integral in (O1) is unchanged on the corresponding generator, since $a^2\widetilde\lambda\,d\widetilde\lambda=\lambda\,d\lambda$ and the direction map is conformal. The slope just composes with the direction map. Thus (O1) holds in that preassigned marking too. The near-Minkowski regularity hypotheses for the auxiliary solution can still be verified in the original near-Minkowski frame.

## 5. Shorter-margin alternative and its limitation

The choice of larger ball in UE-004 gives the *fixed* overlap of §3 and is the main construction. For the alternative of UE-005 §5, two distinct issues arise if the available radius tends to the original crossing from below.

First, uniform high derivatives of the outgoing free data are still possible. For each $\sigma=1-\delta$ use the true reference outgoing face $U=-\sigma$ in a fixed smooth interval about its spatial crossing, including a fixed regular continuation beyond the crossing in the old exterior. Its natural affine clock and Lie labels are those based at $p_\sigma$. On the regular neighborhood its data converge in all the required finite ordinary orders to the data at $U=-1$ as $\delta\downarrow0$. Extend its normalized conformal metric by splicing to the target profile with a cutoff on a *fixed* subsequent interval, using logarithms as in §2. This produces a family of auxiliary profiles with uniform high bounds and convergence. For each *fixed* $\delta$ the regularized cone converges in the ordinary high norms to the corresponding auxiliary profile in an overlap after its crossing, possibly of width $h_\delta\downarrow0$. Make the change from the true to the auxiliary profile on a smaller interval of width $h_\delta$. Choose the filling sufficiently small at that fixed $\delta$ so the $C^{85}$ error there is $\le\delta\,h_\delta^{86}$, and choose any auxiliary mollification within the same tolerance. Cutoff derivatives through order 85 cost at worst $C h_\delta^{-85}$, hence the result still has uniform bounds and convergence. The same method treats the near-clock by comparison first with the original forward label $V_R$ restricted to the corresponding original reference face, which is optical and agrees with the spatial prescription at the crossing. The later transition from this auxiliary clock to $\lambda-\sigma$ uses the fixed subsequent interval. This proves the marked cone approximation assertion despite the shrinking width. Merely splicing the true data directly to the $U=-1$ profile on an interval proportional to $\delta$ would not justify an arbitrarily high derivative bound.

Second, a *fixed two-sided incoming optical overlap* for the full MS-5 hypotheses does not follow from the preceding small-width interpolation alone. If this auxiliary endpoint method is used only to reach the regular vertex and there is a fixed spatial and forward margin, §3 still supplies the fixed overlap. If the original forward estimates are themselves only available on $v^+<1$, the shrinking overlap would require either another extension or estimates with constants independent of the overlap. No such additional assertion is needed for the larger pre-gluing ball above. In particular the diagonal endpoint argument is not being used to justify a uniform overlap where none was given.

