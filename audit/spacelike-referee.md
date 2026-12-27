# Independent referee 2. The spacelike comparison

I examined the version of spacelike.tex present at 00:20 UTC on 27 December 2026. This report addresses the stated Cauchy-data assertion SPC. It does not assume that the original low-regularity RSR characteristic data can be put into this Cauchy class. I have not read any other referee reports.

## SP-R2-1. A necessary correction to the normalization

**Original text has a substantive error.** It defines the monopole $a$ and center value $b$ using the regular potential $V$. The conformal factor in the joins is instead $\Phi=d^2+t^2/r+V$. At small radius $\Phi=d^2+b+t^2/r+O(r^2)$. At large radius $\Phi=d^2+(a+t^2)/r+O(r^{-3})$. In the second reversed annulus the constant part after dividing by $a d |y|$ would be $1+t^2/a$ rather than $1$. With $t$ fixed and $d\downarrow0$ the squared norm of the metric deviation then has a nonzero lower bound of order $t^4$, whereas the admissible energy gap goes to zero with $d$. This violates the Mao–Oh–Tao smallness test. In the first annulus the old expression also drops $d^2/b$, harmless by choosing $d<t$, but the same correction fixes both.

**Repair.** Write $V=b_V+O(r^2)$ and $V=a_V/r+O(r^{-3})$ and define
\[
         a=a_V+p,\qquad b=b_V+\epsilon
\]
before choosing any scale. These remain between two strictly positive uniform bounds. Use these total coefficients in **all** scales, both joins, and the final Schwarzschild parameter, as follows:
\[
 S=\frac{m}{a d^2},\quad L=S t b^2,\qquad
 L_o=S a^2 d,\quad c_o=\frac d{2a}.
\]
This repair was reported to the author on discovery. After it, there is no need to assume any relation between $d$ and $t$ besides making them sufficiently small in the stated order.

## SP-R2-2. The external annular result

I checked Mao, Oh and Tao, *Initial data gluing in the asymptotically flat regime via solution operators with prescribed support properties*, arXiv:2308.13031v1. Section 1.1 fixes $A_r=B_{2r}\setminus B_r$ and uses restriction Sobolev spaces, equivalent to ordinary Sobolev norms on the fixed smooth annuli. Equations (1.3)–(1.8) give exactly the scaling and the smooth radial averages of Euclidean fluxes used here. Theorem 1.7, pp. 5–6, equations (1.14)–(1.21), does allow solutions on just $A_1,A_{32}$ in $H^s\times H^{s-1}$, $s>3/2$, and produces data in $B_{64}\setminus B_1$ equal to the prescribed pairs on the entire annuli. The additional enlargement hypotheses of Theorem 1.3 do not appear in Theorem 1.7. With $\Gamma=2$ the strict timelike, energy, center-plus-angular-momentum, and squared-Sobolev-norm tests are exactly those quoted. There is no extra requirement that these particular input annuli arise from nearby global solutions, obey a parity condition, contain no horizons elsewhere, or have independent non-KID hypotheses. A claim of smooth output for arbitrary smooth inputs from this theorem alone would need a persistence statement such as Remark 1.9. The present claim of the same fixed integer orders $s,s-1$ needs only the theorem.

For $(g,k)=(u^4\delta,0)$ the theorem's energy on $\partial B_r$ is $-\int\partial_r(u^4)\,dS$. For $u=1+c/r+O_{C^{s+1}}(c^2)$ the result is $16\pi c+O(c^2)$, uniformly on either fixed annulus. Smooth averaging leaves the leading term unchanged. The fluxes $P,J$ vanish if $k=0$. Every term of $C$ is odd under $y\mapsto-y$ if $g$ is even, so its integral vanishes. The physical ADM energy convention differs from this energy flux by $8\pi$.

## SP-R2-3. Shell constraints, regularity and the two joins

1. The transverse-traceless construction is valid. The symbol of $\Pi$ on a nonzero third-axis covector is $-|\xi|^2\operatorname{diag}(1,1,0)$, so applying the prescribed double projection to $\operatorname{diag}(1,-1,0)$ gives a nonzero tensor. The trace identity uses $\Pi^2=\Delta\Pi$ and $\operatorname{tr}\Pi=2\Delta$. Evenness and support are preserved.
2. For $f=|\sigma|^2/8$, its Newton potential $W$ is smooth, positive everywhere, has a positive minimum on the closed shell and decays as $O(r^{-1})$. The inequalities for $cW,CW$ have the correct order. The monotone Dirichlet argument on balls works because the nonlinearity plus $K V_i$ is increasing between the two barriers, and $f$ vanishes on neighborhoods of both origin and infinity. Local elliptic estimates for $-\Delta+K$ on nested compact subsets and the uniform positivity on the support of $f$ give local bounds through every fixed order independent of $B,\epsilon,p$. The limit is unique by applying the maximum principle to the decaying difference with a nonnegative compactly supported potential. It is even by uniqueness. The Newton integral formula follows by subtracting the decaying potential and using the bounded harmonic Liouville theorem. Thus
\[
 b_V=\frac1{4\pi}\int |X'|^{-1}f(X')\Phi(X')^{-7}\,dX',\qquad
 a_V=\frac1{4\pi}\int f(X')\Phi(X')^{-7}\,dX' .
\]
Both are bounded above and below uniformly. The expansion at infinity has no dipole by parity, and the regular center has zero first derivative. Uniform scaled derivative bounds follow by differentiating the Newton kernel on separated regions and the smooth center expansion, respectively.
3. In three dimensions the divergence of the covariant $k=\Phi^{-2}\sigma$ relative to $g=\Phi^4\delta$ is $\Phi^{-6}\partial^i\sigma_{ij}$ since $\sigma$ is trace-free. The trace and scalar constraint follow from $\operatorname{tr}_g k=0$ and $-8\Phi^{-5}\Delta\Phi=\Phi^{-12}|\sigma|_\delta^2=|k|_g^2$. The subsequent constant scaling by $S^2,S$ and every length-unit normalization preserve the vacuum equations. The shell itself is smooth away from $X=0$.
4. With the repair in SP-R2-1, on $X=ty$ and the fixed annulus $1<|y|<64$ one has
\[
   L^{-2}(X^* S^2g)=
        \left(1+\frac{t}{b|y|}+O_{C^{s+1}}(t^2)\right)^4\delta
\]
and $k=0$ since $64t<1$. The given data scaled at length $L$ have deviations tending to zero in $H^s\times H^{s-1}(A_1)$ because $L\to\infty$ as $d\to0$ at fixed $t,m$. The averaged charges are continuous linear functionals of these deviations. Making them and the deviations at most $t^2$ gives $\Delta E\asymp t$, $|\Delta P|+|\Delta C|+|\Delta J|=O(t^2)$, and squared norm sum $O(t^2)$. Uniformity follows from the bounds on $a,b$.
5. On $X=y/(d|y|^2)$ the factor $\Phi=d^2+ad|y|+O_{C^{s+1}}(d^3)$ gives $L_o^{-2}X^*(S^2g)=(1+d/(a|y|)+O_{C^{s+1}}(d^2))^4\delta$, and $k=0$ once $1/(64d)>2$. The reversal of radial orientation is crucial. In the local **$y$ coordinates** the larger-energy shell belongs on $A_{32}$, and exact Schwarzschild on $A_1$ has half the leading coefficient. Thus $\Delta E=8\pi d/a+O(d^2)>0$, $P,C,J$ differences vanish and the squared norm sum is $O(d^2)$. Inversion causes no orientation defect in the tensorial constraints. In the final coordinates $z=L_o c_o^2 y/|y|^2$ the exact metric is $(1+L_o c_o/|z|)^4\delta$. Its physical mass is $2L_o c_o=m$ exactly and its momentum is zero.
6. The two MOT regions are disjoint and each equality occurs on an open annulus. One can select any intermediate radius strictly inside each equality annulus as the gluing interface, so the final constraint equations hold across it at the given Sobolev orders without distributional terms. Continuing $0<|y|\le1$ adds an entire Schwarzschild end and a collar across the sphere $|y|=c_o$. The angular directions agree across both radial coordinate changes and the resulting cylinder is diffeomorphic to the original removed region. There is only one new end replacing the removed one. The chart-$x$ matching at infinity can be done by choosing the right endpoint of the radial interpolation sufficiently far out that the target radius exceeds the left one. Compact joins and equality with complete old data away from the replaced end preserve metric completeness.

The density statement concerns the relative compact topology **inside the class satisfying the displayed annular decay hypothesis**. Merely having ADM flux limits does not control all high-order rescaled annular norms in an arbitrary coordinate chart. If needed, add the words “of such one-ended data” to the corollary. A coordinate test is a pullback of the asymptotic region by $x\mapsto x+r^{-7}\sin(r^2)e_1$ smoothly turned on at large radius. Its first two metric derivatives still have enough decay for familiar ADM limits, while fifth derivatives of the scaled metric need not tend to zero.


## SP-R2-4. An independent annular proof for precisely the regime needed

**Why include it.** SPC correctly quotes the **statement** of MOT Theorem 1.7. In auditing its proof in the arXiv v1 text, I noticed apparent slips that should not become hidden dependencies of a new result. As printed, Lemma 5.8 asserts a vacuum extension of arbitrary small $A_1$ data to *all* of $\mathbb R^3$ with global weighted norm linear in the original norm. This cannot hold as stated. For Schwarzschild data $(1+\eta/r)^4\delta$ with $k=0$ on that annulus, a putative extension of local $H^s\times H^{s-1}$ norm $O(\eta)$ on $B_2$ would give a linearized flux $O(\eta^2)$ on the sphere $r=3/2$ by integration of the quadratic constraint remainder over its interior. The actual flux is $16\pi\eta+O(\eta^2)$. Only an exterior extension outside the inner hole is relevant to the paper's argument. The printed support of the conical correction in Lemma 5.8 also appears to need a radial truncation to avoid $A_1$. Furthermore §5.5 invokes improved six-bump bounds in the enlarged $A_{16}$, i.e. on $8<r<64$, whereas Proposition 5.7 records the improved bounds only on $r>16$. These observations concern the printed proof, not counterexamples to Theorem 1.7. Each looks repairable.

In SPC the two input solutions are **already available on a common larger annulus** and the nonenergy jumps are lower order. This permits a shorter independent proof below. It only needs the support-preserving *linear* operators of MOT Lemma 2.2, and does not use Lemma 5.8, Theorem 1.7, conic fields or nonlinear boosts. The finite-dimensional nonlinear correction below uses compact transverse-traceless tensors paired with their infinitesimal Euclidean motions. This particular proof was derived during the audit. Priority has not been checked.

### Statement for the two joins

Take $\Omega=\{4<|y|<8\}$. Suppose both vacuum data $(\delta+h_i,k_i)$ are defined on a fixed slightly larger annulus with
\[
       \|(h_i,k_i)\|_{H^s\times H^{s-1}}\le C\tau^2,\qquad s\ge5.
\]
Use the Euclidean linearized constraint fluxes of MOT (1.4)–(1.7) on the **spheres** $r=4$ in the inner data and $r=8$ in the outer data. Write $\Delta Q$ for outer minus inner, ordered as $(E,C,P,J)$. Assume
\[
       \Delta E=\tau^2>0,\qquad (|\Delta C|+|\Delta P|+|\Delta J|)/\tau^2=o(1).
\]
For all sufficiently small members of such a family the data can be joined with the same Sobolev orders, preserving the inner data on $r<4$ and the outer on $r>8$ wherever defined. The output deviation on the fixed annulus is $O(\tau)$.

### Linear inverse and projection

Write $\mathfrak C(h,k)=(\mathfrak H,\mathfrak M)$ for the constraints at $g=\delta+h$, with
\[
 \mathfrak H=\tfrac12(R_g+(\operatorname{tr}_g k)^2-|k|_g^2),\qquad
 \mathfrak M_j=\nabla_g^i(k_{ij}-(\operatorname{tr}_g k)g_{ij}).
\]
At zero the derivative is
\[
 P(h,k)=
 \left(\tfrac12\partial_i\partial_j(h_{ij}-\delta_{ij}\operatorname{tr}_\delta h),
           \partial_i(k_{ij}-\delta_{ij}\operatorname{tr}_\delta k)\right).
\]
Let $Y_i$, $1\le i\le6$, be the three translations and three rotations used by MOT. Define $\mathcal Q(f,F)$ by integrating $(f,y f,Y_i^j F_j)$ over $\Omega$ using Euclidean volume. For a compactly supported pair the linearized constraint has $\mathcal Q P=0$ by integration by parts. More generally the boundary terms are precisely the flux differences specified above. Choose a fixed bounded projection $\Pi$ onto $\ker\mathcal Q$ by subtracting smooth compactly supported moment representatives. They exist by the positive definite Gram matrices of the affine scalars and Euclidean Killing fields against a nonnegative bump positive on a ball.

Denote the source and correction spaces by the closures of smooth compactly supported inputs in the full-space norms $H^{s-2}\times H^{s-2}$ and $H^s\times H^{s-1}$, respectively, with tensor types understood. There is a bounded right inverse $\mathcal R$ for $P$ on zero-moment sources in these spaces. This is MOT Lemma 2.2 after fixed dilation, using the inverse trace reversal $u\mapsto u-(\operatorname{tr}_\delta u)\delta/2$ and the factor two for the first source. The extension to the closures follows by approximating and subtracting the fixed moment representatives. A direct derivation from the ordinary Bogovskiĭ divergence inverse is given below.

### Ten directions

Choose a smooth even Euclidean transverse-traceless tensor $\sigma_0$ compactly supported in $\Omega$ with $\int|\sigma_0|^2=2$ and with no nonzero infinitesimal Euclidean symmetry. For an explicit example take the nonzero even tensor from the double-projection formula of the manuscript, this time with a bump in a sufficiently small ball at the origin. Sum equal copies translated to the six points $\pm6 e_j$, then normalize. If $\mathcal L_Y\sigma_0=0$, disjoint supports imply the same for each individual copy because the Lie derivative is local. Its squared norm has barycenter the respective center, which must then be fixed by the flow of $Y$. A Euclidean Killing field vanishing at all six centers is zero.

For parameters $z=(a,b,c)\in\mathbb R\times\mathbb R^3\times\mathbb R^6$ near zero put
\[
     T_z=(h_z,k_z)
       =\left(\sum_{i=1}^6 c_i\mathcal L_{Y_i}\sigma_0,\ 
                    (1+a)\sigma_0(\cdot-b)\right).
\]
The tensor pairs are smooth in the parameters and supported strictly inside $\Omega$. Each component is transverse-traceless since translations and Euclidean isometries preserve those conditions, so $P T_z=0$.

Let $\mathfrak C_2$ denote the quadratic Taylor coefficient, with the factor $1/2$ included. Set $G(z)=\mathcal Q\mathfrak C_2(T_z)$. Then $G(0)=(-1,0,0,0)$. At $c=0$ the Hamiltonian part is exactly $-(1+a)^2(1,b)$ in the integrated scalar and center slots, and the momentum part vanishes. The derivative of the Hamiltonian part in $c$ at zero vanishes because there is no term bilinear in a metric and a second form. The derivative of the momentum part in $c$ uses the identity
\[
 \int Y^j\mathfrak M_j\,dV_g
 =-\tfrac12\int\!\left\langle k-(\operatorname{tr}_g k)g,\mathcal L_Yg\right\rangle_g dV_g .
\]
For compact fields this is direct integration by parts. At quadratic order on $T_z$ the volume correction on the left vanishes because the linear momentum constraint is zero. On the right $\mathcal L_Y\delta=0$ and $k_z$ is Euclidean trace-free. The derivative at zero in the $c_i$ direction is therefore
\[
     -\tfrac12\int\!\langle\sigma_0,\mathcal L_Y\mathcal L_{Y_i}\sigma_0\rangle_\delta
       =\tfrac12\int\!\langle\mathcal L_Y\sigma_0,\mathcal L_{Y_i}\sigma_0\rangle_\delta ,
\]
by invariance of Euclidean volume and inner product. This is half the positive definite Gram matrix of the six independent Lie derivatives. Thus $DG(0)$ is invertible with blocks $-2,-I_3$ and the displayed Gram block.

### Nonlinear solve

Let $B$ be any smooth radial cutoff interpolation of the two deviation pairs, equal to the corresponding solution on collars of the two boundary spheres. Then $\|B\|=O(\tau^2)$ and $\mathfrak C(B)$ has support away from the annulus boundary. Differential operators of order at most two in $h$ and one in $k$, Sobolev multiplication and matrix inversion give a smooth constraint map between the indicated spaces on the slightly larger annulus. Its Taylor remainder after the linear part has derivative bounded by a constant times the input norm on a small ball. For a correction $W$ in the supported space solve
\[
       W=-\mathcal R\Pi\big(\mathfrak C(B+\tau T_z+W)-P W\big).
\]
The residual belongs to the supported source space. Indeed this is true for smooth compactly supported $W$ because of the boundary collars, and the general case follows by continuity and approximation, working with a cutoff exceeding the closed annulus if necessary. At $W=0$ the right side is $O(\tau^2)$ since $P T_z=0$. Its derivative in $W$ is $O(\tau)$ on an $O(\tau^2)$ ball, uniformly for $z$ in a small fixed neighborhood. A contraction gives $\|W\|=O(\tau^2)$ and $\|D_zW\|=O(\tau^2)$ by differentiation, using $P D_z T_z=0$. Applying $P$ yields $\Pi\mathfrak C(B+\tau T_z+W)=0$ because $\mathcal Q P W=0$.

Taylor expansion on $\Omega$ gives
\[
 \tau^{-2}\mathcal Q\mathfrak C(B+\tau T_z+W)
      =\tau^{-2}\Delta Q+G(z)+O_{C^1_z}(\tau).
\]
Here $\mathcal Q P B$ uses only the boundary spheres and equals $\Delta Q$. The other linear terms vanish, and the omitted quadratic products include at least one $O(\tau^2)$ factor besides an $O(\tau)$ factor. The cubic error and its first parameter derivatives are $O(\tau^3)$. The limiting finite-dimensional map has a zero with invertible derivative at $z=0$. Stability under small $C^1$ perturbations gives a nearby zero. Concretely compose the residual with $DG(0)^{-1}$ and subtract it from the identity on a sufficiently small fixed closed ball. The derivative norm is less than $1/2$ there and the displacement at zero is arbitrarily small. This proves existence without a differentiability assumption in $\tau$. The constraints now vanish identically and positivity follows from smallness.

### Application to SPC

For the first join both the old rescaled data and the shell solve the constraints throughout $3<|y|<10$. The former are as small as desired on this fixed larger annulus by the assumed annular convergence applied at finitely many fixed multiples of $L$. The latter have norm $O(t)$ with the corrected coefficients. At sphere radii $4,8$ one has $\Delta E=16\pi t/b+O(t^2)$, and the other jumps are $O(t^2)$. Take $\tau=\sqrt{\Delta E}$. For the second join the inputs throughout the same fixed annulus again have norm $O(d)$ and $\Delta E=8\pi d/a+O(d^2)$, other jumps zero by parity. Thus both uses satisfy the special lemma. This gives equality on $A_1$ and $A_{32}$ by retaining the respective given exact solutions outside the smaller joining annulus.

### Optional derivation of the supported linear inverse

Use the classical Bogovskiĭ divergence inverse $\mathcal B$, mapping zero-mean compact sources on a fixed connected smooth annulus into compact vector fields with one-order Sobolev gain, and extending to the supported closures. For the scalar source $f$ with zero affine moments, $u=\mathcal B f$ has each component of mean zero since $\int u_i=-\int y_i f$. Apply $\mathcal B$ to each component and symmetrize. The double divergence is unchanged by symmetrization, hence is $f$.

For a vector source $F$ of zero translation and rotation moments, put $A_{ij}=(\mathcal B F_j)_i$. Then $\partial_i A_{ij}=F_j$. Each component $K_{ij}=A_{ij}-A_{ji}$ has zero mean by the rotational conditions. Write $V_{kij}=(\mathcal B K_{ij})_k$, and
\[
    U_{kij}=\tfrac12(-V_{kij}-V_{ijk}+V_{jki}).
\]
One checks $U_{kij}=-U_{ikj}$ and $U_{kij}-U_{kji}=-V_{kij}$. Thus $A_{ij}+\partial_k U_{kij}$ is symmetric and has divergence $F$. These formulas preserve support and the overall gain of one derivative. Invert the trace reversals as above. This gives an alternative to invoking the tensor version of MOT Lemma 2.2.


For completeness the only scalar Sobolev gain in this optional derivation also has a short proof. Cover the annulus $4<r<8$ by finitely many sufficiently narrow angular sectors. Each is star-shaped with respect to a ball near $6\omega_j$ on its central ray. In fact the projection of any point of that ball onto the direction of any point in the sector exceeds four, and the outer ball and solid narrow cone are convex. Decompose a compact zero-mean $f$ by a smooth angular partition and transfer its finitely many means along a spanning tree of the overlap graph, subtracting and adding fixed integral-one bumps in each overlap. This yields zero-mean pieces on the sectors with bounded $H^k$ norms for each fixed integer $k\ge0$.

On a single sector choose an integral-one smooth bump $\psi$ in the star ball. Define $\mathcal B f$ by integrating the vector-valued measures
\[
 \int_0^1\iint (y-z)\psi(y)f(z)\,\delta_{(1-t)y+tz}\,dy\,dz\,dt.
\]
Its support is compact in the sector for compact input. Differentiation against a test function gives divergence $f-\psi\int f$. With the Fourier convention $e^{-ix\cdot\xi}$, a component has Fourier transform
\[
 i\int_0^1\left[(\partial_i\widehat\psi)((1-t)\xi)\widehat f(t\xi)
       -\widehat\psi((1-t)\xi)(\partial_i\widehat f)(t\xi)\right]dt.
\]
Up to $t=1/2$ rapid decay in $\xi$ and boundedness of $\widehat f,\partial_i\widehat f$ by $C\|f\|_2$ give all fixed gains. For the rest take $a(t,\xi)=\langle\xi\rangle\langle(1-t)\xi\rangle^{-N}$, $N>2$. Both $\int_{1/2}^1 a(t,\xi)\,dt$ and $\int_{1/2}^1 a(t,\eta/t)\,dt$ are bounded uniformly in $\xi,\eta$. Multiply the formula by $\langle\xi\rangle^{k+1}$, use $\langle t\xi\rangle\simeq\langle\xi\rangle$, apply Cauchy–Schwarz in $t$ with weight $a$, and integrate in $\xi$ changing variables to $\eta=t\xi$. The two stated integral bounds give the norm estimate by $C_k(\|f\|_{H^k}+\|x f\|_{H^k})\le C'_k\|f\|_{H^k}$ on this bounded support. This proves the one-order gain, smoothness for compact smooth inputs, and boundedness on the zero-mean closures by approximation. The sector sum is the required annular operator.


## SP-R2-5. Spacetime inclusion by the overlap construction

**Finding.** The proposed overlap is a valid way to produce a full Cauchy development containing the right exterior, with no need to assume a domain-of-dependence comparison theorem for a nonclosed subset of another Cauchy surface. Here is my check.

* In both time directions the region $R=\{X>a+|T|\}$ of the regular Kruskal manifold is globally hyperbolic with Cauchy surface $R\cap\{T=0\}$. Indeed $T$ is temporal and $|dX/dT|\le1$. When followed towards $T=0$, the quantity $X-|T|$ cannot decrease. The regularity inequality is $T^2-X^2<1$ in the normalized Kruskal coordinates. A curve in the region $|T|>|X|$ moving towards zero decreases $T^2-X^2$ strictly, and a curve already satisfying $|T|\le|X|$ stays in that set by the speed bound. On the finite intervening $T$ interval the coordinates stay bounded, the singular locus is separated, and the unit sphere angular speed is bounded. Thus the only failure of reaching the slice would provide an interior endpoint and a causal extension. The right exterior $X>|T|$ is contained in $R$.
* The thin complementary piece can be formed in the actual Cauchy development given by Chruściel, arXiv:1112.5779v2 Theorem 1.1. Geometric uniqueness in a neighborhood of the exact compact band follows by local wave gauge uniqueness with identical coordinate Cauchy data. The isometries agree on smaller overlaps because they agree in value and first differential on the common open initial slice. Shrink uniformly on a slightly larger compact band. A timelike field equal to $\partial_T$ there extends by local timelike fields using convexity of the future cones. Its flow from the full Cauchy surface is injective for as long as used, because a timelike orbit cannot meet that surface twice. One can cut it off at smooth positive heights $d(x)$ as described. Use a complete auxiliary Riemannian metric on the original spacetime, ensure displacement of each small flow segment is less than one, and use spacelike upper and lower graph faces. The graph gradients may be made pointwise small by locally finite partitions on compact supports, with one fixed bump constant near the band. The time function $t$ is temporal after shrinking the tube.
* To justify compactness in that tube, take a past-directed causal curve in its upper half. If viewed in the original globally hyperbolic development it has no past endpoint, extend to the future from its starting point to make an inextendible curve there. Its starting point is chronologically future of the Cauchy slice, so the Cauchy crossing must lie to its past. That is impossible if it stays at $t>0$ in the tube. Thus it has a past endpoint in the original spacetime or meets the slice. Near an endpoint the displacement bound and compactness of closed bounded sets in the complete auxiliary metric imply compactness of the associated initial labels, using closedness of the original Cauchy surface. A limiting label gives the corresponding limiting tube point; choose the height cutoff strictly within a larger flow tube. The spacelike graph $t=d(x)$ cannot be reached from below by a past-directed curve, by a uniform strictly future orientation of $d(t-d(x))$ near any boundary point. The band trim $X<b-|T|$ cannot be crossed towards $T=0$ by the speed inequality. These facts force the required crossing. The negative-time argument is the reverse. In taking the trimmed piece keep the entire original side and stop at the indicated trim inside the band, without a second copy of the far side.
* The overlap is exactly $|T|<d$, $a+|T|<X<b-|T|$ with a slightly larger coordinate band available. The graph of the identification is closed in the product of the two open pieces. Indeed any sequence with limits in both has bounded $T,X$ in the compact band and limits representing the same numerical coordinates. Presence in the right piece forces the strict lower inequality, presence in the left the strict upper and height inequalities. Thus the limit is still identified. The quotient is Hausdorff since the quotient map is open and its equivalence relation is closed. It is second countable by openness and has the common metric in the overlap.
* A concise Cauchy proof in the union is available. Since $t=T$ on the overlap, the two temporal functions define one temporal function throughout the union. For any inextendible causal curve in the union, each connected component of its parameter preimage in either open piece is an inextendible causal curve **in that piece**. An endpoint there would extend the ambient curve or continue the connected portion within the open piece, by Hausdorffness. Thus a Cauchy crossing in the union exists since one such component always exists. Global strict monotonicity of the temporal function makes it unique. This argument also excludes any issue of repeated crossings of the open overlap.
* In Chruściel Definition 2.1 the spacetime regularity is local on spacelike slices. The glued spacetime meets it since each point is in one of the two original pieces. The Cauchy surface is the intended one, its pullback data are those of SPC, and the embedding is compatible in the sense just after Definition 2.1. For integer $s\ge5$ in spatial dimension three the inequality $s>3/2+1$ of Theorem 1.1 is satisfied, as are the regularity assumptions used in its proof to deduce Proposition 3.2. A common globally hyperbolic neighborhood of the Cauchy slice is obtained by geometric local uniqueness, as explained in the proof of Theorem 3.1. Its image in the maximal development has acausal initial slice, since it is the distinguished Cauchy slice. Proposition 3.2 extends that isometry to an injection on the whole constructed Cauchy development. This applies even if other parts of the maximal development are singular in their future.
* The whole Schwarzschild right exterior gives a regular conformal boundary for every retarded time, with generators affine in retarded time for the standard $r^{-2}$ conformal factor. If one also wants the RSR affine criterion, choose any fixed radial outgoing hypersurface in that exterior and start with affine tangent $dr/ds=1$. The paired future ingoing normal is $-(1-2m/r)\partial_r$ at the cut in advanced Eddington–Finkelstein coordinates. Its inward radial rate is constant along that ingoing ray and at most one. The affine length through half the initial radius is therefore at least half the initial radius for large cuts. This concerns the selected end only and requires no assertion of trapped surface formation from data initially without a horizon.

## SP-R2-6. Existing related theorems and priority limits

I searched arXiv and OpenAlex metadata and Hexagon's search API for mass-prescribing initial data gluing, interior extensions behind horizons, vacuum shielding, Bartnik mass without a horizon exclusion, and related terms. Query records are in evidence/spcquery.log, evidence/spcquery2.log, evidence/oaspc.log, evidence/hxspc2.log and the corresponding metadata files. The first Hexagon requests returned 403, but a direct public HTTP client retry returned search records. This is a selective literature check and not a priority determination.

* The classical motivation is already in the literature. Jauregui, arXiv:1806.08348v2, introduction under “Condition N”, attributes to Bartnik, *New definition of quasilocal mass*, Phys. Rev. Lett. 62 (1989) 2346–2348, the observation that permitting a small neck enclosing the given region would allow arbitrarily small ADM mass. I checked the statement in Jauregui rather than the original PRL. Stephen McCormick, arXiv:2401.05128v1, §3.1 p. 8, explicitly describes enclosing a domain by an arbitrarily small minimal surface and attaching a small Schwarzschild end. These references discuss the nonnegative scalar-curvature setting. They preclude novelty claims for the underlying geometric phenomenon. The exact vacuum constraints, unchanged prescribed interior and fixed end mass are additional requirements here.
* Mao–Oh–Tao, arXiv:2308.13031v1, Theorem 1.10 joins two asymptotic data sets under a positive timelike energy-momentum jump. A direct use in the original end orientation would not allow the final mass to be below the old energy. Its local annular form, Theorem 1.7, has the advantage exploited here that the energy is tested in each local coordinate orientation. These assertions were checked against the text and the printed proof issues are described in SP-R2-4.
* Anderson, Corvino and Pasqualotto, arXiv:2301.08238v1, §5 and Proposition 1.8, construct complete smooth scalar-flat metrics on $\mathbb R^3$ with infinitely many minimal spheres. Their construction uses a preliminary metric agreeing with Schwarzschild near its minimal sphere and then a conformal correction guaranteeing a nearby minimal sphere. That correction does not preserve the exact prescribed entire right exterior through the bifurcation sphere in the manner used here. The same section cites Miao's earlier one-sphere result, which I have not independently read.
* Hintz, arXiv:2210.13960v1, Theorems 1.1 and 1.2, inserts a small rescaled asymptotically flat data set near a suitable point of a background under a local absence-of-KIDs hypothesis and additional asymptotic regularity. That is a relevant alternative geometry. The stated SPC uses no genericity hypothesis, poses only rescaled annular decay, and retains the original interior at its own physical scale.
* Le Floch–LeFloch, arXiv:2610.39262v1, §1.2 and Theorems 4.1 and 8.1, describe complete vacuum gluing and independent choices of small total ADM vectors when prescribed Schwarzschild regions occupy selected angular sectors at infinity. The angular geometry differs from the full radial exterior and collar in SPC. Bieri–Chruściel arXiv:1612.04359v1 and Chruściel arXiv:1612.04523v2, Theorem 3.1 and Evolution Argument 3.2, concern interior extensions and future-complete outgoing foliations near spatial infinity. Such a foliation by itself would not guarantee the full late retarded-time part established by the exact Schwarzschild exterior here.
* I checked the scopes of Fang–Szeftel–Touati arXiv:2405.02071v2, Shen–Wan arXiv:2506.16117v1, Chen–Klainerman arXiv:2512.22704v1, and the two-ended Hexagon preprint 2612.05468v1 submitted by Toru Tanaka. The first concerns exterior data with a boundary in a black hole, the second formation of multiple trapped surfaces, the third an exterior construction prescribing dynamical scalars, and the last an apparent-horizon inequality for two-ended data. None of the abstracts or examined statements is a substitute for the theorem proved here. No verification of the machine-generated proof of that unrelated Hexagon claim is asserted.

**Conclusion.** The two normalization errors in the original shell equations are resolved by the total coefficients $a,b$ now present in the revised spacelike.tex. The overlap does give a full Cauchy development containing the Schwarzschild exterior. The announced MOT theorem suffices as a citation. The alternative proof in SP-R2-4 avoids the noted printed slips if a self-contained treatment of the special annular regime is preferred. I found no source explicitly proving this exact combination of weak annular decay, unchanged arbitrary vacuum interior, and arbitrary positive fixed Schwarzschild end with a complete right exterior and collar. The historical small-neck phenomenon is established and priority of this combination remains unverified.

