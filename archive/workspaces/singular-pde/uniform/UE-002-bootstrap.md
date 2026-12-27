# UE-002. Uniform continuation estimates on the mixed tops

This note proves the uniform estimate and chart improvement using the spin and geometric identities of MS-2a–g. UE-003 supplies the local continuation at a last top. Together with UE-001 these give existence on the full prescribed range. All orders are finite. A source of the local identities is the adjacent MS-2 series copied on 27 December 2026. The proof here specifies the bootstrap, initial and lateral faces, energy terms, their order of improvement and the constants. No estimates for a limiting exterior or a limiting cone enter.

## Formulation and domains

Use the orientation of evolution from the repaired spatial data. Write $a_{\rm fill}$ for their repair radius, $V_i=M a_{\rm fill}$ for the launch scale, and $V_b$ for a fixed outer scale with the margin of UE-001. Suppose $2V_i<V_b$. A solution is required on the full domain bounded by the initial ball and a top $V=R$, for every $V_i\le R\le V_b$. It may be constructed on the parameter domain, with the indicated coordinate identifications on overlaps. The following requirements describe the regular portion on which the estimate is made. Their qualitative openness and continuation are addressed in UE-003.

In the incoming chart use $v,y,\omega$ of UE-001, the actual propagated outgoing cone from the smooth centre, its graph $y=f(v,\omega)$, and $u=y-f(v,\omega)$. The tetrad parallel along $N=\partial_u$ is rotated by the constant-along-$N$ tilt $z_i$ of (G7) so $e_i u=L u=0$ on the cone. Thus
\[
 L=\partial_v+b^A\partial_A+a\partial_u,\qquad
 e_i=E_i^A\partial_A+c_i\partial_u,\qquad g(N,L)=-2.
\]
Use $s=u/v,\ w=|s|$, $r=v-u$, $t=v+u$, $x=r\omega$. On $t>0$ write $q=|x|/t$. Choose a fixed $c_o<1$ so close to one that $s=-c_o$ is in the spatial collar. Smallness of $f/v$ ensures this throughout the bootstrap. Use the full annulus $-c_o\le s\le1/5$, with $V=v$ there. The strip to $y=-v$ is always supplied by the known collar. This avoids applying spherical Sobolev on partial angular cuts caused by the moving initial boundary. The cut $s=-c_o$ is spacelike since $g^{-1}(du+c_o\,dv,du+c_o\,dv)=-c_o-a+\sum_i c_i^2$. In particular its initial flux has the correct orientation. There is no sign assumption on individual timelike sides $s>0$.

For clarity distinguish the tilt $z_i$ from the Cartesian normal coordinates $Z$ below. Write $y_{\rm pol}=(t,x)$ in the regular annulus. Use $Y=y_{\rm pol}$ down to $q=0.65$, including the switch at $q=2/3$. In the centre construct $Z=(\tau,X)$ as inverse labels for the timelike geodesic with start and initial velocity in the polar Cartesian basis
\[
 p_0=(\tau/8,(3\tau/32)\mathbf e_1),\qquad
 U_0=(7\tau/8,X-(3\tau/32)\mathbf e_1).
\]
Use $|X|\le.66\tau$, and affine duration one. In the overlap set $Y=y_{\rm pol}+\zeta(q)(Z-y_{\rm pol})$ where $\zeta=1$ for $q\le.60$ and zero for $q\ge.65$, extending by $Y=Z$ farther inside. Write $Q=|\mathbf Y|/Y^0$. Continue the incoming chart along its own rays to $q=.57$ as needed for the overlap. It suffices to use $Z$ on $Q\le.655$ and both maps on $.58\le Q\le.655$, with fixed slightly larger working neighborhoods. These numerical gaps accommodate strict inverse-function margins. In particular evaluation at an earlier base at $Q=.75$ is in the polar Cartesian chart. On the fixed initial patch near the start, use the same construction down to a sufficiently small fixed fraction of $V_i$, furnished by UE-001, and then the original regular coordinates.

Define $V$ in the overlap by $\max(v,5Y^0/6)$, by $v$ farther out and by $5Y^0/6$ farther in. Its top consists of the annulus just specified with $v=R$, and the spacelike ball $Y^0=6R/5$, $Q\le2/3$. Indeed the switch solves $v=5(v+u)/6$. In the region of interpolation the second branch strictly dominates for sufficiently small coordinate deviations. The differential $dv$ is future increasing null, $dY^0$ is future increasing timelike in the regular part. The continuous time $V$ is nondecreasing on future causal curves. There is also a strictly temporal function $t$ in the annulus continued as $Y^0$ to the centre. These statements only require the zeroth-order metric margins below.

## Bootstrap

Take $k\ge80$ as in UE-001, $\ell=\lfloor k/2\rfloor+1$. For the later high-order cone assertion take $k=300$ to allow a reserve even on the short collar outside $s=-c_o$. Rescale any interval $R/2\le V\le R$ by its endpoint $R$, truncating at $V_i$ when necessary. Also use doubled intervals $r_0\le V\le2r_0$ in the same sense, or their truncated portions. The two conventions are equivalent. On each shell all lengths are in units of its radius, curvatures in inverse squared units, connection coefficients in inverse units and the angular coordinates unscaled. Write $D=(\partial_v,u\partial_u,\partial_\omega)$ in scaled annular coordinates and use finite nested sphere patches. Write $S_j$ for the sum of the spacetime $L^2$ norms through $j$ such derivatives, and $M_j$ for the sum with mixed norm $L^2_v L^\infty_u L^2_\omega$. Use $H^j$ of $(v,\omega)$ for traces. The angular supremum is never part of the highest-order $M_j$ measurement.

Define the following scale-invariant quantities and take their suprema over the shells in the existing development.

1. The annular curvature norm is
\[
 \mathcal A=S_k(w^{2/3}W_0)+S_k(W_1)
           +\sum_{h=2}^4 S_k(w^{-1/4}W_h).
\]
Equivalently put each power outside $D$ in the norm. The derivatives of powers at zero are understood by their conormal restrictions from the two sides. Include at orders through $\ell$ the mixed bounds (8), namely the weight $w^{2/3}$ on $W_0$ in $L^\infty_vL^2_uL^\infty_\omega$ and the weight $w^{1/6}$ on the other entries in supremum. In addition include $w^{7/6}D^{\le\ell}W_0$ in supremum. The regular interior norm is the $L^2$ sum of $\nabla^j W$ through $k$ and its suprema through $\ell$ on $Q\le .74$, measured in a frame algebraically orthonormalised from $Y$. On regular overlaps these are the same tensor measurements up to bounded transformations, with bounded inverse.
2. With $\Gamma,\Gamma_-$ as in (9), include $M_k$ and pointwise bounds through $\ell$ on
\[
 \Gamma=(b,a/u,E-E^\circ,c/u,A_X-A_X^\circ,
       B_L,C_m-C_m^\circ,C_{\bar m},w^{-3/4}C_L),\qquad
 w^{1/6}\Gamma_-=w^{1/6}(B_m,B_{\bar m}+1/r).
\]
Here $X=L,m,\bar m$ and $m=e_1+i e_2$. The same scaled norms in real notation use (G1). The incoming coefficients $n$ include both trace and shear. Also include $S_k$ of an extra round angular derivative of $n+I/r,l-I/r$, $M_k$ of one extra such derivative of $\operatorname{tr}(n+I/r),\widehat l$, $H^{k+1}$ of $f,z_i$ and $H^k$ of $H=d\operatorname{tr} l+(\operatorname{tr}l)h$ at zero. Use the same smooth round screen transitions as at launch.
3. In $Q\le.8$ include the scaled $C^3$ differences from the flat metrics in the existing regular charts and $C^4$ differences of the transitions from the model identity. Assume their inverses, the angular and front Jacobians on individual cuts, and the geodesics used in the definitions are regular, on the open chart neighborhoods described above. For the anchor geodesics require they stay in $Q<.8$ with $Y^0$ bounded below by $0.10$ times the endpoint time, measured in the regular region. These are strict at launch. For the angular flow of the front only invertibility on fixed compact scale subintervals is required.

The bootstrap size for every listed norm is $B=e_*^{3/4}$ with $e_*=C_0\epsilon_0$. Constants in equivalent formulations of the norms are fixed before choosing $C_0$. The initial values on $[V_i,2V_i]$ have size at most $C_M\epsilon_0$ by UE-001. For quantities on short final intervals use their nonnegative integral or the supremum as appropriate. Sobolev estimates used to improve those suprema at a final point are applied on an earlier full interval of comparable size ending at that point, or in the launch patch. When integrating an entire final shell one can use its union with the preceding full interval. This costs a fixed factor and evaluates no point beyond the existing top. In particular no Sobolev constant depends on the length of a last partial interval.

We prove improvements to $C e_*$, with constants independent of $a_{\rm fill}$. Thus all listed quantities are strictly smaller than $B/2$ for sufficiently small $\epsilon_0$. Positive front cut metrics and regular caps have separate strict margins.

## Algebra required before improvement

Use the physical frame identities (G1)–(G4), in particular
\[
 N\Gamma_{XYZ}=R_{ZY N X}-n_{Xi}\Gamma_{e_iYZ},\qquad
 N X^\mu=-h_X\delta^\mu_u-n_{Xi}e_i^\mu,\qquad
 N\operatorname{tr}n=-|n|^2,\quad
 N\widehat l=-\operatorname{symtf}(nl).
\]
For the spin coefficients this gives $N B_m=-W_0-(\operatorname{tr}n)B_m$ and $NC_{\bar m}=-(nl)(\bar m,\bar m)/2$. Thus for $P=C_{\bar m}B_m$,
\[
 -C_{\bar m}W_0=NP-(NC_{\bar m})B_m+(\operatorname{tr}n)P.
\]
This is the exceptional second row of pair one in MS-2a. The signs follow from $B_m=n(m,m)/2$, $R_{mNmN}=2W_0$ and the trace-free Riccati equation. The first weighted and angular product bounds, already at bootstrap size, are
\[
 M_k(w^{1/6}P)+S_k(w^{-1/4}P)
            +S_k(\partial_\omega P)+S_k(uNP)\le C B^2.       \tag{A}
\]
Indeed products in $M_k$ place the largest derivative in $L^2_\omega$ and the others in supremum. Lower derivatives up to $\ell+2$ of an $M_k$ quantity are pointwise bounded by applying two angular Sobolev derivatives and then the one-dimensional $v$ inequality at fixed $s$, since $\partial_v|_s=\partial_v+s\partial_u$ is conormal. For one extra angular derivative of $P$ use the $M_k$ angular bound of $\widehat l$ against the weighted incoming coefficient, or the $S_k$ angular bound of $\widehat n$ against $\widehat l$. If a top undifferentiated-in-angle factor is used, the other factor has the lower derivative count available. For $uNP$ use the two Riccati identities and $|u|\lesssim w^{2/3}$. The inequalities $4/6<1$, $2/6+1/2<1$ make all the asserted squared integrals finite. This step has not used geometric improvement.


## Curvature estimate

Let $Y^I=\mathcal Z^I W$ be the polar Minkowski lifted commutations of MS-2c, interpreted by the abstract polar frame. Those commutations act on the two first-order residuals by the primed indices $(\bar q,-\bar p)$, since the rows are $F(\bar q),-F(\bar p)$ for the contracted divergence $F$. This fixes the off-diagonal signs. The rotations and $v\partial_v\pm u\partial_u$ span conormal derivatives on the annular patch. Here the radial combination of boosts is $\sum\omega_i Z_i=v\partial_v-u\partial_u$. If a pullback replaces an outgoing $q$ spin argument by $p$, it costs a factor $O(u)$ because the model cone is invariant. Conormal derivatives preserve this vanishing order. Consequently the squared sum
\[
 \mathfrak D_A=\sum_{|I|\le k}\left(
       w^{4/3}|Y_0^I|^2+|Y_1^I|^2+
             w^{-1/2}\sum_{h=2}^4|Y_h^I|^2\right)
\]
is equivalent to the corresponding squared $D$ norm density, by induction over word length. In particular $W_0$ leakage to entry $h$ has $O(u^h)$, and $W_1$ leakage to entry $h\ge2$ has $O(u^{h-1})$. These are pointwise coefficient assertions.

Use the four first-order currents in (4) of MS-2b with weights
\[
 k_h=\big(u^2+\mu v^2 w^{4/3}\chi(w),\ 2u^2+v^2,\ u^2+2v^2,\ v^2\big)_h
\]
where the fixed cutoff is one below $1/16$ and zero above $1/8$. In pair one only replace $Y_2^I$ by $Y_2^I-P_I P$ where $\Pi N(P_I P)$ is the diagonal second-row commutation of $\Pi NP$. This is needed in both rows of that pair. All other pairs use the genuine curvature entries. The current is future causal since each summand formed from any two complex scalars $A,B$,
\[
 |A|^2L+|B|^2N-2\operatorname{Re}(\bar A Bm),
\]
is future null or zero. Multiply by $(1-\lambda\operatorname{sgn}(s)|s|^{1/2})/v$, summing words. The cutoff and multipliers are global scalar functions. If local representatives of the correction are used, patch by nonnegative angular partitions. Uncorrected currents agree on overlapping dyads and the remaining partition derivative errors involve a correction.

Here are the error estimates to use with this current.

* The principal perturbations of (1) are conormal with regular (9) coefficients, since $N$ is unchanged. In their commutators with the lifted fields the terms of order $k+1$ on curvature cancel by equality of the vector-field principal symbols. Each product has at most $k$ derivatives on each factor and at most $k+1$ in total, so the smaller count is $\le\ell$. When the large count is on the coefficient use $M_k$ against the mixed estimate for the low $W_0$ and the pointwise estimate for all the others. When on curvature use the pointwise coefficient bounds. Pair zero has weight $w^{2/3}$ and all other pairs have an extra $u$ on a $W_0$ contribution in these terms. Thus the $L^2$ costs, with that weight in pair zero, are $O(B^2)$.
* From $T_{X,h}=(4-2h)A_XW_h+(4-h)B_XW_{h+1}+h C_XW_{h-1}$, the singular incoming coefficients $\Gamma_-$ occur in the first rows on $W_{h+2}$ and in the second rows on $W_{h+1}$. Pair zero uses its weight. In higher pairs use $1/6<1/4$ against high curvature, or $4/6<1$ with high coefficients and low curvature. Leaks from pair zero into higher pairs carry $u$. The exceptional $C_LW_0$ has $w^{3/4}$ to spend against $w^{-2/3}$. The other exception is exactly the identity for $NP$ above. Its remainder contains at least two small factors and at most two singular incoming coefficients. These products cost $O(B^2)$ by the same estimates.
* To check the differentiated exception, a boost or rotation or dilation $Z$ has $\partial_u Z^v=0$, $Z^u=O(u)$. Thus $ZNP=N(ZP-(\partial_u Z^u)P)-(\partial_u Z^\theta)\partial_\theta P+(\partial_u^2Z^u)P$. Move the zero-order diagonal lift under $N$ by product differentiation. Off-diagonal leakage from this row into higher pairs or the other row of pair one carries a factor $u$, and any return from pair zero does as well. Induction gives the stated diagonal correction and a remainder bounded by derivatives of $P$ through $k$, of $\partial_\theta P$ through $k-1$, and of $uNP$ through $k-1$. In pair zero one also has $NP$ through $k-1$ with the pair-zero weight, permitted by the original identity for $NP$. This remainder, and the new first-row term $m(P_I P)$, cost $O(B^2)$ by (A). No additional $\partial_v$ is used.
* The algebraic errors from corrected entries cost $O(B^3)$ in the integrated divergence. The worst multiplier derivative on the corrected second entry costs $w^{-1/2}$ against entries of index at least two and the correction, permitted by (A). A derivative of the angular partition costs the same integrated bound with no singular weight. The physical connection deviations in the divergences of $L,m$ are regular, those of $N$ of size $O(Bw^{-1/6})$, multiplying only the second entries with their pair weights. The pair-zero such term has $w^{4/3}$ and the higher pair terms are controlled by $w^{-1/2}$. The $a,c$ errors on a differentiated weight give an extra $O(Bw)$. For the first-order residual errors the pairwise Cauchy–Schwarz estimate costs $O(B^3)$ in total.

For the unmodified flat coefficient part, the current $-2Q(\cdot,T,T,K)$ is divergence free for $T=N+L$, $K=u^2N+v^2L$, by trace-freeness and the conformal Killing identity. This is an algebraic identity after substituting the first-order equations. Division by $v$ gives the full negative $v$ flux divided by $v^2$ before multiplication by the bounded positive scalar $H(s)=1-\lambda\operatorname{sgn}(s)|s|^{1/2}$. In flat space $\operatorname{div}J_0=6|Y_1^I|^2/r$ on the zeroth pair and, for $D_0=\mu v^2 w^{4/3}\chi(w)$, $LD_0=(2/3)D_0/v$ up to a cutoff derivative on $1/16\le w\le1/8$. The latter and $ND_0,6D_0/r$ cost $C\mu v$ and are absorbed by the unmodified part for sufficiently small fixed $\mu$. The $2/3$ term leaves strict damping on the modified pair. Finally $NH=-\lambda w^{-1/2}/(2v)$ on the second entries, $|LH|\le C\lambda/v$ on the first. Fix $\lambda$ positive sufficiently small. This yields the negative bulk $-c\mathfrak D_A$ and integrated errors $C B^3$ on any unit shell or subset of it. It applies down to $s=-c_o$, since the coefficient argument used $v$ throughout. The multiplier is continuous with locally integrable weak derivative. At fixed filling all solutions used here are smooth so splitting at zero gives cancelling internal traces in the full domain.

On the regular region $Q\le .74$ use instead the polynomial jets $\mathcal P_I W$ defined by the Cartesian expansion of the flat lifted fields with $\partial^jW$ replaced by ordered covariant derivatives expressed in the algebraic $Y$ tetrad. For clarity no symmetrisation of the highest derivative is required. The ordered expansion of the product of the vector-field principal parts picks out a definite order of slots. Since the boosts and scaling span in the closed regular ratio range, the pointwise squared form $\mathfrak D_C=\sum|\mathcal P_IW|^2$ is comparable to $\sum (Y^0)^{2j}|\nabla^jW|^2$. One proves this by choosing a bounded right inverse of the spanning vectors on the compact ratio set, subtracting lower jets and inducting in order. In a unit shell the divergence spinor errors are bounded by
\[
 C B\sum_{j\le |I|}|\nabla^j W|+
 C\sum_{p+q<|I|}|\nabla^pW|\,|\nabla^qW| .
\]
Indeed the identity for commuting derivatives is the lift of flat affine homotheties applied to the divergence. Derivatives of the coordinate labels in the tetrad differ by $O(B)$ from the flat matrix and first tetrad derivatives are $O(B)$. Reordering covariant slots incurs a curvature commutator with two fewer derivatives, giving precisely the displayed quadratic count. In vacuum the genuine contracted derivative vanishes. No high derivative of the $Y$ tetrad is taken in this calculation.

Use $T,K$ with their model components in that tetrad, and scalar $H/V$ with $s=(Y^0-|\mathbf Y|)/(Y^0+|\mathbf Y|)$. Continue $H$ to a constant for $s\ge1/4$ with derivative $O(\lambda)$ past $s=1/5$. The conformal Killing deformation now differs from a multiple of the metric by $O(B)$ in unit scale. The divergence errors cost $O(B^3)$ after pairing with the fields. On the spacelike part $-dV/V^2$ gives negative definite damping on all jets, while on the regular null-top band the same $NH$ and $-dv/v^2$ argument as before gives damping on all jets. Only the first derivatives of $V$ occur, and the two formulas coincide continuously at the switch. Interpolate the currents across $.17<s<.19$ where $Q<.74$, $Y=y_{\rm pol}$, $V=v$ and the $\mu$ correction vanishes. On this band expand the covariant jets in the polar physical frame. Their difference from the polar lifted expression transported by the flat algebraic frame map has $L^2$ size $O(B^2)$. In fact the coefficients involve through $k-1$ derivatives of the polar frame and connection and bounded undifferentiated final frame changes. Subtract the flat formula. Each residual term contains a deviation and a curvature factor, of combined derivative count at most $k$. Place the highest in $L^2$ and all others in supremum using the regular-band bootstrap. The pair-one correction costs $O(B^2)$ too. The partition derivative costs $O(B^3)$ in $L^1$. Conversely either bulk controls the other there, and on the rest of the common regular band, with $O(B^4)$ integrated squared error. In particular one obtains the full annular bulk through $s=1/5$ and the full core bulk on $Q\le .74$, without a flux assumption on a timelike interface.


### Summation and initial contribution

Let $\mathcal J$ denote the combined current, $\mathfrak F(R)$ its flux on the full $V=R$ top, and $\mathfrak D$ the positive bulk density, in physical units $R^{-4}$ times its scaled value on a shell of size $R$. Each flux is the contraction of $\mathcal J$ into the spacetime volume form, with the future sign. On a top the flux is nonnegative. On the spacelike part it controls all scaled curvature jets through $k$ by the timelike character of $dV$ and the nondegeneracy of the model multipliers. On the outer cut $s=-c_o$ the companion initial flux is bounded by $C(\epsilon_0^2+B^4)$ on the shell. Indeed $f,z$ have $H^{k+1}$ bounds, the unshifted curvature and its jets through $k$ are $O(\epsilon_0)$ in the fixed collar, and $D$ derivatives of the shifted and rotated components there involve at most $k$ derivatives of $f,z$. In the evaluation of $P_I P$ there is one additional derivative of the tilt in the rotated connection, permitted by the $H^{k+1}$ bootstrap. Both shear factors on that cut are small. The induced surface measure is uniformly comparable to the scaled model measure by the metric margins.

Multiply $\mathcal J$ by $V^\delta$ for a fixed sufficiently small $\delta>0$. In unit scale $\mathcal J(V)/V$ is bounded above by $C\mathfrak D$ up to the same integrated errors. In the annulus this follows directly from $Lv=1,Nv=mv=0$, and in the centre from the algebraic timelike frame comparison. The added divergence term $\delta V^{\delta-1}\mathcal J(V)$ is absorbed in the bulk, independently of the length of the scale range. For an arbitrary upper $R$ partition $[V_i,R]$ into intervals $[2^{-j-1}R,2^{-j}R]$ truncated at $V_i$. Divergence, summation of the true fluxes across the common tops, and division by $R^\delta$ give
\[
 \mathfrak F(R)+c\int_{V_i\le V\le R}(V/R)^\delta\mathfrak D\,
           d{\rm Vol}
 \le C_M\epsilon_0^2(V_i/R)^\delta
         +C\sum_{j\ge0}2^{-j\delta}(\epsilon_0^2+B^3).             \tag{B}
\]
Apply the annular calculation a second time restricted to $u\le0$. Its future boundary at zero has the nonnegative flux with $Y_4^I,Y_3^I$ and the corrected second entry of pair one. Dropping the other nonnegative terms gives the same right side for its weighted integral. This is a separate estimate. No part of a flux is used twice in deriving (B).

On the last doubled interval the weight on the left is at least $2^{-\delta}$. At $u=0$ the lifted derivatives are tangential and the lower terms in entries $4,3$ involve only the same or higher indices by the filtration. Rotations together with scaling span the cut variables $v,\omega$. Induction in the word length gives
\[
 \mathcal A+\sum_{j=0}^k\|\nabla^j W\|_{2,Q\le .74}
 +\|W_3|_0\|_{H^k}+\|W_4|_0\|_{H^k}
 +\mathfrak F(R)^{1/2}
 \le C_M\epsilon_0(V_i/R)^{\delta/2}
                    +C_\delta(\epsilon_0+B^{3/2}) .             \tag{C}
\]
The fixed early patch suffices for short intervals there. Choose $C_0$ sufficiently large compared with $C_M,C_\delta$, then $\epsilon_0$ small so $C_\delta B^{3/2}=C_\delta e_*^{9/8}$ is smaller than $e_*/4$. All terms in (C) are then $\le e_*$. The bound on the central cap on each individual top gives regular suprema throughout $Q\le2/3$ through $k-2$ derivatives. To see this apply scalar $W^{1,2}\to L^6$ followed by $W^{1,6}\to L^\infty$ on the rescaled cap balls to the positive frame lengths of the successive derivative tensors. Their first coordinate derivatives are bounded by $C(|\nabla^{j+1}W|+|\nabla^j W|)$ using the bounded first-order tetrad connection. Thus the constants require no high coordinate Sobolev bounds. The cap has fixed scaled size on all tops.

## Geometric recovery and remaining curvature suprema

Here are the details needed to establish that (C) suffices for all the remaining improvements. Set $d=1/6$. In addition to the product rules used for (A), a product of an extra angular derivative controlled only in $S_k$ with a lower coefficient of size $Bw^{-d}$ has $L^2_vL^1_uL^2_\omega$ size $O(B^2)$ by $2d<1$. This is the norm used before applying a radial primitive. The equations below are applied first to smooth fields. For conormal derivatives of primitives one can either commute $[N,u\partial_u]=N$ and induct, or differentiate a variable-endpoint integral after writing the endpoint as a scaled integration variable. The leftmost cut can be taken inside the fixed collar throughout.

**1. Incoming shape.** Retain the tilted flat comparison, writing $\mathcal R=v-u-f$, $\mathcal R_f=v-f$. Its values from (G8) are
\[
 n^0=-I/\mathcal R,\quad h_i^0=z_i/\mathcal R,\quad
 h_L^0=2|z|^2/\mathcal R,\quad
 E_i^0=\mathring e_i/\mathcal R,\quad c_i^0=z_i-\mathring e_i f/\mathcal R,
\]
\[
 b^0=2z_i\mathring e_i/\mathcal R,\qquad
 a^0=|z|^2-\partial_v f-2z_i\mathring e_i f/\mathcal R .
\]
These solve the flat $N$ equations with the same rotation and change of origin, without imposing the actual front conditions. For the screen rotation coefficients the corresponding expression involves no derivative of $z$, since this derivative multiplies $N$ paired with a screen vector. The same holds for all coefficients of $\nabla N$. On $s=-c_o$ their physical differences therefore have $H^k$ size $O(\epsilon_0)$ by the collar and tilt bootstrap. For an additional angular derivative on $n$ use that the matrix of $n$ is independent of the null rotation and the evaluation uses at most $k+1$ derivatives of $f$.

Let $\Delta$ mean subtraction of these values. The traced equation is
\[
 N\Delta\operatorname{tr}n=(2/\mathcal R)\Delta\operatorname{tr}n
                                       -|\Delta n|^2 .
\]
The mixed integral product rule, including the extra angular derivative, and Gronwall in the bounded radial interval give $M_k(\Delta\operatorname{tr}n,\partial_\omega\Delta\operatorname{tr}n)\le C(e_*+B^2)$. Derivatives of $2/\mathcal R$ involve only the controlled derivatives of $f$ and bounded background factors. Likewise $Nh_i$ has the curvature source $W_1$ and the term $-n_{ij}h_j$, and $Nc_i=-h_i-n_{ij}c_j$. The terms $\Delta n\,h,\Delta n\,c$ involve a second small factor, since the tilted $h^0,c^0$ themselves are $O(B)$ before division by $u$. Hence $M_k(\Delta h_i,\Delta c_i)\le C(e_*+B^2)$.

Contract the incoming Codazzi equation (G4), subtract the tilted flat equation and compare the principal angular operator to $(v-u)^{-1}\operatorname{div}_{\mathbb S^2}$ on $\widehat n$. The angular trace term is already bounded, with frame errors on the tilted trace containing $\partial_\omega f$. The derivative of the frame connection on an identity contributes zero. Angular operator errors on the shear have $S_k$ cost $O(B^2)$ by the extra derivative bootstrap. In the vertical derivative use $c_iN\widehat n=(c_i/u)uN\widehat n$ with $Nn=-n^2-R_{\cdot N\cdot N}$ and (C). At high derivative count on $c_i/u$ the mixed estimate for $W_0$ is already available at size $B$. The vertical trace term uses $N\operatorname{tr}n=-|n|^2$ and the improved $\Delta c_i$. The products $hn-h^0 n^0$ use the improved $\Delta h_i$. The curvature term is $W_1$. This proves
\[
 S_k(\operatorname{div}_{\mathbb S^2}\widehat n)\le C(e_*+B^2).
\]
The identity $2\|\operatorname{div}U\|_2^2=\|\nabla U\|_2^2+2\|U\|_2^2$ for trace-free symmetric tensors on the unit sphere follows by integration of the curvature commutator. Commutation by round rotations gives the higher estimates. We conclude $S_k(\Delta n,\partial_\omega\Delta n)\le C(e_*+B^2)$.

Finally $S_k(w^{2/3}N\Delta n)\le C(e_*+B^2)$ by the Riccati identity. On the positive side average a starting value on $1/8<s<1/6$, and on the negative side on a fixed regular negative interval. For each such starting point Cauchy–Schwarz gives a cost of $C w^{-1/6}\|w^{2/3}N\Delta n\|_{L^2_u L^2_\omega}$ to reach a cut on that same side. The starting value is controlled by the $S_k$ estimate. This proves $M_k(w^d\Delta n)\le C(e_*+B^2)$. Nothing here integrates $|W_0|$ across the front.

**2. Tilt, front and outgoing coefficients.** In (G2) for $E,b,P_{e_i jk},P_{Lij},h_L$ subtract the tilted flat equations. The curvature sources use $W_1,W_2$ only, or vanish. A bounded flat rotation coefficient times $\Delta n$ is allowed by Step 1. The remaining linear coefficients are bounded or integrable and all nonlinear deviation products have cost $O(B^2)$. Gronwall gives the $M_k$ differences $\le C(e_*+B^2)$. The same follows for $a$ from $Na=-h_L-n_{Li}c_i$ with $n_{Li}=-2h_i$. Since $a=c=0$ on the front and $h_L^0$ is quadratic,
\[
 \|\partial_v f\|_{H^k}+\|z_i-\mathring e_i f/\mathcal R_f\|_{H^k}
                 +M_k(\kappa)\le C(e_*+B^2),\qquad \kappa=-h_L .     \tag{D}
\]
The trace at zero is bounded simply by $M_k$ applied to tangential derivatives for smooth solutions. The increment of $f$ in angular $H^k$ on a shell of radius $R$ is at most $CR e_*$ in physical units, and these increments sum geometrically. Derivatives containing $\partial_v$ follow directly. Thus $f$ to order $k$ and $z$ to order $k-1$ have improved size $C e_*$.

Set $U=l-I/v$ on the front. From (G5)–(G6),
\[
 (\partial_v+b\partial_\omega)U+2U/v=F,\qquad
 (\partial_v+b\partial_\omega)H+3H/v=G .
\]
The sources in scaled $H^k$ are at most $C(e_*+B^2)$. The potentially missing derivative $d\kappa$ cancels between the differentiated trace equation and $\theta\mathcal D_L h$ in $H=d\theta+\theta h$, where $\theta=\operatorname{tr}l$. The remaining extra derivative in $d|\widehat l|^2$ uses the assumed $M_k$ angular derivative of $\widehat l$ with a second small factor. Curvature traces are exactly $W_3,W_4$ of (C). Screen rotations multiply deviations, since the identity is rotation invariant. To integrate, commute angular derivatives through $k$ and pair in spherical $L^2$. The leading drift uses integration by parts, costing the Lipschitz norm of $b$, and the commutator is bounded by $C\|b\|_{H^k_\omega}$ times the squared unknown norm by the sphere product rule. The physical integral of that coefficient over any doubled interval is $\le CB$. After multiplication by $v,v^2$ for $U,H$ respectively, each doubled step has coefficient $\tfrac12\exp(CB)<1$ and additive cost $Ce_*$ by Cauchy–Schwarz in the source. Iteration from the core, including truncated last intervals, gives the improved uniform angular norms. Mixed $v$ derivatives follow by solving for $\partial_v$ and inducting on their number. The drift costs one angular derivative of a lower-$v$ unknown at the same total count, and differentiated coefficients use the same product estimates.


Integrate $N l=R_{\cdot L N\cdot}-n l$ from $u=0$ with comparison $(\mathcal R_f/(v\mathcal R))I$. Its derivative is $1/\mathcal R$ times itself, and $W_2-\Delta n\,l$ schematically bounds the source for the difference. The improved $M_k$ bound on $l-I/(v-u)$ follows. The equation for $l_{Li}$ has $W_3$ and $2h_j l_{ji}$ as sources and zero initial value. The primitive obeys
\[
 \left|\int_0^u W_3\right|\le C |u|^{3/4}
                  \|w^{-1/4} W_3\|_{L^2_u}.
\]
Use $u\int_0^1 W_3(\tau u)d\tau$ for conormal derivatives. At this stage the weighted $M_k$ bound on $l_{Li}$ can still be of size $B$, due to the tilted $h_i^0$.

To remove the remaining derivatives of the tilt, extend the $l$ comparison to the original cut in the known collar. A useful way to take this trace is to integrate its linear $N$ equation from $s=-c_o$ to $u=-v-f$. When obtaining the initial value of this integration at fixed $s$, use $D$ derivatives since $s$ is a fixed nonzero ratio. The curvature and $n$ jets in this short interval cost only derivatives through $k$ of $f,z$ and regular collar quantities. The equation determines any normal derivative on the variable upper limit by already estimated lower derivatives of $l$ and those known jets. Differentiating this integral successively therefore gives $H^k$ control of the difference on the initial cut. In particular this trace has not required the $(k+1)$st derivative of $z$.

On that cut (G7) gives
\[
 l_{ij}=(2v)^{-1}\delta_{ij}
    +v^{-1}(\mathring e_i z_j+\mathring P_{ikj}z_k)
    +O_{H^k}(\epsilon_0+B^2).
\]
Here $\mathring P$ is the round screen connection. The derivative direction can be changed to $e_i^0$ by parallel propagation along $N$, and the derivative of $|z|^2 N$ pairs to zero with $e_j$. These facts give the displayed principal coefficient. Since the comparison $\mathcal R_f/(v\mathcal R)$ at that cut differs from $1/(2v)$ by the controlled $f$, this bounds all derivatives through order $k$ of $z$ containing an angular one by $Ce_*$. The pure $v$ derivative at $k$ follows from (D) because the derivative of $\mathring e_i f$ then contains $\partial_v$. Thus $z$ has improved $H^k$ bound and (D) improves $f$ through $k+1$. Applying the displayed formula again yields the derivatives of $z$ through $k+1$ containing an angular derivative. Now $M_k(h_i)\le Ce_*$ by the tilted comparison, so the $l_{Li}$ primitive improves with its $w^{-3/4}$ weight. Its initial-cut trace is obtained by the same integration as for $l$. Differentiate (G7) in the direction $L$ changed by a multiple of $N$ tangent to the initial slice. The term containing derivatives of $z_i$ is exactly $2(\partial_v+b\partial_\omega)z_i$ in initial coordinates. All other terms involve the known cut coefficients or $z$ without its derivative and vanish in the flat unrotated model. The preceding angular estimates thus give the missing pure $v$ derivative through $k+1$.

We may replace all tilted backgrounds by their untilted counterparts at cost $Ce_*$. For $c/u,a/u$ use the equations $Nc_i=-h_i-n_{ij}c_j$, $Na=-h_L-n_{Li}c_i$ with zero initial values. The singular term in $n c$ has a factor $u$ from the bootstrapped $c/u$. The regular linear $c$ term uses the improved unweighted $c$ from the tilt comparison. Thus their primitives divided by $u$ have the same improved $M_k$ bounds, by averaging the integrands on radial fractions of $u$. All of (9) is now improved.

**3. Extra derivatives.** At zero use $H$ to recover $d\theta$ and (G4) for $l$ to recover one angular derivative of $\widehat l$ in the trace $H^k$. The twist is zero at the front, the vertical term vanishes since $c=0$, and comparison of the angular operator with the round one costs $O(B^2)$. Away from zero apply one angular derivative to $N\widehat l=-\operatorname{symtf}(nl)$. Its linear terms at the extra derivative are $r^{-1}\partial_\omega\widehat l-r^{-1}\partial_\omega\widehat n$. The trace and twist derivatives have zero coefficient at linear order by symmetric trace-free projection. The remaining terms are products of deviations, controlled by the mixed $L^1_u$ estimate. Integration from zero gives $M_k(\partial_\omega\widehat l)\le Ce_*$. Contract (G4) for $l=\widehat l+\theta I/2+\vartheta J/2$, with $J$ the oriented skew matrix. It recovers a gradient of $\theta$ plus or minus a rotated gradient of $\vartheta$ from the divergence of the known shear, the $W_3$ curvature, and lower terms. The two gradient ranges are orthogonal by integration by parts on the round sphere and commute with round rotations. The $c_i Nl$ terms use $W_2$ and $nl$ and the small coefficient $c_i$. The remaining angular operator errors have size $O(B^2)$. This proves the entire additional $S_k$ derivative bound for $l$.

**4. Remaining suprema.** For $W_0$ take angular Sobolev in the $L^2_u$ estimate and the one-dimensional $v$ inequality at fixed $s$. To bound $w^{7/6}W_0$ pointwise apply a further one-dimensional Sobolev estimate on $w\simeq 2^{-j}$, after rescaling the interval and using $u\partial_u$. These operations apply through $\ell+1$ conormal derivatives with spare orders. For $W_1$ apply (G4) to $n$ directly. The worst vertical term $c_i W_0$ has pointwise cost $CB e_* w^{-1/6}$. Angular derivatives at this lower count are supplied by the improved weighted $M_k$ bounds. For $W_2-P$ integrate the second row of pair one after removing $NP$. Angular and $uN$ derivatives of $W_1$ have a uniform-in-$v$ $L^2_u L^\infty_\omega$ estimate at these orders by (C). Connection coefficients in products cost at worst $C(1+Bw^{-1/6})$, the remaining curvature factors have the same mixed $L^2$ bound, and the exceptional remainder in (A) is integrable. The initial collar values have the stated smallness. The primitive and all its conormal derivatives through $\ell$ are therefore bounded without a weight. The correction itself is $O(B^2 w^{-1/6})$ at these orders. For $W_3,W_4$ use the remaining second rows, whose curvature factors have index at least one. This gives the stronger unweighted bound there. These arguments use at most $\ell+1+2+1$ derivatives in the ordinary mixed estimates and one more for the pointwise $W_0$ argument. On regular bands the $D$ fields span ordinary derivatives with bounded coefficients. Together with the improved geometric norms this yields $O(e_*)$ suprema on curvature jets through $\ell$ all the way to $Q=.8$. On $Q\le2/3$ the cap estimate already supplied them.

## Chart improvement

The regular part now has $O(e_*)$ curvature jets through $\ell$ in scaled units. Through $q=2/3$ the polar Cartesian metric itself has the improved bounds in scaled $C^4$ by Step 4 and the frame estimates. For the short extension to $q=.57$, vary the affinely parametrized $N$ geodesics from the regular inner edge of the annulus. The angular Jacobi matrix is invertible in the model with a uniform lower bound there. A differentiated Jacobi equation at label order $j$ for a variation field has linear principal operator $\nabla_N^2+R(\cdot,N)N$. Commuting a label derivative costs a curvature commutator with the appropriate variation field and lower derivatives. Induction shows the inhomogeneous terms consist of curvature jets through order $j$, lower variation fields and their first affine derivatives, with bounded combinatorial coefficients. The initial jets are the controlled polar annular ones. In parallel frames the linear ODE and its differentiated equations give $O(e_*)$ errors from the corresponding flat variations for $j\le 4$. The comparison of parallel frames with the approximately Cartesian frames is bounded along this fixed-length scaled segment by the $C^1$ bootstrap. Thus inner products of variations give the improved polar metric, with angular determinant margin. At points at an unfinished top use only the actual geodesic up to the point. The derivative estimates are obtained in the open solution and pass to the boundary. Since the defining $N$ ray is future causal and $V$ is nondecreasing, all points used are on the known side.

For the central inverse labels $Z$, a segment defining an endpoint has, in the flat case, speeds $(7\tau/8,X-3\tau\mathbf e_1/32)$ and lies in $Q\le .75$ by convexity. The margin $.66+3/32<7/8$ is strict. The scaled $C^1$ bootstrap on the region $Q<.8$, $Y^0\ge.10\,Y^0_{\rm end}$ and the geodesic ODE on the fixed interval imply $C^1$ closeness of that segment to its straight model at size $CB$. Hence its timelike, ratio and time margins improve strictly for small $B$. Its entire image has scale comparable to the endpoint scale, using possibly a fixed number of earlier shells and the already controlled launch patch. In particular no estimate is added over all previous doublings. Since the initial point and velocity are prescribed in the improved polar chart near $Q=.75$, the same Jacobi argument gives improved metric bounds in $Z$ through $C^3$ with size $Ce_*$. This argument uses intrinsic products of variations, rather than assuming the coordinate difference itself was already improved.

In the overlap the Christoffel transformation law for $Z(y_{\rm pol})$ gives second derivatives $O(e_*)$ from the improved metrics and the bounded first derivative. Differentiation gives higher derivatives through four at the same size. To fix the linear and constant part, work near the positive first spatial axis at a fixed ratio, say $Q=.63$. Segments defining $Z$ stay in the improved polar chart since in the model all their ratios are at least $.63$ at the axis and the margins persist on a fixed small patch. The coordinate geodesic ODE then gives $O(e_*)$ difference in position and differential there. Integrate first the second derivative bound and then the first derivative bound over paths in the overlap, using the fixed-time angular and radial paths with $.58\le Q\le.655$ in the $Y$ chart. These have uniformly bounded scaled length and lie on the known side because $V=5Y^0/6$ there. The bootstrap gives bounded coordinate changes along them. This fixes the position and differential everywhere to $O(e_*)$. The interpolation formula now gives the improved $C^4$ transitions and improved $C^3$ metric in $Y$.

For the inverse construction, the initial time label is determined by the time component of the initial logarithm at $p_0$ equalling $7\tau/8$. Its derivative after subtracting that right side is $-1$ in the model. The endpoint variation matrix in the near-Cartesian coordinates is the identity up to $O(B)$ by the bootstrap ODE on a fixed interval, so the inverse function margins and the label cutoff $|X|\le.66\tau$ are strict at $Q\le.655$. A useful uniqueness check uses the two-point ODE. Two candidate segments to the same endpoint differ in second derivatives by at most $CB$ times the suprema of the position and velocity differences plus the difference of time labels. Their start positions depend linearly on those labels and the time component of initial velocity has coefficient $7/8$. Integrating the time difference to the common endpoint shows that the label difference itself is bounded by the same $CB$ error. The elementary two-endpoint integral estimate controls the full position and derivative differences by that error, proving uniqueness. The intermediate straight segments used to bound the coefficient differences can be taken in the known part, since in $Y$ the constraints are the convex cone $|\mathbf Y|\le.8Y^0$, a fixed lower time fraction, $Y^0\le6R/5$ and $Y^0+|\mathbf Y|\le2R$. In the region where $Y$ differs from the polar coordinates the last inequality follows from the ratio margin and the time inequality. The earlier launch patch removes any lower boundary issue. Thus no evaluation of a vacuum geodesic past the unknown top was required.

All these improvements use constants fixed before decreasing $\epsilon_0$ and independent of $a_{\rm fill}$. The front's angular generator in the shifted chart is $\partial_v+b\partial_\omega$ at $u=0$. Its flow differential and its inverse on a compact range $[V_i,R]$ are bounded by $\exp(C\int_{V_i}^R\|\partial_\omega b\|_\infty\,dv)$ with the appropriate round connection and an additional bounded transport coefficient. This is finite at each fixed filling and the cut metric is uniformly comparable to $v^2 q_{\mathbb S^2}$ by $E$. Uniform boundedness of the accumulated angular reparametrisation as $a_{\rm fill}\to0$ has not been used or obtained. The bootstrap is closed.

