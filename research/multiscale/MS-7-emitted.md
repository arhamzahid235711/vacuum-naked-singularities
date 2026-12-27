# MS-7. The expansion returned by the actual vertex rays

**Purpose.** This is the missing high-order estimate for the fixed seed in GC-027. The expansion being returned is that of the actual cone from the regular centre, at its intersection with the rough front. The fixed-point test is \(C'=C\) in the original angular coordinates. At this stage the emitting cone need not be a coordinate sheet of the auxiliary problem. The argument is upstream of the final instability sequence.

## MS-7a. Hypotheses and orders

Use the reversed notation of MS-6, \(s=u/v>0,\ t=\log v\), the homogeneous parallel screen of UE-014, and the stationary angular estimate of UE-016. Let \(k\) here be its large finite **angular** order, above the complete data budget of GC-018 for the low-order construction. It is distinct from 300 in MS-II. On \(I=(0,s_0]\), \(s_0=.14\), put
\[
 {\sf E}_i=vE_i,\quad b_*=vb,\quad
 \mathcal X_0=vN=\partial_s,\quad
 \mathcal X_i=ve_i={\sf E}_i+c_i\partial_s,\quad
 \mathcal X_L=vL=\partial_t+b_*+(a-s)\partial_s .
\]
Angular vectors in such formulas act by differentiation. All dimensionless coefficients are independent of \(t\). Use \(v\Gamma\) for the collection of **frame** connection coefficients (G1) and \(\mathcal W_j=v^2W_j\). In products of normalized coefficients below a missing power of \(v\) is avoided by evaluating at \(v=1\). Write \(H^j\) for angular norms on the unit sphere, with finite nested charts for local frame entries. Use \(M_j=L^\infty_sH^j\), \(S_j=L^2_sH^j\). Norms asserting smallness of a geometric field with nonzero flat value apply to its deviation from that value.

Take the GC-027 input ball with \(\|C-2\|_{H^{k+1}}\le d\), the axial twist in its specified \(r\epsilon\) neighborhood at order \(k+3\), and small fixed \(d,r\). Here \(d\) is the **radius of this ball**, distinct from the exponent in (MS.4). The following are the inputs to the deduction.

* The actual homogeneous cap and its low-order vertex construction obey UE-014, with its symmetry-fixed timelike centre parametrized by proper time \(-2\rho\) in physical time. The homogeneous wave chart on the regular core has arbitrarily high interior estimates, by the elliptic argument there. Through at least ten angular derivatives in fixed \(s\) coordinates the ray positions, directions in the parallel frame and affine speeds differ little from their flat values uniformly in \(I\). The regular initial part comes from the actual timelike chart. These low estimates use the integrable powers of GC-013a, so do not depend on a uniform-in-seed bound for the transverse shear. For the individual cap the trace is continuous by MS-6.
* Use the \(M_k\) bounds of UE-016 for \({\sf E},b_*,c/s,a/s,v\Gamma\), with \(s^{1/6}\) on \(v\widehat n\). Use \(S_{k+1}\) for \(vn,vl\), and \(S_k\) for \(s^{2/3}\mathcal W_0,\mathcal W_1,\ldots,\mathcal W_4\). Use the trace bounds \(v h_i(0)\) in \(H^{k+1}\) and \(v^2(W_2-\mathcal P)(0)\) in \(H^k\). These orders come from the torsion and intrinsic Gauss and curl formulas on the edge in GC-027. The first-order traces here refer only to regular entries of (U1).
* All these deviations are bounded by a quantity \(\eta(d)\to0\) as \(d\downarrow0\), for \(\epsilon>0\) sufficiently small depending on \(d,r\). In particular no estimate involving \(\epsilon^{-1}\) can be used for this input. The higher regular core norms are in smooth intrinsic charts on a strictly smaller cone, which contains the cut \(s=s_0\) with room. Indeed its model Cartesian ratio is \((1-.14)/(1+.14)<.755\), strictly inside \(.76\), covered by the strict degree margin \(.87/1.13>.76\) in the regular vertex argument of UE-014. In what follows \(\eta(d)\) may be increased by a fixed multiple or a quantity tending to zero. Constants depend on the fixed orders and margins.

We prove that the returned expansion at the unit emitted cone, as a function of the **original** angle on the front, satisfies
\[
 \limsup_{\epsilon\downarrow0}\ \sup_{\rm ball}
                 \|C'-2\|_{H^{k+1}}\le C_k d\,\eta(d),\qquad
 \lim_{\epsilon\downarrow0}\ \sup_{\rm ball}
                 \|\Theta-\mathrm{Id}\|_{H^k}=0 .                 \tag{AR1}
\]
Here \(\Theta\) takes vertex directions into edge labels with the tetrad convention below. The use of \(\epsilon\downarrow0\) in (AR1) is only to find a fixed point for each sufficiently small nonzero amplitude. In MS-6 the estimate across the cone is always taken at a fixed nonzero amplitude.

## MS-7b. One angular derivative for the frame variables

First we claim
\[
 \|v h_i\|_{S_{k+1}}+
 \|({\sf E}-{\sf E}^{\rm flat},b_*,c)\|_{M_{k+1}}
       +\|a\|_{S_{k+1}}\le C_k\eta(d).                           \tag{AR2}
\]
There is no corresponding requirement on \(a/s,c/s\) at order \(k+1\).

Here is the torsion calculation. At \(v=1\) write \(H=h_1+i h_2\) and \(D_2=W_2-\mathcal P\). From (G2), \(R_{LNNm}=-2W_1\) and (1)–(3) of MS-2a we have
\[
 NH=W_1-n_{mi}h_i,\qquad ND_2=\bar m W_1+R_2 ,
 \qquad
 R_2=-2A_{\bar m}W_1-3B_{\bar m}W_2
                   -(NC_{\bar m})B_m+(\operatorname{tr}n)\mathcal P .
\]
In this subsection \(N=\partial_s\) on \(v=1\). In every smooth local trivialization,
\[
 N(\bar m H-D_2)=-\bar m(n_{mi}h_i)+[N,\bar m]H-R_2,\qquad
 [N,\bar m]=-h_{\bar m}N-n_{\bar m i} e_i .                       \tag{AR3}
\]
Spin frame coefficients are ordinary components in this identity. A derivative of a fixed transition costs a smooth multiple of a lower term. In particular (AR3) uses neither a differentiated \(W_1\) estimate nor an absolute primitive of \(W_0\).

For clarity, \(R_2\) is small in \(L^1_sH^k\) since \(B_{\bar m}\) is regular, \(NC_{\bar m}\) is a sum of products \(nl\), and \(S_k S_k\subset L^1_sH^k\). In \(\bar m n\) use one extra angular order on \(n\) and \(c Nn=(c/s)s(-n^2-R_{\cdot N\cdot N})\). This is in \(S_k\) since \(s\mathcal W_0\) is, and \(s n^2\) is bounded there. The constant isotropic model makes no nonzero error without a small multiplier. Also \(NH\in S_k\). All terms on the right of (AR3) are therefore small in \(L^1_sH^k\) except the terms linear in the unknown angular gradient of \(H\), whose multiplier has bounded \(L^2_sH^k\) norm.

The map \(h\mapsto\bar{\sf E}^A\partial_A H\) is elliptic as a real system of two equations. At the round frame it is the divergence and curl pair up to fixed connection terms, times \(1/(1-s)\). For a conditional estimate one can absorb the small coefficient error in the \(H^{k+1}\) estimate. To justify this without assuming a top derivative, denote by \(Y\) the local expressions \(\bar m H-D_2\), using smooth subordinate cutoffs. Solve for \(\nabla_q h\) from
\[
           \bar{\sf E}^A\partial_A H=Y+D_2-\bar c NH .
\]
Use the fixed bounded left inverse for round divergence and curl, given by solving the two scalar mean-zero Laplacians and taking the exact and coexact parts. The kernel is zero by the sphere Bochner identity. Insert a partition before forming the global right side, putting the smooth zeroth-order frame terms on the known side. Terms from \({\sf E}-{\sf E}^{\rm flat}\) multiply \(\nabla_q h\) with operator norm \(C_k\eta(d)<1/2\) on \(H^k\) and \(H^{k-1}\). Thus the gradient is a bounded linear operator on \(Y\) plus a known small \(S_k\) term. This identity holds first at order \(k-1\). After substitution (AR3) is a linear integral equation for \(Y\) with integrable operator norm at either order and small \(L^1_sH^k\) forcing. The initial value uses \(c=0\), \(h(0)\) through \(k+1\) and \(D_2(0)\) through \(k\). The trace as distributions follows from the established low-order traces and \(c NH\to0\) at low order. Iterating the integral operator gives the exponential series in its integrated norm. Uniqueness at the lower order identifies the solution with the \(H^k\) solution. This proves \(h\in S_{k+1}\) with the asserted size.

Now \(\partial_s{\sf E}_i=-n_{ij}{\sf E}_j\), \(\partial_s c_i=-h_i-n_{ij}c_j\) and \(\partial_s b_*=2h_i{\sf E}_i\) at \(v=1\). Integrate using \(S_{k+1}\subset L^1_sH^{k+1}\), the regular initial frame and \(c(0)=0\). Finally
\[
 {\sf E}_i a=[e_i,L]u+(a-s)\partial_s c_i+b_*c_i-c_i\partial_s a
                                                       \quad(v=1)
\]
where \(b_*c_i\) denotes angular differentiation. The bracket uses only the frame and connections, and \(\partial_s a=-h_L+2h_i c_i\). Hence the angular gradient of \(a\) is in \(S_k\). These steps give (AR2).

## MS-7c. The actual null congruence and its angular orders

Denote the dilation field by \(F=\partial_t\). On the true cone emitted at \(\rho=1\) let \(K\) be its physical future affine tangent of unit marked speed. In the reversed frame write
\[
 X=N+z^i e_i+\tfrac14 |z|^2 L,\qquad K=-\nu X,\qquad
 e'_i=e_i+z_i L/2 .
\]
The variable \(z\) here is the **direction of the ray**, unrelated to the original spatial frame tilt (G7). On the centre \(F=-2T\) with \(T\) the physical future unit velocity. Since \(\mathcal L_F g=2g\), \(g(F,K)=2\) all along each ray. Put \(v=e^{T_1(s,\omega)}\) for the graph of this emitted cone, and \(b_*=\mathfrak b^i{\sf E}_i\). Directly,
\[
\begin{split}
 F&=v\big[L-\mathfrak b^i e_i+(s-a+\mathfrak b^i c_i)N\big],\\
 \nu^{-1}&=v\left[1+\mathfrak b\cdot z/2+
                     (s-a+\mathfrak b\cdot c)|z|^2/4\right],\\
 d_*&=1+c\cdot z+(a-s)|z|^2/4,\qquad
 \ell=\big(z^i{\sf E}_i+|z|^2 b_*/4\big)/d_*,\\
 \mathfrak D&=\partial_s+\ell,\qquad
 K=-V^{-1}\mathfrak D\ \text{on the graph},\qquad
 V=v/(\nu d_*) .
\end{split}                                                       \tag{AR4}
\]
In particular \(\mathfrak D\lambda=-V\). The denominator \(d_*\) stays above \(1/2\). Define
\[
 \pi_i=(c_i+z_i(a-s)/2)/d_*,\quad f_i=e'_i-\pi_i X,\quad
 J_i={\sf E}_i+z_i b_*/2-\pi_i d_*\ell .
\]
Then \(f_i\) is orthonormal and tangent to a cut of constant \(s\) on the actual cone. On its angular functions \(vf_i=J_i\), and
\[
              J_i T_1=z_i/2-\pi_i |z|^2/4 .                    \tag{AR5}
\]
These follow by applying \(vf_i\) to \(s,t,\omega\), with no differentiation of the edge graph. In particular \(J_i\) is uniformly invertible. Let \(Q_{ij}=g(\nabla_{f_i}(-K),f_j)\), \(\tau=\operatorname{tr}Q\), \(U=Q-\tau I/2\). In flat untilted coordinates \(v=1,z=0,\nu=d_*=V=1,\tau_*=-2/(1-s), U=0\). We prove
\[
 \begin{split}
 &\|z\|_{M_k}+\|T_1\|_{M_{k+1}}+\|\tau-\tau_*\|_{M_{k+1}}
    +\|U\|_{S_{k+1}}\\
 &\hspace{12mm}+\|(z,\ell,V-1)\|_{S_{k+1}}\le C_k\eta(d).       \tag{AR6}
 \end{split}
\]

**Starting cut.** On the overlap with the smooth timelike chart take the map \(P(\omega)\) of the cut \(v=1,s=s_0\) in that chart and the matrix \(A\) of the parallel tetrad there. The angular derivatives of \(P\) are \({\sf E}^{-1}(e-cN)\). The angular derivatives of \(A\) are obtained by applying the frame connection (G1) in these directions and subtracting the ambient Christoffels applied to \(dP,A\). The right sides at each order use one fewer derivative of \(P,A\) upon substituting the first equation into the second. The \(M_k\) bounds recover \(P,A\) through \(H^{k+1}\), and (AR2) gives \(P\) through \(H^{k+2}\). The bounds at the fixed regular cut follow also by weak limits of nearby cuts with the uniform bounds. All these estimates are for deviations of size \(O_k(\eta(d))\), by subtraction of the model and induction using the regular intrinsic estimates. In the smooth chart the emitted optical label, tangent and expansion on a neighborhood of this cut are smooth with the same smallness through \(k+3\) by the geodesic ODE, its differentiated integral and the strict inverse margin of UE-014. To intersect the emitted cone use homogeneity, dividing the map \(P\) by its positive emitted label. This gives \(T_1,\tau\) on the starting cut by composition with \(P\) alone, and \(z\) using also \(A\). In particular \(\tau(s_0)\) is precompact in \(H^{k+1}\). This last assertion concerns a scalar, so no highest derivative of the parallel tetrad enters.

**First transport.** Define \(G_Y(X)\) as the vector obtained by applying the frame connection in direction \(Y\) to \(X\) with its displayed coefficients held fixed. The pregeodesic equation for \(X\) and differentiation on the cuts give
\[
 \mathfrak D z_i=-\frac v{d_*}g(G_X(X),e'_i),\qquad
 J_i z_j=\frac v\nu Q_{ij}-v g(G_{f_i}(X),e'_j).                 \tag{AR7}
\]
Indeed varying \(z_j\) in \(X\) gives \(e'_j\), and \(X\) has zero product with every \(e'_j\). By homogeneity the first right side uses just \(v\Gamma,z\) and \(d_*\). It vanishes at \(z=0\) by parallel transport along \(N\). Differentiating the first equation through \(k\) gives the \(M_k\) bound on \(z\) by an integrable linear inequality. Precisely the transport commutator in degree \(j\) costs
\[
 C_j\big(\|\ell\|_{C^1}\|z\|_{H^j}
                   +\|\ell\|_{H^j}\|z\|_{C^1}\big).
\]
The coefficients in (AR4) through \(k\) give \(\|\ell\|_{H^j}\le C_k(\|z\|_{H^j}+\eta(d))\). The right side of (AR7) costs \(C_k(1+\|v\Gamma\|_{H^k})(\|z\|_{H^j}+\eta(d))\), which is integrable in \(s\) by the assumed weights. Equation (AR5) then gives \(T_1\) through \(M_{k+1}\), its undifferentiated norm being controlled by the low construction. It follows that \(s^{-1}\pi\) is bounded in \(M_k\) with small norm.

**Shape on constant-\(s\) cuts.** The exact trace equation is
\[
                \mathfrak D\tau=-V(\tau^2/2+|U|^2).              \tag{AR8}
\]
The signs follow from \(-K=V^{-1}\mathfrak D\) and the affine Raychaudhuri equation. Use also Codazzi for the symmetric form \(Q\) on each cut,
\[
 D_i Q_{jl}-D_j Q_{il}
     +\zeta_j Q_{il}-\zeta_i Q_{jl}=R_{l,(-K),i,j}.               \tag{AR9}
\]
Here \(D\) is its orthonormal connection, the slots \(i,j,l\) mean \(f_i,f_j,f_l\), and \(\zeta_i=-g(\nabla_{f_i}(-K),L')/2\), with \(L'=\nu^{-1}(L-2\pi_i e'_i+|\pi|^2 X)\). The identity follows from the commutator on \(-K\) as in (G4), now in an integrable screen. We list precisely which derivatives it uses.

1. In the curvature term the index-zero component can occur only with at least one \(\pi\), since the last two slots are \(f_i,f_j\), and \(e'_i\) has no \(N\) coefficient. Consequently the \(H^k\) norm of this curvature is bounded by \(C_k\) times \(\|s\mathcal W_0\|_{H^k}+\sum_{j=1}^4\|\mathcal W_j\|_{H^k}\) at each \(s\). This bound is small in \(L^2_s\).
2. The cut connection \(g(\nabla_{f_i}f_j,f_l)\) uses \(v\Gamma\), \(v,\nu,z,\pi\), and \(J_i z\). A derivative of \(\pi_j\) multiplies \(X\) orthogonal to the screen and drops out. Use (AR7) for \(J_i z\). In \(\zeta_i\) the extra differentiated quantity is \(J_i\log\nu\), up to a factor \(v^{-1}\), using (AR4). This derivative costs at most one angular derivative of \({\sf E},b_*,c,a,T_1\), and \(J_i z\) is again given by (AR7). Thus at order \(j-1\le k\) these connection expressions do not need \(Q\) above \(j-1\).
3. The principal angular matrix of (AR9) is \(v^{-1}J_i\), near \((1-s)^{-1}\mathring e_i\) in \(M_k\), where \(\mathring e_i\) is the unit round frame. In the contracted equation the angular derivative of the isotropic part is just half the trace derivative, since \(D I=0\). Apply the round divergence estimate of (G10) to \(U\) in the abstract round frames.

For explicit bounds let \(B(s)\) include the \(H^k\) size of the curvature in item 1, the deviations of \(v\Gamma\) through \(k\), those of \({\sf E},b_*,c,a\) through \(k+1\), and \(\eta(d)\). Thus \(\|B\|_{L^2_s}\le C_k\eta(d)\). Initially the low variations in (M2) and the second formula of (AR7) give
\[
  \|Q-\tau_*I/2\|_{C^4}\le C\eta(d)(1+s^{-1/6}),\qquad
  \|\tau-\tau_*\|_{C^3}\le C\eta(d).
\]
For the latter integrate (AR8) with the first bound from the regular cut. The undifferentiated \(H^k\) deviations of \(\Gamma\) in \(B(s)\) have the same pointwise power as the first bound, and the \(C^4\) deviations of \({\sf E},b_*,c,a\) are uniformly small. The right sides in item 2 therefore have \(H^{j-1}\) deviations bounded by \(C_k(B(s)+\|Q-\tau_*I/2\|_{H^{j-1}})\). In products with \(Q\), placing an undifferentiated deviation in \(C^2\) costs at worst \(C\eta(d)(1+s^{-1/6})\). At \(j\le k\) the portion of \(B(s)\) from the frame need use only \(j\) orders and is bounded pointwise. At \(j=k+1\) the terms with one extra derivative of \({\sf E},b_*,c,a\) occur only in the torsion. The \(a\) derivative there is also pointwise of size \(C_k\eta(d)(1+s^{-1/6})\) by the last bracket identity of MS-7b. Consequently the terms with two deviating factors at this stage can use \(C_k\eta(d)(1+s^{-1/3})\) whenever both factors have the pointwise \(s^{-1/6}\) bound.

Here is a way to close the count without repeated losses of a singular power. First the second equation of (AR7) and \(z\in M_k\) give
\(\|Q-\tau_*I/2\|_{H^{k-1}}\le C_k\eta(d)(1+s^{-1/6})\).
For order \(k\) a sharper bound on the torsion is useful. Its pairing with \(L\) differentiates only \(X\)'s coefficients along \(N\), which are constant, and gives
\[
 \zeta_i=f_i\log\nu-\tfrac12g(G_{f_i}(X),L)
                            +\nu^{-1}\pi_j Q_{ij}.
\]
In \(G_{f_i}(X)\) the background direction \(N\) differentiates a parallel frame. The only singular term \(n\) in the derivative of \(N\) pairs to zero with \(L\); in differentiating screen vectors their \(n\) component is along \(L\) itself. Thus this pairing uses only regular coefficients. At order \(k-1\), \(J_i\log\nu\) uses \(z\) through \(k\), already uniformly controlled. The torsion is consequently uniformly small in \(H^{k-1}\).

The screen connection times \(U\) has a possible factor \(s^{-1/6}\) in the connection. In fact the connection is uniformly controlled through \(k-1\). In \(g(\nabla_{f_i}e'_j,e'_l)\) a differentiated \(z_j\) is paired to zero, and the possibly singular \(n\) is again in the \(L\) component of \(\nabla e_j\), orthogonal to \(e'_l\). Replacing \(e'\) by \(f\) in the differentiated and paired entries costs only \(\pi\) times \(Q/\nu\). These observations follow directly from (G1). Contracting (AR9), commuting round rotations through \(k-1\) and subtracting the model now gives
\[
 \|U\|_{H^k}
 \le C_k\big(\|\tau-\tau_*\|_{H^k}
                  +B(s)+\eta(d)(1+s^{-1/6})\big).               \tag{AR10}
\]
The principal angular error \(C_k\eta(d)\|U\|_{H^k}\) has been absorbed. The \(H^k\) estimate of (AR8) in turn has an integrable coefficient on \(\|\tau-\tau_*\|_{H^k}\), and a source bounded by
\(C_k(1+s^{-1/6})(B(s)+\eta(d)(1+s^{-1/6}))\). Here use (AR10) and the low bound for \(U\). The transport commutator has the same count as for \(z\). Integrating backwards from \(s_0\) proves
\[
       \|\tau-\tau_*\|_{M_k}+\|U\|_{S_k}\le C_k\eta(d).
\]
Then (AR7) gives \(z\in S_{k+1}\) with the small bound, and (AR4) gives the same for \(\ell,V-1\).

For the last step the screen connection deviation through \(k\) is bounded by \(C_k(\eta(d)+s\|Q-\tau_*I/2\|_{H^k})\), using the same cancellation and bounded regular frame connections. The torsion at order \(k\) costs additionally \(C_k(B(s)+\|z\|_{H^{k+1}})\). In the estimate of products at top order, the first bound may be multiplied by \(1+s^{-1/6}\). For the torsion product there is one additional detail. In \(J_i\log\nu\) use (AR7) for the top \(J_i z\). This derivative has a \(Q\) term, which cannot be assigned an \(L^\infty_s\) norm using (AR10) alone. Use here the annular equations to sharpen (AR10) instead. Specifically, (AR10) is pointwise bounded by \(C_k\eta(d)(1+s^{-1/6})\) if the normalized mixed curvature \(\mathcal W_1\) through order \(k-1\) has that bound and \(s\mathcal W_0\) through that order does also. A proof of these two lower bounds is given next.

At fixed \(s>0\) the first Bianchi row \(h=0\) and the second row \(h=0\), in stationary variables, are a linear system for \(s\partial_s\mathcal W_0,\partial_s\mathcal W_1\). The first diagonal coefficient is \(a/s-1\), the second is 1, the off-diagonal coefficients are \(-c,-\bar c/s\) up to a common sign. The determinant is separated from zero. The right sides use one angular derivative of \(\mathcal W_0,\mathcal W_1\), products of regular coefficients with these fields and \(B_m\mathcal W_2\), with the dimensional powers as in (SD4) of MS-6b. Consequently \(s^{2/3}(s\partial_s\mathcal W_0,\partial_s\mathcal W_1)\) is small in \(S_{k-1}\). On a doubled \(s\) interval, the one-dimensional Sobolev inequality applied to \(s^{2/3}\mathcal W_0\) then gives \(\|s\mathcal W_0\|_{H^{k-1}}\le C_k\eta(d)s^{-1/6}\), and the half-interval primitive estimate gives the same power on \(\mathcal W_1\). For the higher indices the second rows give the corresponding bound: first for \(\mathcal W_2\) using the angular derivative of \(\mathcal W_1\), \(c\partial_s\mathcal W_1\), and \(C_{\bar m}\mathcal W_0\), then for \(\mathcal W_3,\mathcal W_4\) using the preceding angular and \(c\partial_s\) bounds. In each case \(s^{2/3}\partial_s\mathcal W_j\) is small in \(S_{k-1}\), since \(s^{2/3} n\) is bounded there in \(M_{k-1}\). This proves the asserted refinement of (AR10), with \(B(s)\) in that inequality replaced by the terms actually used, at most \(k-1\) curvature and \(k\) frame derivatives. Thus by (AR7) also \(z\) through \(k+1\) costs at most \(C_k\eta(d)(1+s^{-1/6})\) pointwise. All the undifferentiated top coefficients in item 2 have the required powers.

Applying (AR9) through \(k\) and the round elliptic estimate now gives
\[
  \|U\|_{H^{k+1}}\le C_k\big(\|\tau-\tau_*\|_{H^{k+1}}
                            +B(s)+\eta(d)(1+s^{-1/3})\big).
\]
In particular the highest curvature terms need only their \(S_k\) bounds and are not multiplied by another singular factor in this inequality. Apply (AR8) through \(k+1\). The transport commutator costs the usual low Lipschitz bound times the transported norm plus \(\|\ell\|_{H^{k+1}}\|\tau-\tau_*\|_{C^1}\). The remaining products are estimated as at the preceding order, with \(\|V-1\|_{H^{k+1}}\) multiplied at most by \(C(1+s^{-1/3})\). All these sources are integrable by Cauchy–Schwarz. This proves (AR6).

**Justification at top order.** The displayed estimates can first be performed on \(\delta_1\le s\le s_0\), \(\delta_1>0\), with angular regularization. At one step from \(j-1\) to \(j\), apply \(J_h=(1-h^2\sum_i\mathcal L_i^2)^{-1}\) to a word of \(j\) rotation derivatives of a transported variable or \(j-1\) of a Codazzi equation. Here \(\mathcal L_i\) are the three lifted round rotations. Use the bundle of round tensors and the round identification of screen indices. The operator commutes with round gradient, contraction and divergence between these bundles. It converges strongly to the identity on \(L^2\). For multiplication by a tensor \(A\),
\[
 \|J_h(A Y)\|_2\le C\|A\|_{C^2}\|J_h Y\|_2,\qquad
 \|[J_h,A]\nabla Y\|_2\le C\|A\|_{C^3}\|J_h Y\|_2 .
\]
Indeed use the resolvent identity, writing the second expression as \(J_h h^2[\sum\mathcal L_i^2,A]\nabla J_hY\). Its commutator is first order before the gradient, with coefficients involving at most two derivatives of \(A\). Integrating by parts against \(J_h\) applied to an \(L^2\) test field uses at most two derivatives of that test field, with bounds \(C h^{-j'}\) at order \(j'\le2\) by the round spectral decomposition or ellipticity. The first inequality follows by the same identity without the gradient. Thus principal angular errors in the regularized elliptic estimate have the same small factors. In a differentiated product with one new highest derivative, put that factor inside this multiplication estimate. All other products use only already available derivatives and the angular Sobolev product inequality. In particular the two successive coupled steps for \(\tau,U\) use exactly the new derivatives in (AR10) and its successor. The bracket for \(z\) is used to upgrade \(z\) only after the \(Q\) estimate at the preceding order. The scalar transport commutator in \(\ell\) uses \(C^3\) of the velocity and the already indicated high norm of \(\ell\). The \(z\) transport starts with the low variations and is iterated one order at a time, treating the \(j\)-th derivative of \(\ell\) involving \(z\) by the first multiplication estimate. The estimates are uniform as \(h\downarrow0\), giving the inequalities at each step by weak compactness, and uniform as \(\delta_1\downarrow0\). This procedure uses distributional differentiation of the classical lower-order equations on the open band, and no high-order regularity assumption on a singular central face. The low trace of \(\tau\) at zero and the \(M_{k+1}\) bound imply an \(H^{k+1}\) trace there by weak compactness.

## MS-7d. Compactness with the full top-order estimate

Take any sequence of the allowed inputs with \(\epsilon\downarrow0\) at fixed small \(d,r\). Pass to a subsequence on which \(C\) converges strongly in \(H^k\), weakly in \(H^{k+1}\), and the other boundary fields converge one order below their respective bounds. In the notation of GC-027 the limiting data have
\[
 g_\flat=e^{2\varphi_\flat}q,\quad B=0,\quad\kappa=0,\quad
 \eta=0,\quad C_\flat=2K_{g_\flat}.
\]
In particular \(\|\varphi_\flat\|_{H^{k+3}}\le C_k d\) by \(1-\Delta_q\varphi_\flat=e^{2\varphi_\flat}C_\flat/2\) and the low bound on its mean. The extra order in the **limiting** metric will be used below.

By low compactness on the positive side, its limits have the common homogeneous data (U1) of this flat tuple. This follows by passing the traces in GC-013a. It does not pass through the stationary incoming shear using any constant singular as \(\epsilon\to0\). For clarity the comparison metric is the following tilted chart in flat spacetime with time reversed. Put \(\ell_0=(1,\omega),n_0=(1,-\omega)\), view round gradients as spatial vectors, and set
\[
 P(v,s,\omega)=v\left[e^{\varphi_\flat}\ell_0
       +s e^{-\varphi_\flat}\big(n_0+2\nabla_q\varphi_\flat+
                                  |\nabla_q\varphi_\flat|^2\ell_0\big)\right].
                                                                    \tag{AR11}
\]
On \(s=0\) the metric is \(v^2g_\flat\); \(N=P_u\) is null with \(g(N,P_v|_u)=-2\), normal to the cuts by the explicit inner products. These properties persist along the straight generators by differentiation. The front \(L=e^{\varphi_\flat}\ell_0\) has \(\nabla_{e_i}L=e_i/v\), \(\nabla_LL=0\). Thus \(h=0\), and Gauss gives \(v\operatorname{tr}n=-2K_{g_\flat}\). The front connection follows from its canonical screen and the brackets. The three regular curvature traces vanish, including the correction since \(\widehat l=0\). The map is close to the model through the comparison annulus, and the interior has the ordinary flat timelike chart. GC-014b–c now identifies every positive limit, in the specified markings, with (AR11) and the flat core. The symmetry-fixed centre is the ordinary time axis. Angular labels of the emerging rays at the front are exactly \(\omega\). For the tetrad choose the positive axial direction by continuity from the model and align the marked equatorial ray at azimuth zero with the intersection at old azimuth zero. Equivariance under rotations and the additional proper half-turn make this possible and preserve the symmetry of the direction labels. Any residual constant rotation about the axis would have no effect on the two seed equations. Low-order convergence of the actual vertex rays follows from the fixed-\(u\) equations (M2), the regular overlap and the weak power majorants.

For the flat comparison the vertex is \((2,0)\). Write \(v_\flat\) for its actual arriving graph at fixed \(s,\omega\). With \(B_\flat=e^{\varphi_\flat}+s e^{-\varphi_\flat}(1+|\nabla_q\varphi_\flat|^2)\) the null equation gives
\[
 v_\flat=\frac{2}{B_\flat+\sqrt{B_\flat^2-4s}},\qquad
 \lambda_\flat=1-sv_\flat^2,\quad
 \tau_\flat=-2/\lambda_\flat,\quad U_\flat=0 .                    \tag{AR12}
\]
Indeed \(g(P,P)=-4s v^2\) and \(P^0=v B_\flat\), so \(v B_\flat=1+sv^2\) on that cone. The indicated branch is the regular one at \(s=0\). Thus \(v_\flat-1,\tau_\flat-\tau_*\) are \(O_k(d)\) in \(M_{k+2}\), and \(\tau_\flat(0)=-2\). The direction \(z_\flat\) is \(O_k(d)\) through the low orders by (AR11)–(AR12). The coefficients \(c_\flat,\mathfrak b_\flat,a_\flat\) have the same low smallness.

The following convergence details prevent a compactness inference at an uncontrolled endpoint. The coefficients \({\sf E},c,b_*,a\), \(z\) converge to their tilted counterparts strongly in \(S_k\). For each this follows from low convergence and the bounded \(S_{k+1}\) norm by interpolation. They also converge uniformly at low orders, by the uniform estimates on the regular entries in GC-013a and the low bounds on the velocities and their integrals. For \(z\) use (AR7) with integrable \(1+s^{-1/6}\) at those orders. The same uniform low convergence holds for \(T_1,\tau\), using (AR5), (AR8) and the bound \(1+s^{-1/3}\) on the differentiated integrands. Moreover \(U\to0\) in \(L^4_s C^0\) by the pointwise \(1+s^{-1/6}\) bound and convergence off zero. From (AR5), \(T_1\to\log v_\flat\) strongly in \(S_{k+1}\), since its angular differential is an algebraic expression in the fields just shown to converge in \(S_k\), uniformly bounded in \(M_k\). From the starting cut argument \(\tau(s_0)\to\tau_\flat(s_0)\) strongly in \(H^{k+1}\).

The speed has the special form
\[
 V=v^2\left[1+\frac{\mathfrak b\cdot z/2-c\cdot z+
                (2s-2a+\mathfrak b\cdot c)|z|^2/4}{d_*}\right].
\]
Every term other than \(v^2\) contains at least two deviations. For each product in the numerator put one factor in \(S_{k+1}\) and the others in the uniform norm, using the tame Sobolev product inequality at each \(s\). In the limit superior, each low deviating factor costs \(O_k(d)\) by the tilted limit, and the high one \(O_k(\eta(d))\). Smooth inversion of \(d_*\) with its positive lower bound has the identical count. Since \(v^2\) converges strongly at this order,
\[
             \limsup \|V-V_\flat\|_{S_{k+1}}\le C_k d\eta(d).    \tag{AR13}
\]
Convergence at the top order of the angular velocity itself is unnecessary. Its \(S_{k+1}\) bound suffices because \(\partial_\omega\tau_\flat=O_k(d)\) through \(k+1\) orders. For the shear source,
\[
 \|V|U|^2\|_{L^1_sH^{k+1}}\le C_k\big(
 \|V\|_{L^\infty}\|U\|_{L^2_s C^0}\|U\|_{S_{k+1}}+
 \|V\|_{S_{k+1}}\|U\|_{L^4_s C^0}^2\big)\ \longrightarrow0 .
\]
Subtract the flat equation (AR8). For \(Z_\tau=\tau-\tau_\flat\),
\[
 \mathfrak D Z_\tau=-\tfrac12 V(\tau+\tau_\flat)Z_\tau
        -\tfrac12(V-V_\flat)\tau_\flat^2
        -V|U|^2-(\ell-\ell_\flat)\partial_\omega\tau_\flat .
\]
Here the multiplication coefficient has bounded \(L^1_sH^{k+1}\) norm, as does the transport velocity. The angular transport estimate at \(k+1\), (AR13), and the strongly converging starting value give
\[
       \limsup\|Z_\tau\|_{M_{k+1}}\le C_k d\eta(d) .
\]
This estimate holds also at the trace by weak lower semicontinuity. In the original angle on \(H\) the returned expansion is \(C'=-\tau(0,\omega)\). This proves the first assertion of (AR1).

For the second assertion, the maps from directions to angles at \(s_0\) converge in \(H^k\) by the smooth core and the compactness of \(P\) at that cut. The angular flow from \(s_0\) to zero has uniformly bounded \(H^{k+1}\) maps and inverses, using \(\int_I\|\ell\|_{H^{k+1}}ds<\infty\) and the uniform Lipschitz bound. Indeed the first variations and both Jacobians are bounded above and away from degeneracy by Gronwall. At angular order \(j\) in the flow equation the top variation is multiplied by \(D\ell\). The term with \(D^j\ell\) uses the bounded first variations and change of variables. In the remaining terms with a variation of order \(j-1\) use bounded second variations and \(D^2\ell\) in supremum, or the \(L^2\) norm of \(D^{j-1}\ell\) after change of variables. All intermediate products follow by the chain rule and \(H^2\subset L^\infty\) on the two-dimensional charts, since there is at most one factor above \(j-3\) for \(j\ge7\). Begin with the low variations from (M2). The same argument, solving in reverse, gives the inverse bound. Thus the final direction map is precompact in \(H^k\), and its only possible limit is the identity. The identical argument at fixed nonzero amplitude gives continuity in lower norms under convergence of inputs one order down: every extracted cap has the prescribed (U1) traces, is unique by GC-014b–c, and the low variations and the returned scalar trace converge by the same integrable boundary bounds. This suffices for the topology of the compact map in GC-027.

The proof by subsequences was for arbitrary inputs in the ball. A violation of either uniform statement would have such a subsequence, which proves (AR1). Take \(d\) small enough that \(C_k\eta(d)<1/2\), then decrease the upper amplitude. This maps the expansion ball into itself with a strict margin. No limiting argument asserts a uniform Hölder exponent for the transverse shear as the twist tends to zero. \(\square\)

## MS-7e. Quantitative size at a fixed point

This supplies the rate needed on the regular part of the **full** prescribed cone, uniformly in the choice of a fixed point at a given amplitude. By the edge calculation in UE-016 §9, \(A_k+B_k\) is small and \(F_k+B_{k-1}=O_\gamma(\epsilon)\) in (S3). In particular (S5), (S13) and (S14) there give
\[
 E_{k-1}\le C_{k,\gamma}\epsilon,\qquad
      |\nabla^j{\rm Rm}|_{\rm frame}\le C_{j,\gamma}\epsilon
                   \quad\text{on the regular core in scale units}.       \tag{AR14}
\]
The second bound uses full tensor components in uniformly regular frames on a compact subcone through the starting cut.

Take **either** fixed point of GC-027 with \(C'=C\). By (12) there, the true unit cone meets \(H\) on \(v=1\) and \(K=-N\) on that cut. Its rays have \(v=1\), constant \(\omega\), \(d\lambda/ds=-1\) from \(s=s_0\) through the edge. Indeed (M2) at fixed transverse parameter is a locally Lipschitz system in the other variables with integrable Lipschitz coefficient. Both paths solve it with the same data. Put \(\Lambda(\omega)=\lambda|_{s=0}\), so \(\lambda=\Lambda-s\). The function \(\Lambda\) and the change of angular coordinates to the regular tetrad directions have bounded \(H^j\) norms for \(8\le j\le k-8\). For the former use the regular value of the affine distance at \(s_0\), composed with \(P\) of MS-7c, and add \(s_0\). For the latter use the direction of that same point from the vertex and its regular inverse. Composition, the first variation lower bound and the angular derivative budget in MS-7c give these bounds. No small rate is used in them.

Consider the homothety field \(F\) along a true generator. At the vertex \(F=-2T\) and \(\nabla F=\mathrm{Id}\). In fact the skew part of \(\nabla F\) is invariant under the rotations and the proper half-turn fixing this orbit. Its boost and spatial rotation parts would both be invariant spatial vectors, which are zero. A homothety preserves the connection and affine geodesics, so \(F\) is a Jacobi field. In a parallel frame along the ray, for \(J=F\) or an angular Jacobi field with initial values \(0,\partial_\xi K|_p\), one has
\[
 J(\lambda)=J(0)+\lambda J'(0)
              +\int_0^\lambda(\lambda-y)\,{\cal B}(y)J(y)\,dy ,
 \qquad {\cal B}J=R(K,J)K                                    \tag{AR15}
\]
with \(R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}\). On the regular part through \(s=s_0\) the difference from the first two terms and its first affine derivative are \(O_\gamma(\epsilon)\) in \(H^j\). Indeed the rays, the parallel frames and their derivatives at fixed affine length are bounded by the differentiated smooth ODE on a compact set with a margin beyond that cut. The coefficient and its derivatives are \(O_\gamma(\epsilon)\) by (AR14), including the derivatives needed to evaluate at the varying upper endpoint. Integration gives the bounds. Use the frame parallel from the vertex here. Its change to the parallel frame of the annulus is constant along each ray and bounded through \(H^j\) by the starting cut calculation.

On the remaining interval hold \(s\) fixed for angular differentiation, so the integral from the starting cut is \(\int_s^{s_0}(z-s){\cal B}(z)J(z)\,dz\). Here
\[
 \int_0^{s_0}z\|{\cal B}(z)\|_{H^j}\,dz
 \le \|z^{1/3}\|_{L^2(0,s_0)}
                 \|z^{2/3}{\cal B}\|_{S_j}\le C_{j,\gamma}\epsilon .
\]
Use the Sobolev algebra bound to absorb this term in the supremum norm for \(J\). This works first on every closed truncated interval. The integral converges at zero in \(H^j\) by the same bound. Consequently \(F|_H=-2T_\parallel+\Lambda K+O_{H^j}(\epsilon)\), where \(T_\parallel\) is parallel transport of \(T\). Equation (AR4) gives the exact value \(g_{(4)}(F,F)|_H=|B|_g^2\). Since \(g_{(4)}(K,T_\parallel)=-1\),
\[
 |B|_g^2=-4+4\Lambda+O_{H^j}(\epsilon),\qquad
            \|\Lambda-1\|_{H^j}\le C_{j,\gamma}\epsilon .         \tag{AR16}
\]
With the angular data the derivative of the cut position also includes a multiple of \(K\), which drops out of all screen inner products. Thus \(\Theta^*g-q=O_{H^{j-1}}(\epsilon)\). This controls the values of the Jacobi fields at the rough edge, without estimating their first affine derivatives there.

For the expansion use the Jacobi matrix and its derivative at the regular cut. Its inverse on the quotient screen is bounded since the model affine distance there is \(1-s_0\) and the actual distance differs by \(O_\gamma(\epsilon)\). The expansion departure from \(2/\lambda\) and the shear are \(O_\gamma(\epsilon)\) there in \(H^{j-1}\). From \(N\widehat n=-(\operatorname{tr}n)\widehat n-R_{\cdot N\cdot N}\) in the parallel screen, the \(M_k\) bound on the trace and (AR14),
\[
 \|\widehat n(s)\|_{H^{j-1}}
        \le C_{j,\gamma}\epsilon\left(1+
                       \Big(\int_s^{s_0}z^{-4/3}dz\Big)^{1/2}\right).
\]
Integrate from \(s_0\), using an integrating factor bounded with its inverse in \(H^{j-1}\). The square is integrable uniformly. The trace is separated from zero on this segment. On the regular part the Jacobi equation gives the angular matrix \(\lambda I+O_\gamma(\epsilon\lambda^3)\) in parallel screens and derivative \(I+O_\gamma(\epsilon\lambda^2)\), by integrating first with \(\|J\|\le C\lambda\). Hence the correction integral in (13) of GC-027 is \(O_\gamma(\epsilon^2)\) in \(H^{j-1}\), on the regular part by substitution to a fixed integration interval and on the rest at fixed \(s\). This proves
\[
                  \|C-2\|_{H^{j-1}}\le C_{j,\gamma}\epsilon .
                                                                  \tag{AR17}
\]
By GC-027a, \(\varphi=O_\gamma(\epsilon)\) in \(H^{j+1}\), using (7) and invertibility of \(\Delta_q+2\) on the invariant scalars. Expand \(e^{2\varphi}K_g=1-\Delta_q\varphi\), move \(2\varphi\) to the linear side, and use the previously small \(\|\varphi\|_{H^{k+2}}\) to absorb the quadratic product.

Also \(\Theta-\mathrm{Id}=O_\gamma(\epsilon)\) in \(H^j\). Indeed \(\Theta^*q-q=O_{H^{j-1}}(\epsilon)\) by the preceding bounds. Write \(\Theta(x)=\exp_x U(x)\) using the round exponential and (AR1). The derivative of the metric pullback is \(\mathcal L_U q\) with remainder bounded by \(C_j\|U\|_{H^j}^2\) in \(H^{j-1}\) by the chain and product rules in the smooth atlas. For equivariant \(U\), \(\|U\|_{H^j}\le C_j\|\mathcal L_Uq\|_{H^{j-1}}\). Take the trace-free part and divergence, obtaining \((\Delta_q+1)U^\flat\) with rough Laplacian. Its kernel consists of the exact and coexact first harmonics, absent under the stated rotations. Round harmonic inversion proves the inequality. Absorption by smallness gives the claimed rate and the same rate for the inverse.

For the lower conormal orders in GC-027g we give the details of replacing a small geometry bound by \(O_\gamma(\epsilon)\). Apply the estimates for (S19) with ordinary rotations at order \(i=j-3>12\), now justified by \(G_k\). All the terms with \(G_{i-1}\) can be absorbed since \(G_{i-1}\le C_i G_i\), and \(e+G_{i-1}+E_{12}\) is sufficiently small. The edge data \(A_i\) are \(O_\gamma(\epsilon)\) by (AR17) and GC-027a. Thus \(G_i=O_\gamma(\epsilon)\). On a doubled \(s\)-interval, bounds on \(f,s\partial_s f\) in \(S_b\) give the pointwise \(H^b\) bound with factor \(Cs^{-1/2}\). Apply (S8)–(S10) to \(s^{2/3}W_0\) to obtain \(W_0=O_\gamma(\epsilon s^{-7/6})\). For the other components the second rows of (S8) give \(s^{2/3}\partial_s W_h=O_{S_b}(\epsilon)\), \(h\ge1\), hence \(W_h=O_\gamma(\epsilon s^{-1/6})\) by integration. Here \(b\le i-2\) reserves the angular derivative in (S8). From (G2) the worst pointwise source for \(s\partial_s\Delta n\) is \(sW_0\), of size \(O_\gamma(\epsilon s^{-1/6})\). All other connection sources after multiplication by \(s\) are \(O_\gamma(\epsilon)\) in deviation, using \(s n\) and at most \(sW_1,sW_2,sW_3\). The logarithmic derivatives of \(c/s,a/s\) are the already controlled \(Nc,Na\) minus the corresponding quotients. The better \(l_{Li}\) bound after one logarithmic derivative follows from \(sW_3=O_\gamma(\epsilon s^{5/6})\) and \(shl\). These are the coefficient weights used in (S9). Differentiating that system by \(s\partial_s\) repeats the same estimates, since every scalar weight differentiates to a constant times itself and the angular matrix inverse stays bounded. Inductively spend two angular orders per additional logarithmic order and two more for angular embedding.

On the regular timelike portion use Fermi coordinates on the normalized centre geodesic. In a compact interior subcone, including a margin past the regular starting cut, they are near the model and have the \(O_\gamma(\epsilon)\) scaled estimates at the required finite orders. Indeed the spatial radial segments from that geodesic lie in a slightly larger compact timelike subcone in the model, and still do by the initial small metric bounds. The variations of the spacelike exponential map are Jacobi fields with initial data given by the orthonormal parallel tetrad. In parallel frames they differ from the affine model by \(O_\gamma(\epsilon)\) with the required parameter derivatives by (AR14), as on the regular portion of (AR15), now with Cartesian initial velocity as variable. This yields the metric estimate by taking their inner products, including the time variation. The inverse and domain follow by the strict model Jacobian bound and preliminary smallness. At the centre the metric and first derivatives have their exact Fermi values. On the regular annular overlap the affine labels and screen have the same rates in this chart. The points are on the actual rays from \(p(1)\) at distance \(\Lambda-s\), with direction \(\Theta^{-1}(\omega)\), and the other scales are obtained by homothety. Use (AR16), the rate for \(\Theta\), regular geodesic dependence, and the affine frame formulas. Specifically \(N\) is fixed by the affine derivative and \(e_i=E_i^A\partial_A+c_iN\) with \(E,c\) controlled. Pairing and orthogonality then determine \(L\). These formulas give the estimate at \(s=.14\). For \(.14\le s\le .19\), including the starting graphs at \(v=6\sigma\) of GC-027g, continue these same straight affine labels by ordinary geodesic uniqueness. Each point stays within the regular Fermi chart since the model radius ratio decreases. Parallel propagation of the tetrad with the already estimated Fermi coefficients, differentiated at fixed \(v\) in the regular angular atlas, gives the \(O_\gamma(\epsilon)\) bounds throughout this interval by Gronwall. Thus the estimates on the overlap use no extension of the stationary estimate (S5) past its own terminal cut. This verifies the low-order size assumption of GC-027g with bound \(O_\gamma(\epsilon)\) in the actual charts. \(\square\)
