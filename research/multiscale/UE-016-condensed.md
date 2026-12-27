# UE-016. Stationary angular estimate for the fixed input ball

Use the homogeneous q-screen of UE-014, all fields in scale units evaluated at \(v=1\). Set \(s=u/v,\ D=s\partial_s,\ p=2/3,\ d=1/6\), and \(M_j=L^\infty_s H^j,\ S_j=L^2_sH^j\) on \(0<s\le s_0=.14\). Use the q-covariant angular operators, absorbing the round spin connection into them. Equivalently subtract \(\omega^q(X^\omega)\) from \(P_X\) to get the tensor \(p_X\). Its N equation is exactly (G2) with \(p_X,p_{e_i}\) in place of the two P entries, since \(NX^\omega=-n_{Xi}E_i\). Subtract the flat values of the geometry below. Write
\[
 \begin{split}
 \mathbf W&=(s^p W_0,W_1,s^{-1/4}(W_2,W_3,W_4)),\qquad E_j=S_j(\mathbf W),\\
 G_j&=M_j(E,b,c/s,a/s,h_i,h_L,p_X,l,s^{-3/4}l_L,\tau,s^d n)\\
    &\qquad +S_j(\nabla n,\nabla l)+M_j(\nabla\tau,\nabla\widehat l),
                    \qquad\tau=\operatorname{tr}n .
 \end{split}
\]
Let \(A_j\) be the \(H^j\) size of the regular (U1) geometry plus \(H^{j+1}\) of \(\tau,\widehat l\) there, \(B_j\) the \(H^j\) size of the three (U1) curvature traces, \(F_j=\|\widehat l(0)\|_{H^{j+1}}\). Assume the low homogeneous cap estimates at size e and \(D_*=e+A_k+B_k\) sufficiently small after fixing k. Then
\[
                 G_j+E_j\le C_k D_*,\qquad
                 E_j\le C_k(B_j+F_kD_*),\qquad j\le k .            \tag{SA}
\]

For the quantitative assertion correct only pair one by replacing \(W_2\) there with \(W_2-P_F,\ P_F=C_F B_m,\ C_F=C_{\bar m}(0)\) propagated constantly along N. Equations (2),(3) of MS-2a give
\[
  -C_{\bar m} W_0=NP_F+\tau P_F-(C_{\bar m}-C_F)W_0,\quad
   C_{\bar m}-C_F=-\tfrac12\int_0^s\sum_i n(\bar m,e_i)l(e_i,\bar m)\,dz .
\]
The flat integrand vanishes; the low bounds give \(O(e s^{5/6})\) for the integral. Thus \(P-P_F=O(e^2s^{2/3})\), the corrected trace is unchanged and the leftover has a gain \(s^{1/6}\) beyond the \(W_0\) weight. In particular this does not multiply a high-order singular curvature by a nonvanishing coefficient. The first row needs only \(m P_F\).

First use the uncommuted physical current of UE-002 on the entire positive shell \(1\le V^-\le2\), including the annulus to \(s=1/5\) and the real core. The scalar multiplier is the same \(H/V^-\) including on \(.68<Q<.69\). There the uncorrected Weyl tensors are identical, and changing the multipliers costs \(O(e)\) times the squared curvature. The low correction satisfies \(S_0(s^{-1/4}P_F,\nabla P_F,DP_F)\lesssim F_1(e+\mathcal E_0)\) by \(2d+1/2<1\), the crude low bounds for \(B_m\), and \(DP_F=-s C_F W_0-s\tau P_F\). Here \(\mathcal E_0\) is the enlarged annular norm plus the ordinary regular core curvature norm. Thus the integrated errors are \(Ce\mathcal E_0^2+CF_1e\mathcal E_0+C(F_1e)^2\). The two V-fluxes cancel exactly by homogeneity, since the physical current has degree \(-3\), and the remaining incoming flux is bounded by \(CB_0^2\) as justified below. Consequently
\[
                         \mathcal E_0\le C(B_0+F_1 e).
\]
At \(s=.14\) the Cartesian ratio is below .755. In the homogeneous harmonic chart on the timelike core the vacuum identity \(\Box_g{\rm Rm}={\rm Rm}*{\rm Rm}\), obtained by contracting differential Bianchi and commuting, reduces at \(y^0=1\) to an elliptic system for \((y^0)^2{\rm Rm}_{\rm coord}\) with principal matrix \(I-z\otimes z+O(e),\ z=\mathbf y/y^0\). Its coefficients, including one factor of curvature at order zero, have uniform smooth bounds through every fixed order on \(|z|\le.84\) by UE-014. Interior estimates on \(.78<.81\) bound all required covariant curvature derivatives at the cut by \(C_j\mathcal E_0\); the spatial \(L^2\) norm at \(y^0=1\) follows by integration along homogeneous rays in the shell. The angular tangent \((E^{-1})_A^i(e_i-c_iN)\) and the frame connection in its direction are controlled through \(H^{j-1}\) at the cut by \(G_{j-1}\). Differentiating the pulled-back components of \(\nabla^a{\rm Rm}\) uses just these coefficients and \(\nabla^{a+1}{\rm Rm}\). Iteration therefore bounds \(W_i(s_0)\) in \(H^j\) by \(C_j\mathcal E_0\), with no new high transition estimate.

At order j use lifted angular Lie rotations \(\Omega_i\) and \(T_I=J_h\Omega^I,\ J_h=(1-h^2\sum\Omega_i^2)^{-1}\), through \(|I|=j\). They commute with all equivariant angular operators. Superscript h on a norm means taking these regularized derivatives. For bundle multipliers A the resolvent identity gives
\[
 \|J_h(AZ)\|_2\lesssim\|A\|_{C^2}\|J_h Z\|_2,\qquad
 \|[J_h,A]Z\|_2\lesssim\|A\|_{C^3}\|J_h Z\|_{H^{-1}} .
\]
Indeed \(h^2 J_h:H^{-2}\to L^2\) uniformly and \([\sum\Omega_i^2,A]\) is first order, so duality gives both bounds and their consequence for multiplication on regularized \(H^{-1}\). For \(X_i=DW_i\), the first genuine row at zero and all genuine second rows give
\[
 \begin{split}
 (1-a/s)X_0+(c_m/s)X_1&=-2W_0+b\nabla W_0-E_m\nabla W_1-T^q_{L,0}+T^q_{m,1},\\
 X_{i+1}&=\bar c_m X_i+s(\bar E_m\nabla W_i-T^q_{\bar m,i}),
 \end{split}
\]
with round connection terms absorbed. In the weights of \(\mathbf W\) the left matrix is \(I+O(e)\) and the right matrices multiplying \(\mathbf W,\nabla\mathbf W\) are bounded, including \(s^{1-1/4-p}=s^{1/12}\) on the extreme in the second row of pair one. Thus \(\|\mathbf X\|_{L^2 H^{j-2}}\lesssim E_{j-1}\) at the known order. At the new order \(j>12\), let \(g_*=e+G_{j-1},\ w_*=E_{12}\). Commuting the same matrix system gives
\[
 \sum_{|I|\le j}\|T_I\mathbf X\|_{L^2 H^{-1}}
       \lesssim_j E_j^h+g_* E_{j-1}+w_* G_j^h .
\]
The left perturbation and its one-rotation term are absorbed, since \(\sum_{|I|<j}\|T_I f\|_2\lesssim_j\sum_{|I|\le j}\|T_I f\|_{H^{-1}}\) by rotation ellipticity. For a top regularized coefficient use the multiplier estimate against the low curvature or radial derivative in \(L^2 C^2\), and for interior splits use at most \(j-1\) curvature and geometry orders by angular Sobolev. This proves the required commutator control even for \([J_h,A]D\Omega^I W\).

For clarity the geometry induction, in order, gives
\[
 G_j^h\lesssim_j A_j+E_j^h+g_*(G_{j-1}+E_{j-1})+(e+w_*)G_j^h.
\]
Use \(N(\tau+2/r)=2(\tau+2/r)/r-|n+I/r|^2,\ r=1-s\), also with one angular derivative. The highest derivative of n in the last term costs \(Ce\|s^{-d}\|_{L^2} S_j^h(\nabla n)\) upon integration. Obtain \(h_i,h_L\) by (G2) from \(W_1,W_2\); the flat n coefficient is bounded. Integrate \(Nc=-h-nc,\ Na=-h_L+2h\cdot c\), dividing by s only after integration. In incoming (G4) invert the round divergence of \(\widehat n\) using the trace gradient, the identity-killing spin action and the improved h. The angular principal perturbation costs \(Ce S_j^h(\nabla n)\) for the top n and \(Ce G_j^h\) for the top frame. Substitute \(Nn=-n^2-R_{\cdot N\cdot N}\) in \(cNn\); its extreme is \(s^{1-p}(c/s)\mathbf W_0\). Round ellipticity gives \(S_j^h(n,\nabla n)\), then Riccati gives \(S_j^h(s^p Nn)\). Integration from an averaged value on \([.09,.11]\) gives \(M_j^h(s^d n)\) by \(p-1/2=d\). Now (G2) gives E,b,p,l, and \(s^{-3/4}l_L\) by the \(s^{-1/4}W_3\) primitive. An extra angular derivative on \(N\widehat l=-\operatorname{symtf}(nl)\) uses \(\nabla\widehat n,\nabla\widehat l\) at linear order and \(Ce\|s^{-d}\|_2 S_j^h(\nabla l)\) otherwise. Outgoing (G4) gives the two remaining scalar gradients of l by orthogonality of gradients and rotated gradients. In all these estimates the resolvent product rule handles a highest derivative, and lower splits use the known norms and \(4d<1\).

Put \(R_j=(e+F_j)E_j^h+g_*E_{j-1}+(w_*+F_j)(G_j^h+G_{j-1})\). Each angular Bianchi error in S, with weight \(s^p\) in pair zero, costs \(C_j R_j\). Derivative errors use the preceding radial bound or the angular commutator. Singular n above pair zero multiplies \(W_{\ge2}\). The first-row extreme uses \(s^{3/4}\) in \(C_L\). In the second row the integral above gives \(M_j^h(s^{-5/6}(C_{\bar m}-C_F))\lesssim_j G_j^h+g_*G_{j-1}\). The correction satisfies
\(S_j^h(s^{-1/4}P_F,\nabla P_F,DP_F)+M_j^h(s^dP_F)\lesssim_j F_j(E_j^h+E_{j-1}+G_j^h+G_{j-1})\) by its explicit formula and the extra n derivative. Thus the signed current gives
\[
      E_j^h\lesssim_j B_j+\mathcal E_0+R_j .
\]
Indeed the v-fluxes cancel, and the absolute terminal flux is bounded by \(C_j(\mathcal E_0+F_j(G_j^h+G_{j-1}))^2\). For the front the three corrected second-row equations give \(N(W_2-P_F,W_3,W_4)\in L^2_s H^{j-2}\) using \(E_{j-1}\) and the known radial derivative bound. These \(H^{j-2}\) traces equal the low prescribed ones, and fixed-h \(T_I:H^{j-2}\to L^2\) recovers their regularized traces, uniformly bounded by \(C_j B_j\). All other flux terms vanish along a sequence \(\eta\downarrow0\) with \(\eta\|\mathbf W^h(\eta)\|_2^2\to0\), using \(a-s,c=O(s)\) and the pair-zero \(s^{4/3}\) weight. At low \(j\le12\) use the ordinary rotations and existing crude low coefficient bounds, giving \(E_j\lesssim_j B_j+F_j e\). Absorbing the small terms at the new order, removing h by weak compactness and inducting proves (SA).

In GC-027 canonical conformal angles \(l(0)=(1-D/2)I-S_q B/2\), so \(F_k=O(\epsilon)\). The Gauss trace is \(-K_{g_0}+(2-D)C/4\), \(O_{H^{k-1}}(\epsilon^2)\) by GC-027 (7). The curl uses only the azimuthal torsion, \(O_{H^{k+1}}(\epsilon)\). Codazzi and Riccati give \(W_3,W_4=O_{H^k}(\epsilon)\). Thus \(B_{k-1}=O(\epsilon)\), \(G_k+E_k=o_{d_{\rm ball}\to0}(1)\) and \(E_{k-1}=O(\epsilon)\), without requiring any high-order signed transport at the front.

