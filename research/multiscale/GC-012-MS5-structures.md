# GC-012. Conformal slab identities for MS-5

Status at reassignment. Structural identities and proposed a priori strategy, no completed continuation argument. The remaining issues include uniform bootstrap, endpoint regularity and existence of the entire desired slab.

## Regular equations

Scale the initial large incoming cone \(v=V\) to \(v=1\) by an ordinary constant dilation. Set \(x=1-1/v,\ \Omega=1-x,\ \bar g=\Omega^2g\), \(N=-2\bar\nabla x=-2\nabla_g v=\partial_u\) where \(u\) is incoming affine. Choose \(L=\Omega^{-2}L_{\rm phys},\ e_i=\Omega^{-1}e_i^{\rm phys}\). They remain parallel along \(N\), since \(N\Omega=e_i\Omega=0,\ \nabla_g\log\Omega=\Omega N/2,\ L_{\rm phys}\Omega=-\Omega^2\), and the conformal connection terms cancel exactly. The new triad has \(Lx=1,\ e_i x=0\). All unmarked covariant quantities below refer to \(\bar g\).
Define
\[
 S_{ab}=\tfrac12(\operatorname{Ric}_{ab}-R\bar g_{ab}/6),\qquad
 d_{abcd}=\Omega^{-1}\bar C_{abcd}.
\]
Here \(d\) is the rescaled Weyl tensor with all indices down. On \(\Omega>0\) the vacuum conformal equations in this optical gauge are
\[
 \nabla_aN_b=-2\Omega S_{ab},\quad S_{aN}=0,\qquad
 \nabla_a S_{bc}-\nabla_b S_{ac}=\tfrac12 d_{Ncab},
\quad \nabla^a d_{abcd}=0,
\quad \bar R_{abcd}=\Omega d_{abcd}+(\bar g\owedge S)_{abcd}.    \tag{1}
\]
Indeed the conformal Schouten relation reads \(0=S_{ab}+\Omega^{-1}\nabla_a\nabla_b\Omega\) since the gradient is null. Commuting the Hessian and using the curvature decomposition gives the Cotton equation, and contracted Bianchi gives the final divergence identity. The formulas use \(R_{abcd}=g(e_a,R(e_c,e_d)e_b)\). In particular
\[
 \nabla_N S_{bc}=\tfrac12 d_{NcNb}+2\Omega S_b{}^j S_{jc}        \tag{2}
\]
because \((\nabla_b S)_{Nc}=-(\nabla_bN)^aS_{ac}\) and \(S_{Nc}=0\). Here and below \(i,j\) are screen indices.

Write \(T_{ij}=S_{ij},\ s_i=S_{Li},\ \mu=S_{LL}\). In the notation of MS-2e,
\[
 n=-2\Omega T,\quad h_i=\Omega s_i,\quad h_L=\Omega\mu,\quad
 n_{Li}=-2h_i,\quad\kappa=-\Omega\mu .
\]
No division by \(\Omega\) is used to estimate \(S\). In the compactified Minkowski model, \(R_*=1-u\Omega\),
\[
 \bar g=-4du\,dx+R_*^2 q,\quad
 T^\circ=I/(2R_*),\quad s^\circ=\mu^\circ=0,\quad
 n^\circ=-\Omega I/R_*,\quad l^\circ=uI/R_*.
\]
The affine equations (G2) of MS-2-geometry.md hold with this full curvature. In particular
\[
\begin{split}
 Nl_{ij}&=2T_{ij}+\Omega d_{jLNi}-n_{ip}l_{pj},\\
 N\widehat l&=2\widehat T-\mathrm{tf}\,\mathrm{sym}(n l),\\
 Nl_{Li}&=\Omega d_{iLNL}+2s_i+2h_j l_{ji},\\
 NP_{Xij}&=\Omega d_{jiNX}-n_{Xk}P_{e_kij}.
\end{split}                                                       \tag{3}
\]
The angular Cotton equation for the incoming tensor is
\[
 \mathcal D_i T_{jk}-\mathcal D_j T_{ik}
    +\Omega(T_{ik}s_j-T_{jk}s_i)=\tfrac12 d_{Nkij} .            \tag{4}
\]
For instance \((\nabla_i S)_{jk}=\mathcal D_i T_{jk}-n_{ij}s_k/2-n_{ik}s_j/2\). This relation replaces division of the incoming Codazzi identity by \(\Omega\). Together with \(N\operatorname{tr}T=2\Omega |T|^2\) and (2), it recovers an extra angular derivative on \(T\) by the same round trace-free divergence argument as UE-002, step 1. Its transverse terms \(c_iNT\) use \(c_i/u\) times \(uW_0\). The needed extra angular derivative on the right side of the second equation in (3) is therefore available. The outgoing Codazzi right side becomes
\[
 \mathcal D_i l_{jk}-\mathcal D_j l_{ik}-(h_j l_{ik}-h_i l_{jk})
 =\Omega d_{kLij}+\delta_{ki}s_j-\delta_{kj}s_i.                 \tag{5}
\]

## Extra angular derivative on the outgoing front

On \(u=0\), \(l\) is symmetric, \(l_{Li}=0\) and \(L\) generates the cone. With \(\theta=\operatorname{tr}l\) one has
\[
 \mathcal D_L l=-\Omega\mu l-l^2-\Omega d_{\cdot L\cdot L}-\mu I,
 \qquad L\theta=-(2+\Omega\theta)\mu-\theta^2/2-|\widehat l|^2.
\]
The Cotton equation gives
\[
 \mathcal D_L s_i=e_i\mu-2l_{ij}s_j+\tfrac12 d_{NLLi}.
\]
Indeed \((\nabla_L S)_{iL}=\mathcal D_Ls_i+h_i\mu-\kappa s_i\) and \((\nabla_i S)_{LL}=e_i\mu+2h_i\mu-2l_{ij}s_j\), and \(h_i\mu+\kappa s_i=0\). Use the quantity
\[
 J_i=e_i\theta+(2+\Omega\theta)s_i.
\]
Using \(L\Omega=-1,\ e_i\Omega=0,\ \mathcal D_L d\theta=d L\theta-l\,d\theta\) gives
\[
 \mathcal D_L J=-(\Omega\mu+\theta)J-l J-d|\widehat l|^2
 -(2+\Omega\theta)\widehat l\,s-\Omega|\widehat l|^2s
 +\tfrac12(2+\Omega\theta)d_{NLL\cdot}.                        \tag{6}
\]
The differential \(d\) acting on scalars here is a screen differential. There is no derivative of \(\mu\) left, including at \(\Omega=0\). This is the compactified replacement for (G6) and is a regular bounded-interval estimate. Together with (5) it yields the extra derivative on front \(\widehat l\), propagated by (3).

## Pair-one correction

Use the Weyl variables of MS-2a for \(d\) in place of \(R\). Their equations are identical by (1). Put \(Q=T(m,m)\) with \(m=e_1+i e_2\). Equation (2) gives
\[
 NQ=W_0+2\Omega(\operatorname{tr}T)Q,\quad
 B_m=-\Omega Q,\qquad P=-C_{\bar m}Q.
\]
Thus
\[
 -C_{\bar m}W_0=NP+(NC_{\bar m})Q+2\Omega C_{\bar m}(\operatorname{tr}T)Q .
\]
By (3), \(NC_{\bar m}\) has in addition to the old loss-free terms a multiple of \(T(\bar m,\bar m)\). This costs at worst a product of two \(O(e|u|^{-1/6})\) terms, admissible in \(L^2_u\). The new \(P\) needs an angular derivative of \(T\) at top order and \(uNT\), precisely (2), (4). No division by \(\Omega\) occurs in the correction. A scalar choice of its high-order correction for the flat lifted commutations is given by GC-011f. In a finite slab one can instead use just \(\partial_x,u\partial_u,\partial_\theta\) directly, paying bounded commutator coefficients for flat terms without requiring their cancellation by a conformal Killing field.

## Further proposed steps

If the physical outgoing cone has affine normalized parameter \(v\) and its end is shear-free, its unphysical generator \(\Omega^{-2}\partial_v=\partial_x\) is affine as well. In the frame adapted to that cone one has \(S_{LL}=0,\ W_4=0\); the conformal angular metric takes the form \((1+\Omega C(\theta))^2\gamma_\infty\). The characteristic hierarchy along \(L\) should proceed by \(W_3\) (Bianchi with \(W_4=0,C_L=0\)), \(s_i\) (Cotton), \(W_2\) (Bianchi), \(T_{ij}\) (Cotton \(\nabla_L S_{ij}-\nabla_i S_{Lj}\)), then \(W_1,W_0\). The corner values come from \(x=0\) where \(\Omega=1\). These estimates and regularity of the required jets need a separate proof.

Over a fixed strip \(0\le x\le1\) use the positive row currents with weights \(|u|^{4/3},1,1,1\), a bounded positive decreasing multiplier in \(u\) with derivative comparable to \(-|u|^{-1/2}\), and an exponential in \(x\). The latter absorbs all bounded coefficients on first fields. The weighted \(W_4\) estimate is supplied by the decreasing multiplier. Compactified Minkowski has bounded nonzero incoming expansion and vanishing \(u=0\) outgoing expansion, so the bounded linear terms can be handled by Gronwall. In the outer comparison (G8) shift the affine origin and tilt the screen in this compactified Minkowski model. The angular connection errors arising from the tilted comparison should again involve only the tilt through order \(k\), since its derivative multiplies \(N\). Quantitative estimates for these comparisons, the precise boundary terms and extension to \(x=1\) remain to be supplied.

