# GC-027. Inverting the exact raw axial boundary prescription by a cut test

**Claim and limits.** This gives an independent finite-order reduction for the **fixed original raw seeds (1) of GC-017**, including both the round projections and their direction marking. The construction here requires the actual positive cap with the input-output estimates stated explicitly in §e. Those estimates are separate. We do not infer them from a derivative-losing comparison theorem. Sections a–d prove the boundary equations, the precise inverse on the projected data and the exact vanishing of the displacement at a fixed point. Section e gives the conditional compactness argument. The old auxiliary problem, original physical cut and entire regular extension are addressed at the end.

Use the sign and normalization conventions of GC-010 and GC-017. All \(H^j\) are round Sobolev spaces. Take a sufficiently large but finite integer \(k\), above every required lower-order application, including the data orders of GC-018 with reserve. Parameter choices will be made after \(k\), first \(\gamma\), then the remaining fixed auxiliary parameters, then \(\epsilon=d_\gamma\epsilon_{\rm SR}\) sufficiently small. The two meridional poles and the axial Killing field \(J\) are fixed. Work throughout invariantly under the axial rotations and under the additional proper rotation \(I:(t,\phi)\mapsto(-t,-\phi)\) in \(t=-\cos\theta\). In particular invariant scalars are even functions of \(t\), meridional gradients have odd \(t\)-component, and invariant purely azimuthal fields are \(b(t)J\) with \(b\) odd. The round area and orientation are preserved by this whole group.

Write
\[
 Z_*=\epsilon\beta(t)J,\qquad S_gB=\mathcal L_Bg-(\operatorname{div}_g B)g .
\]
Here \(\beta(t)=\int_0^t a(\theta(y))(1-y^2)^{-1}dy\) is the **given** GC-017a seed, with the same cutoff and fixed normalized multiplier. In the usual polar chart this is the integral from \(\pi/2\) to \(\theta\). The two desired right hand sides, with the amplitude already included, are
\[
       T_l=\Pi_{2\le\ell\le\ell_0}\operatorname{curl}_q Z_*,
 \qquad T_h=\Pi_{\ell>\ell_0}
               \operatorname{curl}_q\operatorname{div}_q S_qZ_*.
                                                                  \tag{1}
\]
No dependence of these fixed functions on a changing ray map is intended. Both are invariant, the low scalar has no mean and the missing \(\ell=1\) component is zero identically.

## GC-027a. Solving the unprimed tuple with an independent expansion

Fix as **inputs** an invariant purely azimuthal \(Z=b(t)J\in H^{k+3}\) near \(Z_*\) and an invariant \(C\) with \(C-2\in H^{k+1}\) small. Use for now \(\|Z\|_{k+3}\le L\epsilon\) with fixed \(L\), \(\|C-2\|_{k+1}\le\eta_*\ll1\). Seek a conformal factor \(\varphi\in H^{k+2}\), normalized metric \(g=e^{2\varphi}q\), meridional field \(P\), and the exact boundary tuple with \(B=Z+P,\ W_0=1\). The notation \(P\) in this note denotes a **vector**, not the scalar \(P_0=\kappa/2\) in GC-010. Put \(D=\operatorname{div}_gB\). The equations required are
\[
\begin{split}
 D-BD&=\tfrac12 D^2+\tfrac14|S_gB|_g^2+\kappa(2D-4),\\
 (2-\mathcal L_B-D)\eta&=\tfrac12\operatorname{div}_g S_gB-\tfrac12dD,\\
 2(K_g-\operatorname{div}_g\eta-|\eta|_g^2)
                        &=(1-D+2\kappa)C-BC .
\end{split}                                                       \tag{2}
\]
The normalized incoming metric derivative is \(-g+\mathcal L_Bg/2\). All three equations are the same as GC-010 (2) and incoming Raychaudhuri. We prove local existence, uniqueness in the indicated small ball, continuity in one lower order, and
\[
\begin{split}
  \|D\|_{k+1}+\|P\|_{k+2}+|\kappa|&\le C_L\epsilon^2,\\
  \|\varphi\|_{k+2}&\le C_L\big(\epsilon^2+\|C-2\|_k+
                                      \epsilon^2\|C-2\|_{k+1}\big),\\
  \|\eta\|_{k+1}&\le C_L(\epsilon+\|\varphi\|_{k+2}),\\
  \|\eta\|_{k}&\le C_L\epsilon,\qquad
            \|\operatorname{div}_q\eta\|_{k-1}\le C_L\epsilon^2 .
\end{split}                                                       \tag{3}
\]
An additional useful angular estimate is \(\|\eta_{\rm mer}\|_k\le C_L\epsilon^2\), where \(\eta_{\rm mer}\) is the meridional part. These bounds suffice for the lower order auxiliary problem. At the top order they distinguish what costs an extra derivative.

### Sobolev transport bound

Use the norms defined by \(1+\mathcal D\) for the nonnegative round Hodge Laplacian \(\mathcal D\) on scalars and one-forms. On the invariant subspaces all projections and inverses below preserve the indicated symmetries. For \(s=k-1,k,k+1\) and \(\sigma=1,2\),
\[
 \mathcal K_{\sigma,B,d}=(\sigma-\mathcal L_B-d)^{-1},\qquad
 \|\mathcal K_{\sigma,B,d}\|_{H^s\to H^s}
   \le(\sigma-C_s(\|B\|_{H^{s+1}}+\|d\|_{H^s}))^{-1}.           \tag{4}
\]
Here \(d\) in the subscript is a multiplicative scalar, and the norms in the denominator are assumed sufficiently small. The coefficient **one** in front of the reciprocal is convenient for the elliptic step. One verification is to write the exact Hodge norm as the binomially weighted sum of squares of rotation Lie derivatives of orders through \(s\). Indeed \(-\sum_{i=1}^3\mathcal L_{J_i}^2=\mathcal D\) on scalars and one-forms by the spherical harmonic identity and commutation of rotations with \(d\) and \(*\); the Casimir commutes with each rotation and these vector derivatives are skew adjoint. For each differentiated transport, integration by parts and the algebraic slot terms cost \(C\|\nabla B\|_\infty\). The commutators have one fewer derivative on the transported field in their undifferentiated slot, with the differentiated vector field carrying at most \(s+1\) derivatives. The usual Sobolev product rule in two dimensions gives the exponential bound with the stated exponent for the flow semigroup. Integrate against \(e^{-\sigma s'}ds'\) for \(s'\ge0\). Smooth approximation or the ordinary flow and its differentiated equation justify this for the finite regularity indicated. Uniqueness follows from the same estimate in the forward semigroup. A difference of two such inverses has the resolvent identity
\[
         \mathcal K-\widetilde{\mathcal K}
          =\mathcal K(\mathcal L_{B-\widetilde B}
                               +d-\widetilde d)\widetilde{\mathcal K}.
\]
We use it one order lower than the individual estimate when a derivative falls on the transported field.

### Meridional field

For any fixed small invariant \(\varphi\in H^{k+2}\), put
\[
 {\cal D}_0=e^{2\varphi}D,\qquad
 P=e^{-2\varphi}\nabla_q\Delta_q^{-1}{\cal D}_0 .
\]
The inverse is on round mean zero, with \(\Delta_q\) nonpositive. Then \(P\) is meridional, \(\operatorname{div}_g Z=0\), and \(D=\operatorname{div}_g(P+Z)\) exactly. Work on a closed \(H^{k+1}\) ball of mean-zero invariant \({\cal D}_0\) of radius \(L_1\epsilon^2\), with the \(H^k\) metric. It is complete by weak compactness of the high ball. Set \(G=D^2/2+|S_qB|_q^2/4,\ H=2D-4\), using \(S_gB=e^{2\varphi}S_qB\). Let \(L_P=(1-P\cdot\nabla)^{-1}\) on scalars, and use the new value
\[
 \kappa=-\frac{\int e^{2\varphi}L_P G\,dA_q}
                   {\int e^{2\varphi}L_P H\,dA_q},\qquad
 {\cal D}_{0,{\rm new}}=e^{2\varphi}(L_PG+\kappa L_P H).
\]
The constant is fixed by the correct **metric** mean. As \(Z\) acts trivially on invariant scalars, this is (2) at a fixed point. By (4), the numerator is \(O_L(\epsilon^2)\), the denominator differs from \(-4\int e^{2\varphi}dA_q\) by \(O_{L_1}(\epsilon^2)\), and the high ball is preserved for \(L_1\) large then \(\epsilon\) small. Products of meridional and azimuthal deformations actually have zero contraction, since they are respectively diagonal and off diagonal in the round polar coframe. In any case the variation of \(G\) at one lower order costs at most \(C_L\epsilon\|\delta{\cal D}_0\|_k\); the resolvent variation costs \(C_L\epsilon^2\|\delta{\cal D}_0\|_k\) on \(G\). For \(H\) use \(L_P1=1\) and its prefactor \(\kappa\). These estimates prove contraction and the first bound in (3). They give, for changes of the supplied \(\varphi,Z\),
\[
 \|\delta D\|_k+\|\delta P\|_{k+1}+|\delta\kappa|
  \le C_L\{\epsilon^2\|\delta\varphi\|_{k+1}
                      +\epsilon\|\delta Z\|_{k+2}\}.              \tag{5}
\]
For example variation of \(e^{2\varphi}\) multiplies an \(O(\epsilon^2)\) field in this estimate, and variation in \(P\) at fixed \({\cal D}_0\) costs \(O(\epsilon^2)\|\delta\varphi\|_{k+1}\). Thus there is no derivative loss in the metric coefficient here.

### Torsion and the conformal principal part

The conformal identity for a trace-free covariant two-tensor in dimension two gives
\[
 \operatorname{div}_g S_g B
       =\operatorname{div}_q S_q B+2(S_q B)(\nabla_q\varphi,\cdot).
\]
Also \(D=\operatorname{div}_q B+2B\varphi\). Write
\[
 \Pi B=\tfrac12(\operatorname{div}_q S_qB-d\operatorname{div}_q B)
       =P^\flat+\tfrac12(\Delta_q+1)Z^\flat
\]
with the rough Laplacian in the last expression. The identity uses that the axial meridional field is a round gradient and \(Z\) is divergence free. Put \(\mathcal K=(2-\mathcal L_B-D)^{-1}\) on one-forms. Since \(d(B\varphi)=\mathcal L_B(d\varphi)\), the **exact** solution of the second equation of (2) is
\[
  \eta=d\varphi-2\mathcal K d\varphi+r,\qquad
  r=\mathcal K\{\Pi B+(S_qB)(\nabla_q\varphi,\cdot)+D\,d\varphi\}.
                                                                  \tag{6}
\]
This treatment of the top term is needed. Estimating \(d(B\varphi)\) by ordinary products would instead lose an angular derivative at the top. The remaining source in (6) lies in \(H^{k+1}\) by (3)'s already proved meridional bound. Estimate (4) yields the third bound of (3).

To estimate the meridional and azimuthal terms separately, project invariant one-forms by the two eigenspaces of the reflection \(\phi\mapsto-\phi\). These are bounded projections in the stated Sobolev spaces. Transport by \(P\) preserves them. For invariant one-forms \(\alpha\), \(\mathcal L_Z\alpha\) is meridional, depends only on the azimuthal part of \(\alpha\), and has no differentiated \(\alpha\) in its expression. In polar coordinates it is \(\alpha(J)db\). The apparent division by a polar factor in extracting \(b\) need not be estimated: intrinsically,
\[
     \mathcal L_Z\alpha
        =d(\alpha(Z))+\iota_Zd\alpha .
\]
The first coordinate formula or the polar invariant decomposition shows the operation is pointwise in \(\alpha\). More explicitly in round orthonormal polar components
\(\mathcal L_Z\alpha=(S_q Z)(\alpha^\sharp_{\rm az},\cdot)\):
the only nonzero entries of \(S_q Z\) are the mixed ones \(\sin\theta\,\partial_\theta b\). Thus this identity extends at the poles and gives the requisite product estimates. The contribution of \(Z\) to \((S_qB)(\nabla\varphi,\cdot)\) is purely azimuthal, that of \(P\) purely meridional. Therefore
\[
  \|r_{\rm az}\|_{k+1}+\|\eta_{\rm az}\|_{k+1}\le C_L\epsilon,
        \qquad \|r_{\rm mer}\|_{k+1}\le C_L\epsilon^2 .
\]
For the latter assertion the contributions are \(P^\flat,\ S_qP\cdot d\varphi,\ Dd\varphi,\ \mathcal L_Z r_{\rm az}\), all \(O_L(\epsilon^2)\). In particular \(\|\operatorname{div}_q r\|_k\le C_L\epsilon^2\). At one lower order use the original equation for \(\eta_{\rm mer}\) itself. Its source is \(P^\flat+S_qP\cdot d\varphi-d(P\varphi)+\mathcal L_Z\eta_{\rm az}\). This proves \(\|\eta_{\rm mer}\|_k\le C_L\epsilon^2\), finishing the last line of (3). An important consequence is
\[
          \|C-2K_g\|_{k-1}\le C_L\epsilon^2.                      \tag{7}
\]
Indeed \(BC=PC\) and the third equation of (2) now has only \(O_L(\epsilon^2)\) terms apart from \(C,2K_g\). This assertion uses that the equation for the expansion has actually been solved.

Use \(K_g=e^{-2\varphi}(1-\Delta_q\varphi)\) and the two-dimensional divergence formula \(\operatorname{div}_g\eta=e^{-2\varphi}\operatorname{div}_q\eta\). Set
\[
 \begin{split}
   {\cal A}_{\varphi,Z}&=-2\Delta_q-2+2\operatorname{div}_q\mathcal K d,\\
   {\cal R}_{\varphi,Z,C}&=\tfrac12 e^{2\varphi}[(1-D+2\kappa)C-BC].
 \end{split}
\]
The third equation of (2) becomes, using (6),
\[
 {\cal A}_{\varphi,Z}\varphi
       =\operatorname{div}_q r+|\eta|_q^2+
                              {\cal R}_{\varphi,Z,C}-1-2\varphi .  \tag{8}
\]
The mean mode is **not** discarded. The operator \(-2\Delta_q-2\) has eigenvalue \(-2\) there, and the divergence term has zero mean. There is no \(\ell=1\) invariant scalar. On even mean-zero scalars use the norm \(\|d\varphi\|_{H^{k+1}}\), equivalent to \(\|\varphi\|_{H^{k+2}}\). By Hodge decomposition and the eigenvalues \(\lambda_\ell=\ell(\ell+1)\),
\[
 \left\|2d(-2\Delta_q-2)^{-1}\operatorname{div}_q
                 \right\|_{H^{k+1}\to H^{k+1}}
       \le\sup_{\ell\ge2}\frac{\lambda_\ell}{\lambda_\ell-1}
       =\frac65
\]
on invariant one-forms. The same estimate holds one order lower. By (4), \(6/[5(2-o(1))]<1\) bounds the full composition with \(\mathcal K\). The Neumann series therefore gives a uniform inverse of \({\cal A}_{\varphi,Z}\) from invariant \(H^k\) to invariant \(H^{k+2}\), and at one lower order. No small-operator estimate on \(\mathcal K-\mathrm{Id}/2\) is being used.

Evaluate the right side and the inverse in (8) at the old \(\varphi\), outputting a new \(\varphi\). Its high norm is bounded by
\[
 C_L\big(\epsilon^2+\|C-2\|_k+\epsilon^2\|C-2\|_{k+1}
                 +\|\varphi\|_{k+2}^2+\|\varphi\|_{k+2}\|C-2\|_k\big).
\]
This follows from the just proved \(r,\eta\) bounds, \(BC=PC\), and \(e^{2\varphi}-1-2\varphi=O(\varphi^2)\). Use a ball of twice the first three terms including their constant, then choose the input smallness to absorb the other terms. For completeness the map is a contraction in \(H^{k+1}\) distance on this closed high ball. For fixed \(Z,C\), (5) and the resolvent identity in (4) give
\[
 \begin{split}
 \|(\mathcal K-\widetilde{\mathcal K})F\|_k
       &\le C_L\epsilon^2\|\delta\varphi\|_{k+1}\|F\|_{k+1},\\
 \|\delta r\|_k&\le C_L\epsilon\|\delta\varphi\|_{k+1},\qquad
 \|\delta\eta\|_k\le C_L\|\delta\varphi\|_{k+1}.
 \end{split}
\]
In the second line use the formula for \(\Pi B\) with only zeroth order on the meridional part. Consequently the variation of the right side of (8) in \(H^{k-1}\) is bounded by
\(C_L(\epsilon+\eta_*+\sup\|\varphi\|_{k+2})\|\delta\varphi\|_{k+1}\).
The variation of the left operator applied to the other output has the same or smaller bound by the first line. Applying the lower inverse proves the contraction for small enough data. The limiting equation holds by continuity in this topology and weak compactness of the high ball. This proves (2)–(3), including local uniqueness for fixed \(Z,C\). The same comparisons with varying \(Z,C\) give continuity from \(H^{k+2}\times H^k\) on the input balls to one-lower spaces for all outputs. For example the new variation \(\Pi(Z-\widetilde Z)\) in (6) costs at most two derivatives, and \(B(C-\widetilde C)\) in (8) costs one derivative. Thus no derivative loss at the top has been silently propagated through the inverse.

### Admissibility of the resulting characteristic data

If \(Z=Z_*+o_\gamma(\epsilon)\) in \(H^{k+3}\) and \(\|\varphi\|_{k+2}=o(1)\), integrate (2) using \(\int BD=-\int D^2\) with metric volume. Put \(\mathcal A=\int_0^\pi a^2\sin\theta\,d\theta\). Then
\[
 \kappa=\epsilon^2\mathcal A/16+o_\gamma(\epsilon^2),\qquad
 D=\epsilon^2(a^2-\mathcal A/2)/2+o_\gamma(\epsilon^2).
\]
All remainders have the needed lower finite derivative margins. Indeed \(BD=PD=O(\epsilon^4)\), \(|S_gB|_g=|S_qB|_q\), and \(\int D\,dA_g=0\). The meridional field \(P\) has the same leading profile as in GC-017 (6), by integrating its weighted divergence starting at the pole. For the symmetric shape the equatorial zero is exact by oddness. The strict polar, transition and equatorial derivative estimates and the damping bound persist under sufficiently small *fixed* relative perturbations in these norms, after choosing \(\gamma\) for the required flow estimates. The same is true if a uniform small ball, rather than \(o_\gamma(1)\), is used, by decreasing its radius depending on \(\gamma\) and the strict margins.

Thus GC-017c (12)–(15), GC-028b–c and GC-018 give the actual auxiliary exterior, with its exact geometric terminal-zero prescription. The chart may be conformal with \(\varphi\ne0\), which does not change any of those estimates. At the fixed lower orders needed there the fields are small by (3). The \(H^{k+3}\) input ball is chosen to have much more reserve than this use. We are not asserting that the auxiliary input \(Z\) has the special exact coexact form of RSR Definition 4.4 before extraction of the true rays. At the fixed point it is the **projected raw SR equations in the vertex marking** that matter, and they will hold exactly.

## GC-027b. Measuring the cut by the emitted expansion

Work on the homogeneous null edge \(H\) of a matched cap in the geometric affine marking. Let \(r=-U\) be the original positive scale, \(D_{\rm in}=\partial_U+(B/r)\cdot\partial_\theta\) tangent to \(H\), and \(L\) the old transverse null normal of the round-label cuts, paired by \(g_{(4)}(D_{\rm in},L)=-2\). The original cuts have normalized metric \(g=e^{2\varphi}q\), normalized incoming form \(Y=-g+\mathcal L_Bg/2\), trace \(\mu=-2+D\), and outgoing expansion \(C/r\). Here and below \(g_{(4)}\) denotes the spacetime metric. The true emitted cone at scale \(\rho\) from the homothetic centre orbit meets \(H\) at \(r=\rho e^{\delta(\theta)}\). The function \(\delta\) is invariant under the prescribed group, independent of \(\rho\) by homothety, and small at least in \(C^2\) by the finite-order geodesic estimates through the front. Use the old angular labels on these new cuts. The normalized true expansion \(C'\) is evaluated in these labels, **not** in the initial directions before composing back.

To fix the affine scale, choose a symmetry-fixed geodesic centre parametrized in unit normalizations by \(p(\rho)\) at proper time \(-2\rho\), with the missing point corresponding to zero. Its future unit tangent is \(T\). Use a direction tetrad by homothetic transport with this time vector. The orbit is geodesic since its acceleration is invariant and orthogonal to \(T\), while the joint rotation and half-turn action on the spatial tangent has no fixed vector. On a ray with affine velocity \(L_{\rm mark}=T+\xi^i E_i\), parallelly continued, \(g_{(4)}(L_{\rm mark},\partial_\rho X)|_{\lambda,\xi}=2\). It has that value at the vertex and its derivative is zero by the affine geodesic equation and differentiation of the null condition. Thus the marked affine velocity is exactly the normalized outgoing null normal \(L'\) paired with the true incoming generator \(D'_{\rm in}\) satisfying \(D'_{\rm in}(-\rho)=1\). The \(\rho\) variation differs from \(-D'_{\rm in}\) on the cut only by tangents to the cone. If the centre chart is not initially parametrized by proper time, divide the homogeneous centre orbit by the constant correcting this normalization before this calculation.

Here is the exact transformation. Denote \(h=1+B\delta,\ j=e^\delta/h,\ k=d\delta/h\), using \(k\) as a one-form in this paragraph only. For \(E_A=\partial_{\theta^A}|_r\) the new tangent basis and normals are
\[
 \begin{split}
 E'_A&=M_A{}^B(E_B+t_BD_{\rm in}),\quad
       M_A{}^B=\delta_A{}^B+\partial_A\delta\, B^B,\quad t_A=-rk_A,\\
 D'_{\rm in}&=jD_{\rm in},\qquad
      L'=j^{-1}(L+2t^\sharp+|t|^2D_{\rm in}).
 \end{split}                                                       \tag{9}
\]
The musical operations on \(t\) use \(r^2g\) and the vector \(t^\sharp\) is in the span of the \(E_A\). In fact \(E'_A=E_A-r\partial_A\delta\,\partial_U\), and \(D_{\rm in}\rho=-e^{-\delta}h\). The remaining two identities are the orthogonality, null and pairing conditions. In terms of \(k\), with all contractions now using \(g\), the expansion is
\[
 \boxed{\displaystyle
 C'= e^{-2\delta}h\,\big[
 C-2\operatorname{div}_g k-4\eta\cdot k
   +(\mu-2-4\kappa)|k|^2-4Y(k^\sharp,k^\sharp)
                      +2\langle k,\mathcal L_Bk\rangle_g\big].}       \tag{10}
\]
In the last term \(k\) is a one-form under Lie derivative.

For verification write \(G=D_{\rm in}\), \(W_A=E_A+t_A G\) and \(L_1=jL'\). The trace can be taken in the \(W_A\) basis, which has metric \(r^2g\). In this basis the outgoing form is \(-j^{-1}g_{(4)}(L_1,\nabla_{W_A}W_B)\). Use
\[
 \nabla_{E_A}G=r^{-1}Y_A{}^B E_B+\eta_A G,\qquad
 \nabla_GG=-2\kappa G/r,\qquad
 [G,E_B]=-r^{-1}\partial_B B^C E_C .
\]
The first identity follows for instance by pairing with the old transverse normal in the power gauge. In \(g\)-normal coordinates at a fixed angle, the \(E_A,E_B\) term contributes the old form plus \(r|k|^2Y_{AB}\) after the sign reversal. The two terms with one \(t\) contribute
\(-2r(k_B Y_A{}^C k_C+k_A Y_B{}^C k_C)-2r(k_B\eta_A+k_A\eta_B)+2rk_A(\partial_B B^C) k_C\).
The term with two \(t\)'s is \(-4\kappa r k_Ak_B\). The differentiation of \(t_B\) gives
\[
 2W_A t_B=-2r\big(\partial_A k_B+k_Ak_B-k_A B^C\partial_C k_B\big).
\]
This uses \(G r=-1\) and the homogeneous extension \(t=-rk(\theta)\) on \(H\). Taking the trace, multiplying by \(\rho/j\), and using \(\rho/(rj)=e^{-2\delta}h\) proves (10). At \(B=\eta=\kappa=0,\ Y=-g\) it simplifies to \(C'=e^{-2\delta}(C-2\Delta_g\delta)\), as also follows directly on a flat null cone. In particular no unweighted bound on the old outgoing **shear** is required in (10).

For sufficiently small data,
\[
  \|C'-C+2(\Delta_q+2)\delta\|_{L^2(q)}
    \le C\big(\|\varphi\|_{C^2}+\|B\|_{C^1}
       +\|\eta\|_{C^0}+\|C-2\|_{C^0}
       +|\kappa|+\|\delta\|_{C^1}\big)\|\delta\|_{H^2(q)} .         \tag{11}
\]
Indeed \(h\) is close to one, \(k=d\delta/h\), and \(d h\) contains \(\nabla B\,d\delta+B\nabla^2\delta\); there is no third derivative. Each nonlinear term with a second derivative has a small coefficient. The remaining linear-in-\(\delta\) zeroth term of (10) is \(-4\delta\) up to the indicated errors. This proves (11) by products with bounded factors. The only kernel of \(\Delta_q+2\) consists of the first spherical harmonics. An invariant scalar is orthogonal to that space by axiality and the half-turn. The constant mode is invertible. Hence
\[
                   C'=C\quad\Longrightarrow\quad \delta=0         \tag{12}
\]
by the elliptic estimate on this subspace and absorption. Conversely \(\delta=0\) gives \(C'=C\) exactly. In particular (12) fixes the overall homothetic factor as well as the angular displacement. This is stronger than agreement of conformal classes or asymptotic expansions.

The same \(C'\) admits an alternative formula involving the true affine crossing distance and the integrated shear only. Use \(\rho=1\), marked rays, \(\theta_s\) for the outgoing expansion in the affine parameter \(s\), and \(\widehat\chi_s\) for the corresponding affine shear. Assume positivity of this expansion on the segment, as follows at low order by geodesic smallness and the regular vertex series. With \(s_H(\xi)\) the true affine length to the front, Raychaudhuri gives
\[
 C'(\Theta(\xi))=
       \frac{2}{s_H(\xi)+2\int_0^{s_H(\xi)}
                             |\widehat\chi_s|^2/\theta_s^2\,ds} .
                                                                  \tag{13}
\]
Here \(\Theta\) maps the initial marked directions to the old angular coordinates on \(H\). The identity uses \((1/\theta_s)'=1/2+|\widehat\chi_s|^2/\theta_s^2\) and \(1/\theta_s\to0\) at the vertex. The affine normalization in (9) is essential. The upper endpoint is approached from within the regular cap, and the integral is finite by the conormal estimates or the actual fixed-seed trace. This formula avoids differentiating the determinant Jacobian of \(\Theta\). For the fixed-point argument one needs \(C'\) in \(H^{k+1}\) **as a function of the old label** \(\theta\). Thus high estimates on (13) are best made in those labels from the outset. If instead the estimates are proved in \(\xi\), the reparametrization must be controlled at the corresponding order. No such extra order is needed in the twist inversion itself.

## GC-027c. Projected seed inverse in the true marking

Supply an equivariant orientation-preserving diffeomorphism \(\Theta\) from the marked ray labels to the old \(H\)-labels, with \(\Theta-\mathrm{Id}\) small in \(H^k\). Use the inherited orientation, and the same group action on both spheres. Gram–Schmidt or the positive square root of a metric at a symmetry-fixed centre in equivariant Cartesian coordinates can be used for this normalization. In particular the half-turn does not change the sign of the volume form. The old metric is \(g=e^{2\varphi}q\) with the bound already proved.

For invariant purely azimuthal \(Z\) define
\[
 A_g Z=\operatorname{curl}_g Z,\qquad
 B_g Z=\operatorname{curl}_g\operatorname{div}_g S_g Z .
\]
Both operators annihilate the meridional part when applied to \(P+Z\). In fact the \(g\)-dual of an invariant meridional field is an exact meridional one-form. The divergence of its deformation is also meridional by the reflection about a meridian, so the two curls vanish. The corresponding scalar formulas are
\[
 A_g Z=\operatorname{curl}_q Z+2*_q(d\varphi\wedge Z^\flat_q),\qquad
 B_g Z=e^{-2\varphi}\operatorname{curl}_q
              \big(\operatorname{div}_q S_q Z+2(S_q Z)(\nabla_q\varphi,\cdot)\big).
\]
The first formula uses the metric dual for the vector being curled. The second uses the curl of a one-form. Thus \(\|B_g-B_q\|_{H^{k+3}\to H^k}\lesssim\|\varphi\|_{k+2}\) and \(\|A_g-A_q\|_{H^{k+3}\to H^{k+1}}\lesssim\|\varphi\|_{k+2}\). In particular no unavailable \(H^{k+3}\) bound for the full meridional field or for \(\varphi\) is being used.

Let \(\mathcal V\) be the invariant coexact vectors of \(H^{k+3}\). These are precisely the invariant purely azimuthal fields: zero round divergence makes the meridional flux constant, hence zero by regularity at the poles. Let \(\mathcal E^k\) be the invariant scalars in \(H^k\), \(\mathcal E_l\) those of degree at most \(\ell_0\), and \(\mathcal E_l^0\) their mean-zero subspace. Solve for \(Z_{\rm new}\in\mathcal V\) and an **additional unknown low scalar** \(L\in\mathcal E_l\), including the mean:
\[
 \begin{split}
          B_g Z_{\rm new}-L\circ\Theta^{-1}&=T_h\circ\Theta^{-1},\\
       \Pi_{2\le\ell\le\ell_0}\big((A_g Z_{\rm new})\circ\Theta\big)&=T_l .
 \end{split}                                                       \tag{14}
\]
Adding this low scalar avoids the incorrect operator-norm estimate of a small reparametrization on an infinite dimensional \(H^k\) space.

At \((q,\mathrm{Id})\) the left operator from \(\mathcal V\times\mathcal E_l\) to \(\mathcal E^k\times\mathcal E_l^0\) is a bounded isomorphism. Indeed the low zero-mean part of \(A_q Z\) is specified by the second row, and the high part by \(B_q Z=(\Delta_q+2)\operatorname{curl}_q Z\) and the first row. Round Hodge inversion gives \(Z\), with the three-derivative gain on the high datum. Then \(L\) is given by the low part of the first row. This determines its mean too. No first harmonic occurs on the invariant scalar space. No compatibility condition on the unprojected round mean of the transformed high scalar has been imposed.

The two perturbations of this operator are bounded by
\[
                C_{k,\ell_0}\big(\|\varphi\|_{k+2}
                                   +\|\Theta-\mathrm{Id}\|_k\big).
\]
For the \(L\) term all input functions are in the same finite-dimensional smooth space. Composition with a small \(H^k\) diffeomorphism and its inverse has the indicated estimates on such a space by the chain rule, Sobolev multiplication and inverse differentiation. For the projected \(A\) row, even a \(C^1\) estimate on \(A_q Z\) and \(C^0\) displacement of \(\Theta\) suffice to bound the corresponding composition change in \(L^2\). The norms on the low-dimensional range are equivalent. These facts and the formula for \(B_g\) prove the operator bound. The change in \(T_h\circ\Theta^{-1}\) is bounded by \(C_{k,\gamma,\ell_0}\epsilon\|\Theta-\mathrm{Id}\|_k\) since the original target is fixed and smooth. The Neumann inverse of (14) therefore gives
\[
       \|Z_{\rm new}-Z_*\|_{k+3}
          \le C_{k,\gamma,\ell_0}\epsilon
                      \big(\|\varphi\|_{k+2}+\|\Theta-\mathrm{Id}\|_k\big).
                                                                  \tag{15}
\]
The same estimates at one lower order give continuity into \(H^{k+2}\) if the parameters converge in \(H^{k+1}\times H^{k-1}\) on the high balls. One can instead use compactness and distributional continuity plus uniqueness of (14) there.

The use of the *unprimed* \(g,B\) in (14) is intentional before the fixed point. If \(\delta=0\) the geometric tensorial data in the true vertex chart are \(\Theta^*g,\Theta^*B\) on the same cuts. Natural tensoriality gives their two scalar operators by composition with \(\Theta\), so (14) with \(Z_{\rm new}=Z\) gives (1) exactly. There is no pullback of the reference projection itself. If \(\delta\ne0\), an angular pullback alone would not give that identity. In particular taking the original round example \(Z=Z_*,\varphi=0\) by itself does not solve the problem.

## GC-027d. The low flat limit and its role in a compact construction

For a small fixed radius \(\delta_0>0\) let \(\|C-2\|_{k+1}\le\delta_0,\ \|Z-Z_*\|_{k+3}\le r_0\epsilon\), with the ball radii ordered as below. Consider an arbitrary sequence of such inputs as \(\epsilon\to0\), with the fixed cutoff. The low compactness of §a gives, after passage to a subsequence, \(\varphi\to\varphi_*\) in \(H^{k+1}\), \(C\to 2K_* \) in \(H^{k-1}\) with \(K_*=K_{e^{2\varphi_*}q}\), and convergence of \(B,P_0,\eta\) to zero in their lower spaces. These statements do **not** require \(\varphi_*=0\). This distinction allows a fixed small expansion ball. By (7) and the regular front identities the limiting incoming data in the reversed affine chart are
\[
 g_*=e^{2\varphi_*}q,\quad B_*=0,\quad Y_*=-g_*,\quad
 \eta_*=P_{0,*}=0,\qquad C_*=2K_*,
\]
where in this display \(B_*\) denotes the limiting full shift, distinct from the unscaled original twist profile. The last trace of (U1), \(W_2-\mathcal P,W_3,W_4\), vanishes by the Gauss, torsion-curl, Codazzi and Sachs identities. For example the real scalar is \(-K_*-C_*\mu_*/4=0\), and \(W_4\) uses only the derivative and square of the pure identity with the stated nonaffinity.

For comparison one can explicitly realize these traces in flat spacetime. In reversed time with Cartesian model metric \(-(dT)^2+|d\mathbf X|^2\), set \(l=(1,\omega)\), \(n=(1,-\omega)\), and identify \(d\varphi_*^{\sharp_q}\) with the spatial vector tangent to the unit sphere at \(\omega\). Take
\[
 (T,\mathbf X)=v e^{\varphi_*} l+
   u e^{-\varphi_*}\big(n+2(0,\nabla_q\varphi_*)
                                      +|\nabla_q\varphi_*|^2 l\big).
                                                                  \tag{16}
\]
Here \(u\ge0\) near the front. The \(u\) derivative \(N\) is null and affine, has pairing \(-2\) with the \(v\) derivative and is orthogonal to every angular tangent by direct substitution. In particular \(N=-2\nabla v\), \(u\) is the required affine depth, and the formula is uniformly close to the flat polar chart for \(0\le u/v\le0.2\). On \(u=0\) the generator \(L=e^{\varphi_*}l\) has \(\nabla_{E_A} L=E_A/v\) and is affine. Thus the front shear and torsion vanish. Gauss gives the transverse expansion \(-2K_*/v\) in reversed normalization. The flat curvature is zero, and the frame and remaining regular connection traces agree upon matching the cut screen orientation. In particular \(l_{Li}=0\), the screen connection is that of the cut, and its transported spin along the generator is fixed by the same \(v\)-dependent orientation convention if present. None of these claims requires the trace-free transverse form to vanish. Continue with the Cartesian metric itself in the regular timelike region, using the regular overlap of (16).

If the cap compactness and comparison hypotheses hold uniformly on this ball, the limiting cap must equal this flat one by GC-014b–c. Use any compact shell and the homogeneous extension as the required larger comparison region. In particular the symmetry-fixed centre is the Cartesian time axis, since both symmetries are realized by the fixed spatial rotations in (16). An event \(p(1)\) has Cartesian \(T=2\) in the proper-time normalization. Its physical outgoing rays meet the flat front at affine length one with expansion two. The same holds for every \(\varphi_*\). Convergence of the cap metric off the front and of the transverse ODEs with integrable conormal bounds shows convergence of the emitted rays, and of the optical data in (13) at the fixed low orders. For the latter one may start at the regular interior exit, use the Jacobi and metric coefficients in the equations at fixed \(u\), and integrate with the \(O(1+|u|^{-1/6})\) majorant for first derivatives and the integrable squared majorant for the shear integral. The fixed-\(u\) variation equations and the positive limiting Jacobian permit composing back with the low-order inverse angular map. This is the same low-order argument as UE-005 (M1)–(M2), applied to any such sequence of already existing caps. It gives \(C'\to2\) in a fixed low norm uniformly over the ball by contradiction and subsequences. It does not give a top norm by itself. In particular the argument is not an interchange of a weak high-order limit with a nonlinear optical energy.

## GC-027e. Precise fixed-point interfaces

The following are sufficient additional **positive cap inputs**. They are identified here so that the mapping argument can be checked independently of their proofs.

* For each pair in the displayed closed balls, the auxiliary problem in §a has an actual vacuum cap in the same marking, regular timelike core and conormal class of the comparison theorem. It is homogeneous, invariant under both symmetries, and gives the stated affine \(C^1\) match with the integrable second transverse derivatives and enough tangential orders for all the original uses of the junction. The proper-time symmetry-fixed orbit and actual transverse geodesics exist through the indicated compact crossing band with a positive optical expansion from the vertex. These low-order assertions need the large finite order chosen before \(k\), independently of any top estimates made by angular recovery.
* The inferred map from \(Z,C\) to the true \(C'\) in **old** \(H\)-labels and to the equivariant \(\Theta\) has finite bounds in \(H^{k+1}\) and \(H^k\), respectively. Require \(\|\Theta-\mathrm{Id}\|_k=o_{\delta_0\to0}(1)\) in the limsup as \(\epsilon\to0\). For a fixed small radius it suffices to bound this by any quantity making (15) a strict improvement. The sufficient high estimate for the expansion is
\[
 \limsup_{\epsilon\downarrow0}\ \sup_{\rm balls}
                  \|C'-2\|_{k+1}\ \le\ \delta_0\,o_{\delta_0\to0}(1).
                                                                  \tag{17}
\]
A strict \(<\delta_0\) is enough. The flat limit of §d handles compact low terms, but a bound for the remaining top derivatives is a genuine input. For instance one can have a uniform estimate by small-data terms plus \(\|C-2\|_k\) and a small multiple of the top input, combined with a lower-order estimate in which \(\|C-2\|_k\) is replaced by \(\|C-2\|_{k-1}\) and with a compact lower-order reduction independent of the top. Compactness of \(C'\) in a lower space alone cannot be substituted for (17), since \(C\) and \(C'\) are independent before closing the argument.
* For fixed \(\epsilon>0\), varying \(Z,C\) on the balls with convergence one order lower, assume the resulting caps have subsequences at fixed low order identified by the same limiting data and the positive-side uniqueness argument. In particular the old-label emitted \(C'\) and \(\Theta\) converge in at least a low \(C^0\) topology to their values for that input. This comparatively weak continuous dependence suffices. The high bounds and interpolation give convergence in \(H^k\times H^{k-1}\). The uniqueness used here concerns actual caps with equal front traces. It does not require uniqueness through a rough characteristic from a general vertex.

For the low identification in the last item one may use the compactness argument of §d at the fixed amplitude, replacing the limiting flat fields by (2), (6) and their geometric front expressions in (U1). The required common frame values depend on the cut metric, shift, screen orientation and the regular transports. One can always choose the cut orientation by the same positive square root relative to \(q\), rotating constantly along \(N\). The curvature traces \(W_3,W_4\) use the boundary torsion, shear, angular and homogeneous derivatives of these data, and \(W_2-\mathcal P\) uses the regular traces by Gauss and curl. These are continuous in the lower input orders by §a. Differences in another chosen regular azimuthal frame are handled by the same near-identity screen matrix in the comparison. No singular extreme is being prescribed in place of these quantities.

Fix \(k\) and \(\gamma\) first. Choose \(r_0>0\) sufficiently small for the relative flow and damping margins in §a, then \(\delta_0>0\) sufficiently small for those margins, the inverse and contraction estimates, and (15), (17). The normalized pair \((T_l,T_h)\) and its amplitude factor have already been fixed. Take every sufficiently small \(\epsilon=d_\gamma\epsilon_{\rm SR}>0\) after these choices. With \(\|Z-Z_*\|_{k+3}\le r_0\epsilon,\ \|C-2\|_{k+1}\le\delta_0\), the upper coefficient \(L\) of §a may be chosen once and for all. The set of these pairs, retaining the symmetry subspaces, is compact and convex in \(H^{k+2}\times H^k\). Compactness follows by Rellich and closedness there of each bounded high ball by weak compactness. Apply the map
\[
       (Z,C)\ \longmapsto\ (Z_{\rm new}, C')
\]
where first (2) is solved **with the old expansion and twist**. Make the actual cap with these data, use its \(\Theta\) and old \(\varphi\) in (14), and use its actual old-label true expansion in the second component. By (3), (15), (17) this maps the set to itself for all sufficiently small \(\epsilon\). It is continuous in the compact topology by the lower-order estimates and the input just specified. Schauder's fixed-point theorem supplies at least one pair. No convergence of consecutive iterates is needed. There is no silent dependence on any later exterior choice.

At a fixed point (11)–(12) give the actual identity \(r=\rho\) at the front. The emitted null direction is now the old transverse \(N\)-line in the reversed affine chart, with the same affine normalization by (9) and the choice of the centre orbit. Transverse ODE uniqueness in UE-005 (M2) identifies the true rays on the regular annulus and their continuation to the spatial collar. This agreement is exact for **every** cut in the available range by cap homogeneity. The map \(\Theta\) is independent of \(\rho\), and is extended constant along outgoing generators. It may be nontrivial. The spherical data in the true marked chart are \(\Theta^*g,\Theta^*B,P_0,C\circ\Theta\). The two projections of their curls in SR line 3309 are (1), with precisely the original \(d_\gamma\epsilon_{\rm SR}\) amplitude and with no \(\ell=1\) ambiguity. No asymptotic replacement of a seed error by zero has been used.

The required positive-side inputs are proved in UE-014, UE-016 and MS-7 in the order of MS-0. This gives existence for the specified seeds. It does not by itself prove uniqueness of the SR seed-to-interior problem or equality with an unspecified existential choice from that paper. A comparison with a separately specified representative requires the same actual marked interior and matching data, as always in MS-R4.

## GC-027f. The original auxiliary and physical sheets after inverse closure

If the preceding fixed point is obtained, the exterior used to construct its cap is retained. It is not solved again with a different cut. In unscaled coordinates the old auxiliary problem starts on \(u=-1\) and has the exact terminal-zero, \(W=1\) and geometric torsion and shear prescription of GC-024c. In the actual axial **raw** labels just obtained every field is pulled back by the fixed \(\Theta\), which commutes with the homogeneous constraints, terminal position and prescribed tensor equations. The true emitted physical cone is exactly \(u=-a_0^2\). The pre-truncation through \(r=v=48a_0^2\) and the interpolation overlap \(a_0/2\le v\le a_0\) are both available for \(a_0<1/100\) as in GC-024c. No claim that a post-truncation abstract theorem supplies them is needed.

Use the raw chart at the seam as the new round reference when imposing the shifted outgoing gauge. All old fields and frames differ from the model by a small amount at the required finite orders. The fixed angular transformation is included in passing from generator \(\xi\) to shifted labels. The vertex clock agrees with GC-024c, with the interior contribution more generally given by the actual normalized affine length to the front; the \(z/r_*\) exterior increment is unchanged. Choose the *whole* specified regular completion before any smoothing. One option is the global choice of GC-024d on the exact retained overlap, and another is any separately fixed regular §8 continuation satisfying the longer variant of UE-006. For a given continuation the corresponding clock and affine area density are forced by the shift/lapse ODEs and Raychaudhuri. The old and prescribed data agree in the whole marked sense of GC-024e. This is never an argument for replacing an independently specified outgoing profile by (F).

The raw lapse normalization \(P_0=\kappa/2\), \(W_0=1\) and the incoming \(r\)-weight have been retained, since the displacement vanished. At the geometric level all earlier MS inputs use the affine chart and normalized centre. If one also needs the original incoming optical parameter from the centre as in the SR interior theorem, it can be recovered by the second optical graph construction below. A statement that the full collections of artificial norms in SR Theorem 9.1 hold would require checking those additional norms, which are not part of the present inference.

## GC-027g. Original incoming optical coordinate, axis normalization and weak radial bounds

This section verifies the selected geometric interior estimates directly at an exact fixed point. Write \(d\) for a small bound on the necessary low regular, frame and conormal estimates of the cap and the regular core, plus \(\epsilon\); in §h we specify \(d\) before using the estimates. Assume these estimates at all the finite intermediate orders required here. Constants may depend on fixed orders and losses, never on the inverse of the small damping exponent at the front.

At a fixed point, the outgoing optical label is \(U=-v\) in the reversed affine chart, since the true rays have the fixed cut \(r=\rho\), the same transverse initial direction and the same marked affine velocity. Shift the angular labels everywhere on these rays to the true \(\xi\) by the fixed angular map \(\Theta\). This costs a finite order reserve; this map and inverse differ from the identity by \(O(d)\) at the low orders used here by the regular launch and the annular geodesic estimates. We give the incoming coordinate construction in the old angles first. Work in the homogeneous extension of the cap. Launch the opposite null family from the same centre orbit \(p(\sigma)\), now in the reversed time direction toward increasing \(v\). Call its optical label \(V=-\sigma\), so the two original labels agree at the axis.

On the compact regular portion use the scaled null exponential map. In the model the reversed emission at time \(2\sigma\) reaches \(v=6\sigma,\ u=\sigma\) with slope \(du/dv=0\), at \(|\mathbf X|/T=5/7<0.75\). Small scaled regular perturbations preserve this family of intersections and their nondegeneracy. A direct regular inverse argument uses \(Z=(\ell/\sigma)\xi\) for the reversed initial null velocities at affine length \(\ell\). At fixed homogeneous time \(T\) the scaled position \(\mathbf X/T\) equals \(Z/(2+|Z|)+O_{\rm Lip}(d)\) on any fixed compact \(|Z|\le 11/2\), after recentering on the orbit. This follows by the differentiated regular geodesic equations and homogeneity exactly as for the other direction. The smallest eigenvalue of the model derivative is \(2/(2+|Z|)^2\), uniformly positive there, and the image covers the ball of radius \(11/15\). The small perturbation covers the required overlap, is one-to-one by the Lipschitz difference estimate, and supplies the incoming label through the regular core. The near-identity angular atlas on the regular annular band matches by ordinary uniqueness. The true outgoing and incoming null gradients are distinct off the axis there by the regular model estimate.

For the rest apply the graph argument GC-026c (8)–(12) on the positive reversed side to the regular initial graph at \(v_i=6\sigma\):
\[
 u=F(v,\omega;\sigma),\quad F(6\sigma,\omega;\sigma)
                       =\sigma(1+O(d)),\qquad
 \partial_\sigma F|_{v=6\sigma}=1+O(d).
\]
The derivative is at fixed \(v\); the moving initial value subtracts \(6F_v=O(d)\). Here \(w=u/v\) starts near \(1/6\). Estimate (11) of GC-026 keeps the graph away from the centre, gives no finite caustic, and gives \(F\to0\) uniformly as \(\sigma\to0\) at fixed \(v\). The variational equation preserves \(\partial_\sigma F>0\). Consequently the incoming labels cover the rest of each fixed outgoing ray exactly once, by monotonicity and the matching regular overlap. They range from \(V=U\) on the axis to \(V=0\) at the front. In the chart \((U,V,\xi)\) one now has the standard double-null form with shift on \(\partial_U\); this follows from the two optical equations and the labels constant along the \(U\)-constant rays. The homothetic generator is \(U\partial_U+V\partial_V\), since the family is equivariant under dilation. In particular the product region is \(U<V<0\) as in SR Theorem 1.1. In these variables
\[
            m=\Omega^2=\partial_\sigma F,\qquad
                z=-u=\int_0^V\Omega^2(U,V',\xi)\,dV'.          \tag{18}
\]
Indeed \(g_{uv}=-2\) and \(u=F,\ v=-U,\ \sigma=-V\); the first equality follows by pairing the \(U,V\) derivatives, and integration gives the second. The single affine chart across the front is therefore the original one, with its prescribed first transverse jet.

Here are more details on the singular lapse. In the notation (9) of GC-026c let \(s=\log(v/(6\sigma))\), \(x=\sigma/v\), \(w=u/v\), so \(e^{-s}=6x\). In this paragraph the scaled frame coefficients are denoted \(A_f=va/u,\ B_f=vb,\ C_f=vc/u,\ D_f=vE\). Let \(B_0\) be the old homogeneous shift. On the front \(B_f=-B_0,\ A_f=2\kappa\), since \(L=-D_{\rm in}\) there, \(\nabla_L L=(2\kappa/v)L\), and \(Na=-h_L+2h_i c_i\). In particular the leading scalar logarithmic velocity **is constant**. From (10) there, and its conormal commutations using (G2)–(G3),
\[
        A_f-2\kappa,\ B_f+B_0=O(d w^{2/3})
\]
through the required fixed derivatives in \(\omega,w\partial_w\). To see this at higher logarithmic orders, differentiate \(N^2a\), \(Nb\) conormally before applying the integrated identities for \(Na-a/u,\ b-b|_H\). The bounds on \(Nh_L,Nh_i,n\) and their conormal derivatives have the same \(w^{-1/3}\) allowance. The homogeneous front values fix the remaining integration constants. All these estimates are independent of the exponential trace constants at \(w=0\).

Write \(\psi=\log(F/(6\sigma)),\ p=d_\omega\psi\) as in GC-026c. For every preassigned finite number of angular derivatives and arbitrarily small fixed \(\nu>0\), that argument improves the derivative estimate to
\[
          |\partial_\omega^{\ge1}\psi|\le C_\nu d\,e^{\nu s}      \tag{19}
\]
through the required orders. Here is a verification of the finite-order version. Commute the scalar equation (9) of GC-026c using the round covariant derivatives. In \(A_f-2\kappa\) and \(B_f+B_0\) every term has a factor \(d w^{2/3}\). The undamped term \(-B_f\cdot p\) from the front coefficient \(B_0\) has a first-order principal transport and otherwise only linear \(O(d)\) terms in the angular derivatives of \(\psi\). In the quadratic term every derivative of the composed coefficients is bounded by \(w\) times a finite polynomial in the derivatives of \(\psi\) with bounded coefficients. After the transport term is removed each differentiated summand has at least one small factor \(d\) or one derivative of \(\psi\). In the quadratic term there are at least two such factors from \(C_f-D_fp\). Thus for the sum \(R\) of the derivative norms through the chosen order along a characteristic one has
\[
        \dot R\le C d R+C d\,w^{2/3}(1+R)^m
                            +C w(d+R)^2(1+R)^m
\]
with some finite \(m\). Sphere curvature commutators are included by the same bounds. Bootstrap \(R\le M d e^{\nu' s}\) with \(0<\nu'<\min(\nu,1/(10m+40))\). Since \(w\lesssim e^{-s/2}\), both weighted terms are integrable with bounds \(C d+C_M d^2\) by expanding the powers. The linear Gronwall factor is \(e^{Cd s}\). Choose \(M\) large then \(d\) small for the improvement. This proves (19). Time derivatives are recovered by the equation and homogeneity, allowing an arbitrarily small redistribution of \(\nu\) among finitely many products.

Define \(q_1=\sigma\partial_\sigma\log F\) at fixed \(v,\omega\). In the variational argument use the logarithmic unknown \(\log F\) with an arbitrary **fixed** additive normalization independent of \(\sigma\); the Hamiltonian then depends on this unknown through \(F\) alone. Its derivative in that unknown is \(\mathscr H_\psi\) of GC-026c. If \(\mathcal D_s=\partial_s-\mathscr H_p\cdot\nabla\), then
\[
 \begin{split}
 \mathcal D_s[\log(F/\sigma)-2\kappa\log(v/\sigma)]
      &= A_f-2\kappa-w(|C_f|^2-|D_f p|^2),\\
 \mathcal D_s\log q_1&=\mathscr H_\psi .
 \end{split}
\]
Both sources are \(O(d e^{-s/2})\) with the needed finite angular derivatives after taking \(\nu\) in (19) smaller if necessary. This uses the sharper \(w\lesssim e^{-(1-Cd)s}\) in GC-026 (11). The initial values are \(O(d)\). The transport velocity differs from \(-B_0\) by a decaying \(O(d e^{-s/2})\) in those norms. These formulas give
\[
 \begin{split}
     & w\asymp x^{1-2\kappa},\qquad
        m= x^{-2\kappa}\exp(2h),\qquad |h|\le C d,\\
     & h=O_j(d x^{-\nu}),\qquad
          (x\partial_x+B_0)h=O_j(d x^{1/3}) .                   \tag{20}
 \end{split}
\]
Here \(O_j\) includes \(\omega,x\partial_x\) derivatives. For the second line commute the two damped-source transport equations; the time-independent velocity contributes \(O(d)\) linear coefficients. The difference between this transport and \(\partial_s-B_0\) is integrably small times an angular derivative controlled by (19) or its just obtained analogue. Finally \(m=F q_1/\sigma\). Thus the sign of the constant logarithmic lapse is \(-\kappa\log x\). The same last estimate with \(B\) the true interior shift follows by its increment bound below. No unweighted convergence of \(h\) and all its angular derivatives was used.

We record the endpoint estimates needed to use the scalar equations of GC-020. Work at \(U=-1\), set \(R=1+V=1-x\), and use \(b,l=\log\Omega,D_{\rm r},s_{\rm r},A_{\rm r},h_{\rm r}\) of GC-020 (2)–(3), where \(D_{\rm r}=2\Omega\underline\omega\) is not the divergence \(D\) of (2) of this note. For each fixed \(j\) and arbitrarily small positive \(a\), at sufficiently small \(d\),
\[
                 \|U_{\rm fields}\|_{j,a}\le C_{j,a}d           \tag{21}
\]
in the exact weighted rows of GC-020 (3). We give the steps since the interior here has not been constructed by the SR estimates.

Near the regular axis take a Fermi chart along the proper-time orbit. Its metric and first derivatives along the orbit are respectively flat and zero in deviation, with scaled high bounds by the regular core estimates. The transported tetrad of the homogeneous orbit can be taken parallel. In fact for the homothetic field \(K\), \(\nabla K-\mathrm{Id}\) on the orbit is skew and group invariant, hence zero (the boost and spatial rotation vectors both vanish by axial symmetry and half-turn). A homothetically scaled orthonormal tetrad therefore has zero derivative along the orbit. At unit scale the geodesics from the two axis points have model positions \((-2+\lambda,\lambda\xi)\) and \((-2x-\ell,\ell\zeta)\) in physical time, with errors \(O(d\lambda^3)\), \(O(d\ell^3)\) and correspondingly differentiated estimates. This follows by integration using \(\Gamma=O(d|\mathbf X|)\), with the variational equations or Taylor's formula. For \(R\) small, divide their intersection equations by \(R\) and solve for \(\lambda/R,\ell/R,\zeta\). The linearization at \((1,1,\xi)\) is invertible; the time equation determines the sum, the radial spatial equation the difference, and the angular equations determine \(\zeta\). The errors are \(O(dR^2)\) with the needed scaled derivatives. Hence in coordinate components \(\gamma=R^2(q+O(dR^2))\), \(\Omega=1+O(dR^2)\), \(b=O(dR)\). In the last estimate use \(g_{UA}=O(dR^3)\) and \(\gamma^{-1}=O(R^{-2})\). This gives (21) near the centre directly by the definitions. Fixed intermediate compact subintervals use regular geodesic estimates in either chart.

Near the front the old reversed chart has \(v=1\), \(u=F\). Its screen metric is unchanged under the angular dependence of \(F\) at fixed \(v\), since \(\partial_u\) spans the radical of a constant-\(v\) sheet. The affine expansion on this normalization is now \(C=-\operatorname{tr} n\), and its shear in the screen is minus the corresponding trace-free part of \(n\). This uses \(-N=\Omega^{-2}\partial_V\). Thus \(C-2/R=O_j(d)\), with the usual flat comparison: \(F-x=O_j(d x^{1-\nu})\) by (20), and before that substitution the flat radius is \(1-F\). Initially \(A_{\rm r}=O_j(d x^{-1/5})\) suffices by the \(w^{-1/6}\) estimate. For the metric use \(N\gamma\) to get \(\gamma-\gamma|_0=O_j(x^{4/5})\) with the deviation of the increment from flat \(O_j(d x^{4/5})\).

For the shift in the original physical convention,
\[
 b_{\rm true}^A=\gamma^{AB}(g_{vB}^{\rm rev}-2\partial_B F),
           \qquad
 \gamma^{AB}g_{vB}^{\rm rev}=-(b_{\rm rev}^A-2c_iE_i^A).
\]
Indeed the reversed generator orthogonal to the cuts of constant \(u,v\) is \(L-2c_i e_i+|c|^2N\). The combination \(b_{\rm rev}-2c_i E_i\) has bounded \(O_j(d)\) transverse derivative by (G2), since \(c_i=O(d w)\). More explicitly \(Nb_{\rm rev}=2h_i E_i,\ Nc_i=-h_i-n_{ij}c_j,\ NE_i=-n_{ij}E_j\). By (19)–(20) and \(N\gamma=O(1+d w^{-1/6})\) it follows that \(b_{\rm true}-B_0=O_j(d x^{1-\nu})\), \(b_{\rm true}'=O_j(d x^{-\nu})\), choosing smaller preliminary losses. The old one-form \(\zeta\) from GC-020 (2) and \(\eta,\bar\eta\) are therefore \(O_j(d x^{-\nu})\). Also \(D_{\rm r}=\kappa-(x\partial_x+b_{\rm true})h=\kappa+O_j(d x^{1/3})\).

To improve the preliminary transverse shear bound to any weak power, use the coordinate vacuum identity GC-017 (11) in this exact self-similar chart. In \(s=-\log x\) it is a first-order transport of \(H=\Omega^{-1}\widehat\chi\) with angular velocity of size \(O_j(d)\), linear coefficients \(O_j(d)\), and source \(O_j(d x^{-\nu})\). Indeed the preceding estimates give this bound for the torsion gradient and the angular deformation, and the term \(V m|H|^2\gamma\) is \(O_j(d^2 x^{1-2/5-\nu})\) even with the preliminary shear bound. Starting from the regular cut, ordinary Gronwall after angular differentiation gives \(H=O_j(d x^{-2\nu})\) with \(d\) sufficiently small after \(\nu\); time derivatives use the equation. Consequently \(\partial_V(\gamma-R^2q)=O_j(d x^{-3\nu})\) and the derivative of \(C-2/R\) obeys an arbitrarily small weak-power loss by outgoing Raychaudhuri. Finally the outgoing nonaffinity equation for \(D_{\rm r}\) uses Gauss, \(Y=-\gamma+\mathcal L_b\gamma/2+V m X\), \(\eta,\bar\eta\) and bounded smooth metric coefficients; its flat terms cancel and it yields the required \(O_j(d x^{-a})\) derivative by choosing \(\nu\) sufficiently small. This proves (21). Intermediate changes of variables in the conormal estimates are harmless: at fixed \(v\), \(x\partial_x=(xF_x/F)u\partial_u\) with bounded factor, and an angular derivative adds \((\partial_\theta\log F)u\partial_u\). The latter costs an arbitrarily small power by (19). When such a factor acts on flat values it multiplies their scaled normal derivative \(O(u)\), which supplies the stated increment gains. The preliminary \(-1/5\) allowance already includes these arbitrarily small losses applied to the original \(-1/6\) bound. Choose the finite reserve before fixing all preliminary powers.

## GC-027h. Quadratic conformal size and finite order choices

A useful consequence of the exact inverse is a lower-order quadratic estimate for the expansion and hence the conformal logarithm. It is independent of any quadratic assertion in the SR source. We spell out the scalar argument and its finite requirements. For a target angular order \(m_0\) let \(d\) bound the left side of (21) at \(j=m_0+10\), for sufficiently small fixed losses chosen after the orders. Assume also bounded \(H^{m_0+2}\) norms of the direction map and inverse, as supplied by the geodesic estimates. The required high initial amplitude result can be one of the two options below. Then
\[
         \|C-2\|_{H^{m_0}}\le C_{m_0}d^2 .                        \tag{22}
\]
The \(C\) in (22) is the unprimed boundary expansion of §a, which equals the expansion returned by the cap at a fixed point. This implication uses **neither** the curl projection data **nor** a perturbation theory with all derivatives.

Here is a proof with explicit derivative losses. Work in the true regular-axis angular chart of §g. In the following calculation let \(r=1+V,\ x=-V=1-r,\ g_{\rm cut}=r^2 k,\ k=q+h,\ l=\log\Omega,\ m=e^{2l}\), \(D=2\Omega\underline\omega=x l'-bl\), \(C_{\rm rad}=2/r+s,\ H=r^2 A,\ d_k=\operatorname{div}_k b,\ d_0=\operatorname{div}_q b,\ \delta_d=d_k-d_0=b\log(dA_k/dA_q)\). Here a prime denotes \(\partial_r\); \(H=\Omega^{-1}\widehat\chi\) uses coordinate covariant indices, and these local symbols do not denote the angular order \(k\), divergence \(D\) or near-front \(r\) of §a. Set \(z=-r^2m^{-1}k(b',\cdot)/4,\ \eta=z+d_\theta l,\ \bar\eta=-z+d_\theta l\). With all contractions in \(k\), introduce
\[
\begin{split}
 Q={}&x(\delta_d'+2\delta_d/r)+\delta_d+
       xm(A\cdot S_k b+b s)-|S_k b|^2/4-bd_k\\
    &\quad+x(m C_{\rm rad}-2/r)d_k-d_k^2/2-2D d_k,\\
 E={}&2(m^{-1}-1)D'+2sD+
       2(r^{-2}\operatorname{div}_k\eta-r^{-2}\Delta_q l+d_0'/4)
        +4r^{-2}\eta\cdot\bar\eta\\
    &\quad-\delta_d/r-sd_k/2-b s-A\cdot S_k b/2 .
\end{split}
\]
The vacuum equations and homothety give
\[
 -x(d_0'+2d_0/r)-d_0=4D+Q,\qquad
 d_0/r+d_0'/2=2r^{-2}(r^2D)'+2r^{-2}\Delta_q l+E .               \tag{23}
\]
For verification use \(\mu=-2+d_k-xmC_{\rm rad}\), \(\widehat Y/r^2=S_kb/2-xmA\) in coordinate components. The incoming Raychaudhuri equation is
\(\mu-x\mu'+b\mu+\mu^2/2+|\widehat Y/r^2|_k^2+2D\mu=0\).
The \(x^2m^2\) terms cancel by \(C_{\rm rad}'=-m(C_{\rm rad}^2/2+|A|_k^2)\); the lapse terms cancel by \(x m'=2m(D+bl)\). This yields the first equation. The incoming expansion transport with Gauss and the outgoing transport of \(D\) give
\[
 C_{\rm rad}d_k/2+b C_{\rm rad}+A\cdot S_k b/2
 =2m^{-1}D'+2C_{\rm rad}D+2r^{-2}\operatorname{div}_k\eta
                                      +4r^{-2}\eta\cdot\bar\eta.
\]
This is obtained by eliminating \(K\) between those equations using the same formulas for \(\mu,\widehat Y\) and outgoing Raychaudhuri. Substitute the definitions and move the \(d_0'\) term, giving (23). This verifies independently the two scalar identities used from GC-020 (5).

For some small \(0<b_*<1/10\), taking the initial power losses sufficiently small in (21), the following bounds hold in \(H^{m_0+2}(q)\):
\[
 \begin{split}
 \|Q\|&\lesssim d^2r^{-b_*},&
 \|Q'\|&\lesssim d^2r^{-1-b_*}x^{-b_*},\\
 \|E\|+\|rx E'\|&\lesssim d^2r^{-b_*}x^{-b_*},&
 \|b l\|_{H^{m_0+4}}&\lesssim d^2r^{1-b_*}x^{-b_*}.
 \end{split}                                                       \tag{24}
\]
Indeed the \(\eta\)-divergence parenthesis has no linear part, since \(\operatorname{div}_q(-r^2 q(b',\cdot)/4)=-r^2 d_0'/4\). Its numerator after putting over \(r^2\) has two factors of \(r\) up to the small losses: a \(k-q\) and a lapse or torsion derivative, or the deviation of \(m^{-1}k\) times \(r^2 b'\). Also \(z,d_\theta l=O(d r^{1-a}x^{-a})\) with arbitrarily small preliminary enlargement of \(a\), \(\delta_d=O(d^2 r^{1-2a})\), and \(x\partial_r\) acting on the explicitly \(x\)-weighted terms of \(Q\) is controlled by one conormal and one inverse radius. For the terms of \(Q\) without the explicit \(x\), ordinary \(\partial_r\) uses the \(D',b',h'\) rows of GC-020 (3). Integrate \(Q'\) from a regular cut for the asserted \(Q\) bound near \(x=0\). All products obey the angular Sobolev algebra estimates, with (20) used for \(m^{\pm1}\); the finite maximum of the power losses is absorbed in \(b_*\). At most two angular derivatives in \(Q,E\) and two more on \(bl\), and the one conormal derivative on the ordinary derivative rows, fit within \(j=m_0+10\).

Put \(X=r^2D\). Eliminating \(d_0\) and using \(l'=(D+bl)/x\) gives
\[
 \begin{split}
 r^2d_0/x&=-4(X'+X/x+\Delta_q l)-2r^2 E-r^2Q/x,\\
 X''+X'/x+\Delta_q X/(xr^2)
     &=-\tfrac12(r^2E)'-\frac{(r^2Q)'}{4x}-\frac{\Delta_q(bl)}x .
 \end{split}                                                       \tag{25}
\]
The mean is handled by integrating \((X_{\rm mean}/x)'=-r^2 E_{\rm mean}/(2x)-r^2Q_{\rm mean}/(4x^2)\) from zero, giving \(O(d^2r^{3-b_*})\) near zero and \(O(d^2)\) near one. The nonconstant harmonics have zero endpoint values at both ends, by the centre estimates and the **constant** \(D(1)=\kappa\). If \(\lambda_\ell=\ell(\ell+1)\ge2\), the operator on the left of (25) applied to \(W=r^{2-b_*}x^{1-b_*}\) is \(\le-c_{b_*}(r^{-2}+x^{-2})W\). Indeed its ratio to \(W\) is
\[
 \frac{\alpha(\alpha-1)-\lambda_\ell/x}{r^2}
       +\frac{\alpha(1-2\beta)}{rx}+\frac{\beta(\beta-2)}{x^2},
      \qquad \alpha=2-b_*,\quad\beta=1-b_*.
\]
The right side of (25) is \(O(d^2r^{1-b_*}x^{-1-b_*})\) in \(H^{m_0+2}\) by (24). Comparison at interior extrema therefore bounds each normalized nonconstant real spherical harmonic coefficient by \(C d^2(1+\lambda_\ell)^{-(m_0+2)/2} W\). Summing squares in \(H^{m_0}\) costs only \(\sum_\ell(2\ell+1)(1+\lambda_\ell)^{-2}<\infty\). Thus \(D=O(d^2r^{-b_*})\) in that norm. Integrating \(l'=(D+bl)/x\) from the axis, where \(l=0\), gives \(l=O(d^2r^{1-b_*}x^{-b_*})\). Finally
\[
       (r^2s)'=-4 l+2(1-m+2l)-2r(m-1)s
                           -r^2 m(s^2/2+|A|_k^2).
\]
All terms on the right are now \(O(d^2)\) in \(L^1_rH^{m_0}\), by (21) and the small-power estimates. This proves \(s(1)=O(d^2)\). Composing back by the bounded regular change of sphere direction proves (22).

### Two sufficient ways to supply the size bound in (21)

1. If the positive-side estimates and the emitted-cone estimates at lower orders give \(d=O_\gamma(\epsilon)\) for the frame bounds and regular core, directly apply (21)–(22). This includes the true chart orientation and the angular changes. Alternatively, if the expansion alone is already known \(O_\gamma(\epsilon)\) through the required intermediate finite orders, §a and the exterior estimates supply the same bound on the spatial data. Here use the exact consistency cancellation below. Reapply the finite-order MS-2 estimate starting with that improved size on the spatial data, identifying the positive limit by uniqueness. The regular core, frame and low geodesic bounds are then \(O_\gamma(\epsilon)\). This uses the quantitative strict improvements \(C e_*\) in UE-002, not the larger temporary bootstrap radius \(e_*^{3/4}\).
2. A rate-free option is useful when only compact low convergence is available. Fix \(m_0\) and choose a finite larger \(N\) so that the finite-order uses of GC-010, the MS-2 estimates and the regular core give (21) through \(m_0+10\) from low angular data through \(N\). In this reapplication the qualitative high-order construction has already been performed; no new \(N\)-order smallness of the highest initial approximations is needed. Choose \(k+1>2N-m_0\) **before** fixing \(\gamma\) and the amplitude. Put \(d_0=\epsilon+\|C-2\|_{H^N}\) at a fixed point. This tends to zero by compactness and the low flat limit of §d. The estimate in (3) also holds at lower orders \(N-1\) by the same argument (or uniqueness for the lower solve). The auxiliary corner and data through those lower orders have size \(O(d_0)\). Here \(Z=O_\gamma(\epsilon)\) and the potentially nonuniform value of \(H_0\) never enters the small-data constant. Using the lossless estimate below, the spatial data of the *same fixed* exterior have size \(O(d_0)\) in the required lower orders. The MS-2 and comparison reapplication at these finite orders again gives (21) with \(d=C d_0\). The inverse power of a fixed-seed damping exponent does not occur. Then, writing \(a=\|C-2\|_{H^{m_0}}\), (22) and interpolation give
\[
   a\le C\epsilon^2+C \delta_0^{2\alpha} a^{2(1-\alpha)},
      \qquad
      \alpha=\frac{N-m_0}{k+1-m_0}<1/2 .
\]
Since \(a=o(1)\), absorb the last term to obtain \(a=O(\epsilon^2)\). This option uses finite derivative budgeting, not an assertion that a fixed positive-amplitude solution has infinite angular regularity.

In either case §a gives \(\|\varphi\|_{H^{m_0+2}}=O_\gamma(\epsilon^2)\), using the bounded \(H^{m_0+1}\) expansion multiplied by \(\epsilon^2\). The corresponding lower meridional data are \(O_\gamma(\epsilon^2)\), and after the improved \(O_\gamma(\epsilon)\) bound for the spatial data and low geodesic estimate, \(\Theta-\mathrm{Id}=O_\gamma(\epsilon)\) in each needed lower order. In particular the raw \(g_0-q\) is \(O_\gamma(\epsilon)\), and (15) at those lower orders gives \(Z-Z_*=O_\gamma(\epsilon^2)\). These are estimates of the actual specified solutions, not a replacement of their exact projections by leading asymptotics.

### Consistency cancellation needed for the quantitative lower-order reapplication

For convenience here is the \(e=d\) sharpening of GC-010 used above, in its geometric normalizations. Do not confuse this \(d\) with the fixed radius of the expansion input ball. In the screen frame of GC-010 put \(J(Y,H)=(Y\cdot H,-Y\wedge H)/2\). The curvature leader in (7) there has the form \(R_*=R_c+J(\widehat Y_0,H_*)\) with \(R_c\) independent of \(\lambda\). Incoming Sachs and the frozen transport equation give
\[
 \mathcal D_0\widehat Y_0=-(1+\mu_0+4P_0)\widehat Y_0-F_0,\qquad
 \mathcal D_0 H_*=-(1+\mu_0/2-4P_0)H_*+F_{\rm src}.
\]
In this paragraph \(P_0=\kappa/2\) and \(F_{\rm src}\) is independent of \(\lambda\). The screen derivative is metric and preserves its area form, so the terms involving \(H_*\) in \(D_{B_0}R_*\) are exactly
\[
   -(2+3\mu_0/2)J(\widehat Y_0,H_*)-J(F_0,H_*).
\]
They are precisely the \(H_*\)-dependent terms of the frozen incoming Bianchi equation: the last pair is \((-H_*\cdot F_0,-H_*\wedge F_0)/2\) by antisymmetry of the wedge. Compare RSR lines 556, 570 and 572. Every remaining term is independent of \(\lambda\). The first consistency difference in GC-010 (14) is therefore constant in \(\lambda\), and vanishes because that same estimate gives a strictly positive power of \(\lambda\). The \(Q_0\) consistency difference already vanishes. All other forcing terms in (18) there are bounded by \(C d\) times the indicated powers: each Bianchi leader is a curvature component carrying its small \(d\) after removal of the indicated power, or a source times an already subtracted difference. The initial curvature bound (13) has the same \(d\). Thus the proof through (19)–(25) uses \(e=d\) without changing the powers or any integration. The fixed regular wedge has size \(O_{a_0}(d)\) by the regular estimate. It is a sharpening at the **same fixed order**, not a differentiated-in-amplitude estimate.

## GC-027i. Second prescription, the literal conformal RSR four-tuple

This is a second application of the same construction, keeping the preceding raw prescribed-seed result separate. The initial cutoff, plateau and derivative choices are the same. In the unprimed conformal chart impose
\[
                    Z=Z_*=\epsilon\beta J
\]
**exactly**, and take just the invariant \(H^{k+1}\) ball for \(C-2\). For each input \(C\) solve the boundary system of §a, use its actual auxiliary exterior and cap, and return \(C'\) in the old labels. The expansion estimate (17) is needed only on this subfamily, which lies in the original ball including its symmetry and regularity requirements. Its low continuity follows by the identical argument. Thus \(C\mapsto C'\) is a continuous self-map on the compact convex set in \(H^k\). One application of Schauder supplies \(C=C'\). Equations (9)–(12) give \(\delta=0\) exactly, including the constant mode. Neither (14) nor any update of the twist is used here.

The proof of (22), including either size option, is independent of the projection equations in §c. Hence for every required lower finite order \(m_0\) one has
\[
 \|C-2\|_{H^{m_0}}
   +\|\varphi\|_{H^{m_0+2}}+\|P\|_{H^{m_0+2}}
         +\|D\|_{H^{m_0+1}}+|\kappa|
       \le C_{m_0,\gamma}\epsilon^2.                            \tag{26}
\]
In fact \(\kappa=\epsilon^2\mathcal A/16+O_\gamma(\epsilon^4)>0\): the exact integrated equation is \(4\kappa{\rm Area}_g=\int(|S_q B|_q^2/4-D^2/2)dA_g\), and the meridional and azimuthal parts of \(S_qB\) are orthogonal. Also \(D=\tfrac12\epsilon^2(a^2-\mathcal A/2)+O_\gamma(\epsilon^4)\) through the required lower orders. Here one uses the exact \(Z_*\), the small meridional coefficient and \(BD=PD\).

The meridional \(P\) is a round gradient, as a regular invariant one-form without azimuthal component is closed and \(H^1_{\rm dR}(\mathbb S^2)=0\). Let \(P=\nabla_q f\), with zero mean \(f\). Round elliptic inversion gives \(\|f\|_{H^{m_0+3}}\lesssim\epsilon^2\). The metric is \(g=e^{2\varphi}q\), \(\log W_0=0\). All three functions are exactly axial. With \(m_0\) above the desired \(N_0\), these estimates imply both smallness inequalities at RSR lines 1550–56, after decreasing \(\epsilon\) at the fixed \(\gamma,\delta_{\rm RSR}\). Both Lie derivative bounds have identically zero left side. The first equation in (2) is exactly the constraint at RSR line 1513 for \(W_0=1\). At lines 1518–31 the divergence-free seed is the smooth prescribed field with additive constant zero and smooth error identically zero, so the high-power \(M_0,M_1\) requirements hold for any specified finite values. The smallness \(\epsilon^{\delta_{\rm RSR}/500}\gamma^{-200}\ll1\) is achieved in the same parameter order. This proves the literal **normalized tuple** condition without the nonconformal relaxation of GC-024b, the additional SR compatibility propositions, or any motion of the physical cuts at the fixed point.

In this second prescription the original regular axes have their own genuine direction map \(\Theta\) to the conformal chart. In the actual regular-axis directions set \(\widetilde g=\Theta^*g,\ \widetilde B=\Theta^*B\). The induced literal SR scalar inputs are
\[
 \begin{split}
  T_{\rm low}^{\rm ind}
     &=\epsilon_{\rm SR}^{-1}\Pi_{1\le\ell\le\ell_0}
                      \operatorname{curl}_{\widetilde g}\widetilde B,\\
  T_{\rm high}^{\rm ind}
     &=\epsilon_{\rm SR}^{-1}\Pi_{\ell>\ell_0}
         \operatorname{curl}_{\widetilde g}
                  \operatorname{div}_{\widetilde g}S_{\widetilde g}\widetilde B .
 \end{split}                                                       \tag{27}
\]
They are admissible finite Sobolev seeds. SR lines 2972–78 allow arbitrary functions subject to the two spectral supports and the \(H^{N_1-3}(q)\) estimate. They do not require smoothness at all orders. Pick the desired \(N_1\) first and take \(k\) sufficiently above it. Naturality gives the unprojected expressions \((A_g Z_*)\circ\Theta,\ (B_g Z_*)\circ\Theta\) of §c. For \(N_1-3\le k\) the formulas there, Sobolev composition in the controlled near-identity directions, and the input bounds give norms bounded by \(C_{N_1,\gamma}\epsilon\). Divide by \(\epsilon_{\rm SR}=\epsilon/d_\gamma\) and choose \(d_\gamma\) initially small enough. The \(\ell=1\) projection is zero by the half-turn symmetry, so the distinction between SR lines 2978 and 3309 is immaterial. If working at the lower quantitative orders of (26) and \(\Theta-\mathrm{Id}=O_\gamma(\epsilon)\), the unscaled projected expressions of (27) differ from (1) by \(O_\gamma(\epsilon^2)\) in the corresponding Sobolev norms. This last estimate does not give equality. These induced seeds may depend on the particular solution and amplitude. They are legitimate boundary data of the constructed geometric self-similar solution. No uniqueness of an externally chosen SR witness is inferred.

For the entire cone one uses §f unchanged, taking the unprimed sphere as the conformal RSR chart, with \(F=\Theta^{-1}\) from that chart to the vertex marking. The geometric auxiliary outgoing problem already satisfies the corrected terminal and homogeneous prescription in that chart. Its actual solution is retained through the full §8 overlap, then the chosen raw profile, e.g. GC-024d, is fixed and the shifted lapse and angular clocks are integrated. The near-flat quantitative estimates needed **on this regular compact interval** are \(O_\gamma(\epsilon)\) at fixed finite order by (26), the preceding lossless consistency cancellation and the regular wedge estimates. Thus the explicit full controlled §8 continuation and the comparison of all marked affine data in GC-024c–e apply. In particular the \(\epsilon^{2-2\delta_{\rm RSR}}\) positive angular derivative hypotheses are obtained with the actual source amplitude. The corrected vacuum coefficients are still needed. This construction does not remedy the incompatible simultaneous arXiv coefficient requirements ruled out in GC-028b.

The two statements are therefore logically separate. Sections a–h prescribe the exact projected pair (1) in the original vertex directions, and prove it there by (14) and (12). This section prescribes the exact smooth azimuthal component in the conformal chart and proves the literal normalized RSR four-tuple there; its vertex inputs are (27). No claim that the two resulting pairs or spacetimes coincide is made.


## GC-027j. Finite-order inventory

There are two different high regularity uses. The fixed angular problem here has highest unknowns \(Z\in H^{k+3}\) and \(C\in H^{k+1}\), producing \(\varphi,P\in H^{k+2}\), \(\eta\in H^{k+1}\), the regular \(h_i\) trace through \(H^{k+1}\), and the subtracted \(W_2\) trace through \(H^k\). This is exactly the number of angular orders in MS-7a. Its use of high angular estimates on the positive side is separate from the low-order existence proof for the whole exterior wedge. In particular one must **not** now require \(k\) ordinary conormal derivatives from the rough exterior existence argument. Nor is a bounded angular norm uniform in amplitude on the boundary transverse shear required.

For the fixed raw problem the **prescribed** inputs themselves are only the two smooth functions (1). The inverse (14) uses them in \(H^k\), and may take one more order when estimating their composition error by a Lipschitz bound. There is no unknown \(C^\infty\) input. With the given cutoff all orders of the normalized profiles through this one are available, and all constants may depend on the fixed cutoff. For admissibility at a specified SR projected order also allow \(H^{N_1-3}\), just as in §i. No artificial SR hierarchy of lapse, radial or curvature norms is a premise of this geometric construction.

Here is one specification with reserve, conditional only on the explicitly named estimates at these finite orders.

* Fix in advance any finite numerical \(N_1\) for the spectral interpretation. In the second prescription fix the desired \(N_0\) of RSR line 1550 and the two much larger integers there. For any extra quantitative use of §h fix its output angular order \(m_0\ge N_0+10\). The raw projected identities alone do not require (22). The choice \(m_0=300\) is more than sufficient for the \(C^{87},C^{86}\) compact marked data use alone. The estimates of the regular wedge feeding that application concern mixed derivatives, with the separate reserve below.
* For the MS annulus, cap, and final approximation use the adopted order \(300\) and any larger fixed order needed to supply (21) through \(m_0+10\) in the lower-order quantitative application. The choice \(h=\max(300,10(m_0+100))\) leaves room for that application of (21) from the conormal estimates through \(h/2\), with a finite number of frame variations, coordinate changes and Sobolev embeddings. Take the GC-018 ordinary output \(J\ge2h\), \(M=8(J+100)\), \(s_*=100(M+J+100)\), and \(J_*=4s_*+500\) for the frozen flow in GC-017c. The basic \(h=300,\ J=600\) instance has \(M=5600,\ s_*=630000,\ 2s_*+100=1260100,\ J_*=2520500\). Increasing these integers before the amplitude is harmless. The last number provides both the indicated \(2s_*+100\) data orders and the fixed losses from logarithmic differentiations. This is qualitative fixed-seed regularity in the high orders.
* For the direct \(O(\epsilon)\) argument at §h option 1 choose \(k\) at least \(\max(2J_*+500,N_1+500)\) and increase it if needed for the low-order use of MS-7e. For option 2, a convenient deliberately generous choice is \(N=2J_*+500,\ k\ge\max(4N,N_1+500)\), so interposition of the \(N\)-order estimate costs exponent less than \(1/2\). Only the lower-order calculations of GC-010 and the regular wedge and cap use that enlarged \(N\), not a second rough existence step. All uses of differentiable angular changes, including the raw shift change and its inverse at order \(87\), lie below this reserve. Neither the finite number \(M_0\) nor \(M_1\) causes a derivative loss on a perturbation of the prescribed coexact part in §i, since that perturbation is identically zero.
* Finally select the shape width \(\gamma\) small for the stated finite frozen flow orders, the fixed margins and \(0<a_0<1/100\), a sufficiently small multiplier \(d_\gamma\) for the prescribed normalized Sobolev bounds, then the ball radii and the amplitude. The small amplitude tests include the hierarchy at RSR lines 1499–1503 when that interpretation is wanted. These are all prior to the repair parameter. A fixed application does not give a bound through all possible later choices of \(N_0,N_1\).

The regular overlap in §g only uses \(|\mathbf X|/T\le11/15\) from the centre. The forward emitted-cone starting cut of MS-7 is at \((1-.14)/(1+.14)<.755\), also inside the actual \(.76\) regular margin from \(.87/1.13\). It does not require a \(.80\) regular homogeneous chart.


## GC-027k. The individual SR estimates on the constructed interior

At either fixed point the metric in the actual regular-axis labels satisfies **all the displayed individual hypotheses of GC-023** for its own projected inputs. This is a check on the completed construction. It is never used to construct its cap or to prove the fixed point.

Choose the auxiliary orders through \(J_*\) in §j with option 1 of §h. Let \(K_*\) exceed the required characteristic and downstream orders. Take \(N_1,N_2,\check p,\check\delta\) as in GC-023, with \(N_2=\lfloor3N_1/4\rfloor\ge4(K_*+20)\) and \(0<\check\delta<1/4\). Increase only the stationary and inverse order to \(k\ge100(N_1+J_*+100)\). For instance, put \(Q=N_2+40\) and take \(j=4Q+40,\ i=j-3\) in MS-7e. For \(Q\) angular and \(Q\) logarithmic orders in the affine chart, the two angular orders spent per logarithmic step, the initial radial step and embeddings cost at most \(3Q+6\). This covers the composed derivatives below, where each of at most \(N_2\) angular substitutions can use a logarithmic derivative and only a fixed number of further derivatives are needed. The high angular estimates are on the actual cap. Neither the number of derivatives of a filling nor the orders through \(J_*\) have to be increased again. All these choices precede the shape and amplitude. Both input sizes \(E\) of GC-023 are comparable to \(\epsilon\) with fixed constants. Indeed the \(\ell=2\) coexact vector \(-\cos\theta\,\partial_\phi\) pairs strictly positively with \(B_*\), since their scalar coefficients have the same sign on each half. Curl detects this component by integration against the corresponding scalar harmonic. It lies in the low projection. In the second family the actual shift in the regular-axis labels is \(\epsilon B_*+O_\gamma(\epsilon^2)\), with metric \(q+O_\gamma(\epsilon)\) there, by §i and MS-7e. This gives the same lower bound. The upper bound follows at the chosen orders from (1) and (27).

Use \(U=-1,\ x=-V,\ R=1-x,\ s=-\log x,\ T=x\partial_x=-\partial_s\). Write \(g,B,l\) for the cut metric, actual shift and log lapse as in GC-023, and \(D_{\rm r}=(-T-B)l\). In particular \(B\) here is a field in the interior, with trace \(B_0\). The \(O_\gamma(\epsilon)\) bound on the low geometry in MS-7e permits (19)–(21) with that size. Work in the vertex angles, using the fixed change from §g. For the round mean \(\Pi_0\) put
\[
        t(s)=\int_0^s\Pi_0 D_{\rm r}(z)\,dz,\qquad h=l-t .
\]
Then \(t_s=\Pi_0 D_{\rm r}\), \(h_s-Bh=(1-\Pi_0)D_{\rm r}\) and both vanish at \(s=0\), as required at SR 1128, 3092–95. Near \(R=0\) the Fermi expansions in §g give
\[
 \partial_V^j l=O_\gamma(\epsilon R^{2-j}),\quad
 \partial_V^j B=O_\gamma(\epsilon R^{1-j}),\quad
 \partial_V^j(g-R^2q)=O_\gamma(\epsilon R^{4-j})\qquad(j=0,1).
\]
In particular \(D_{\rm r}=O_\gamma(\epsilon R)\) and \(t,h=O_\gamma(\epsilon R^2)\). These estimates, with the available angular derivatives, imply the required axis estimates. The remaining compact subintervals use the regular geodesic estimates, including an open neighborhood of \(x=1/2\).

On \(0<x\le1/2\), through \(N_2-3\) angular orders, §g gives
\[
 \begin{split}
 D_{\rm r}-\kappa&=O_\gamma(\epsilon x^{1/3}),\qquad
 g-R^2q,\ B=O_\gamma(\epsilon),\\
 \partial_V(g-R^2q),\ \partial_V B
     &=O_{\gamma,\nu}(\epsilon x^{-3\nu})
 \end{split}
\]
for fixed \(0<3\nu<\min(\check p,1/10)\) on decreasing the amplitude. Choose the preliminary losses in (19)–(20) small enough for their sum in the composite products to fit this choice. For the lapse factor use \(x^{-2\kappa}-1\le2\kappa|\log x|x^{-2\kappa}\lesssim_\nu\epsilon^2 x^{-\nu}\). In (20) the remainder is \(l+\kappa\log x\), which need not equal \(h\). Thus both radial derivative bounds in GC-023 hold. Integration gives \(t-\kappa s=O_\gamma(\epsilon)\), also with one \(s\) derivative. Transport gives \(\|h\|_\infty\lesssim_\gamma\epsilon\). To obtain the particular **amplitude-dependent** angular weight of GC-023, commute up to \(j=N_2-4\) round derivatives in \(h_s-Bh=G=(1-\Pi_0)D_{\rm r}\). The commutator terms, including round curvature, are bounded by \(C_{j,\gamma}\epsilon\|h\|_{C^j}\), since the differentiated drift uses at most \(j\) angular derivatives of \(B\). In parallel frames along the characteristics the differentiated source is bounded by \(C_{j,\gamma}\epsilon e^{-s/3}\). Thus
\[
 \|h\|_{C^j}+\|Th\|_{C^{j-1}}
    \le C_{j,\gamma}\epsilon\exp(C_{j,\gamma}\epsilon s).
\]
Here \(C_{j,\gamma}\epsilon<\epsilon_{\rm SR}^{9/10}\) for small enough amplitude. The combined derivative \((-T-B)h\) is \(O_\gamma(\epsilon x^{1/3})\), which gives the \(x^{1/4}\) bound. Even the separate pointwise estimates for \(Th,Bh\) follow. Commute \(\partial_s\) once to get
\[
      (\partial_s-B)h_s=G_s+(\partial_sB)h.
\]
The right hand side is integrable with integral \(O_\gamma(\epsilon)\) in supremum norm by the differentiated bound for \(D_{\rm r}-\kappa\) in §g, \(\partial_s B=O_{\gamma,\nu}(\epsilon x^{1-3\nu})\), and the preceding estimate for \(dh\). Hence \(h_s\), and then \(Bh\), are uniformly \(O_\gamma(\epsilon)\).

The symmetry, projections, single constant \(\kappa\) and classical equations across the intermediate cut were established in §§e–i. Consequently the direct normalized metrics are in the stated individual class. This conclusion concerns the selected bounds and true direction marking. It requires neither all the other iteration norms of SR nor identification with an unspecified solution of that paper. \(\square\)
