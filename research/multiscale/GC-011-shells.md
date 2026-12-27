# GC-011. Past annuli of the unperturbed singular solution

Status. Two-sided shell estimates at arbitrary prescribed finite order for the *reference* solution. Dependencies are GC-010, SR arXiv:2204.09891 Lemma 16.1, its self-similar identities and the compatible boundary identification. For the raw family use GC-017 §§a–d and GC-018 in place of SR §18. The conclusion deliberately separates these estimates from a comparison between different solutions. In particular it does not imply convergence of regularizations or uniqueness through a rough light cone.

## GC-011a. Claim

Use the notation \(r=-u_{\rm old},\ \lambda=v_{\rm old}/r,\ m_0=\Omega^2\) on each side of the past light cone, so \(\lambda>0\) in the exterior and \(\lambda<0\) in the interior. In what follows \(m_0\) means the original lapse squared, not a boundary value or the complex screen vector \(m\). Time is reversed. There is a common affine null coordinate system
\[
 v=r,\quad I(\tau,\lambda,\theta)=\int_0^\lambda m_0(\tau,x,\theta)\,dx,
 \quad u=-r I,\quad w=|u|/v=|I|,\quad N=-2\nabla v=\partial_u.
                                                               \tag{1}
\]
It uses the same angle labels as GC-010. These coordinates agree with the lapse-renormalized coordinates in SR §18 after the sign changes. Work on any shell \(1\le v/v_*\le2\), measured in shell units, with \(-1/3\le u/v\le1/3\). Here \(2v_*\) must be within the original exterior range through the slice \(\lambda=1\). One may reach further out on the exterior side to that slice or a fixed relative smooth collar thereof. In statements below \(O_k\) denotes bounds for all words through order \(k\) in \((v\partial_v|_{u},u\partial_u,\partial_\theta|_{u,v})\) on the two punctured halves separately, using fixed nested angular charts. The size \(e\) may be a small positive power of the original RSR parameter. All constants are independent of the shell and the distance from the front. Choose a sufficient reserve in GC-010 and SR in terms of \(k\).

Choose a real screen frame \(e_i\) orthonormal on \(u=0\) and the conjugate null \(L\) tangent to the front there, then parallel along \(N\). The orientation is specified below. Set
\[
  L=\partial_v+b^A\partial_A+a\partial_u,\qquad
  e_i=E_i^A\partial_A+c_i\partial_u.
\]
With the model flat polar frame at radius \(v-u\), the following bounds hold in shell units.
* \(b,\ a/u,\ E-E^\circ,\ c/u\) are \(O_k(e)\). The metric volume density is within \(O(e)\) of the flat density.
* All frame connection coefficients minus their model values are \(O_k(e)\) except for the trace-free part of \(n_{ij}=g(\nabla_{e_i}N,e_j)\) and the same coefficients with indices interchanged by metric compatibility. Its trace-free part is \(O_k(e w^{-.04})\), while its trace minus the model trace is \(O_k(e)\). The screen part of \(\nabla_L L\) is \(O_k(e w^{.90})\).
* With the Weyl components \(W_h\) of MS-2-current.md, ordered from the singular \(R_{mNmN}\) end to the regular \(R_{\bar m L\bar m L}\) end,
\[
 |W_0|=O_k(e w^{-1-.04}),\qquad
 |W_1|+|W_2|=O_k(e w^{-.04}),\qquad
 |W_3|+|W_4|=O_k(e).                                      \tag{2}
\]
The last two have common tangential traces across \(u=0\) of size \(O_k(e)\). The small \(f,z\) of the tilted outer comparison in MS-2-geometry.md are given explicitly below. The trace variable \(H\) there is \(O_k(e)\) at \(u=0\).

It follows that the reference solution obeys the norms (7)–(10) of MS-2-energy.md and the extra angular and trace bounds of MS-2-geometry.md. For (7), the worst \(W_0\) square has exponent \(4/3-2-.08>-1\), and for the regular components the worst weighted square has exponent \(-1/2-.08>-1\). For (8)–(9) use \(1/6>.04\) and \(.90>3/4\). For (10) take one additional conormal order in the above estimates. Each derivative of \(C_{\bar m}B_m\) costs \(O(e^2 w^{-.04})\), square integrable. The trace of \(n\) and all \(l_{ij}=g(\nabla_{e_i}L,e_j)\) have their extra angular derivative estimates by the same bounds at one higher order. A common angular orientation can be chosen by the fixed \(q\) isometry in GC-010. Trace and norm assertions at the front are understood as stated limits or weighted almost-everywhere estimates. No unweighted \(L^2\) of \(W_0\) or small supremum of the incoming shear is inferred.

## GC-011b. Interior estimates in the original gauge

Here all geometric quantities \(X,Y,\eta,\bar\eta,P,B,U,\mathfrak a,\mathfrak c,A,p,R,Q,F\) have the meanings of GC-010 in the original, unreflected foliation and frame. In particular \(B=rb_{\rm old}\). The discussion below separates the interior lapse from the exterior \(W\). On the interior, exact self-similarity makes the normalized fields independent of \(\tau\) at fixed \(\lambda\), and \(D=T=\lambda\partial_\lambda\) on them. Use \(-1/2\le\lambda<0\). It suffices to work first at \(r=1\).

For the required finite number of original conormal and angular derivatives we use an arbitrarily small power loss in this subsection. The notation \(O_{\rm sm}(e x^{a-})\), \(x=|\lambda|\), means that one can use \(C_\delta e x^{a-\delta}\) for any *preassigned* \(\delta>0\) by taking the SR regularity parameters sufficiently large, the allowed weight \(\check p\) sufficiently small in terms of them, and then \(\epsilon\) sufficiently small. This is a finite-order choice, not simultaneous uniformity over all derivative orders or over \(\delta\). Finite sums, products and integrations of powers strictly above \(-1\) respect this convention by subdividing the loss in advance. See SR source lines 570–574 for the parameter ordering. We take enough derivatives for the subsequent finite changes of frame and coordinates.

The data from SR Lemma 16.1 (source lines 5145–5164) on this substrip include the following. Angular derivatives there are rotation Lie derivatives (lines 841–844), equivalent locally to ordinary angular derivatives through the prescribed order.
* \(g-(1+\lambda)^2 q,\ B,\ C-2/(1+\lambda),\ P,\eta\) are \(O(e)\) with angular derivatives. For \(P,\eta,C-2/(1+\lambda)\) the bounds on one \(\partial_\lambda\) derivative with additional \(T\) derivatives cost \(O_{\rm sm}(e x^{0-})\). For angular one-forms with projected rather than coordinate derivatives the comparison loss is described below.
* The original \(\Omega\hat\chi\) has bound \(O_{\rm sm}(e x^{0-})\) after the indicated angular derivatives and weighted projected transverse derivatives. Each power of \(\Omega\nabla_4\) here is paid for by one factor \(x\). The same weak power estimate is available for \(\zeta\) and hence for \(\bar\eta=\eta-2\zeta\).
* A fixed \(\lambda=-1/2\) slice has \(\log\Omega=O(e)\). One may use the original gauge or the angular diffeomorphism of §18.1. That diffeomorphism is independent of \(u_{\rm old},v_{\rm old}\), generated by a field small in \(H^{N_1}\), so preserves the estimates, at the cost of its small change to the reference round metric. In particular its change to the flat *increments* has the corresponding \(x\) gain.

We give some details on translating these estimates, since neither the angular derivatives of the original lapse nor the original incoming torsion need stay uniformly small all the way to the front. By self-similarity,
\[
 (T+B)\log\Omega=-2P.
\]
At each fixed angular order, integration in \(\log x\) gives \(O_{\rm sm}(e x^{0-})\) bounds on angular derivatives of \(\log\Omega\) by the transport estimate with coefficient \(C_k e\). More precisely the undifferentiated log has the better bound \(Ce(1+|\log x|)\) by integration along characteristics. Hence \(m_0^{\pm1}=O_{\rm sm}(x^{0-})\), \(m_0^{\pm1}-1=O_{\rm sm}(e x^{0-})\). For higher \(T\) derivatives use this same transport equation and \(VB=-4m_0 U\zeta^\sharp\). At \(r=1\) the difference between \(\Omega\nabla_4\) and \(\partial_\lambda\) on angular covariant tensors is multiplication in each index by the shape \(\Omega\chi\). For the latter, the trace is \(m_0 C\) and its trace-free part is estimated above. Thus the change from projected to ordinary \(T\) derivatives costs multiplication by \(O_{\rm sm}(x^{1-})\). Inducting on the number of these derivatives justifies the bounds for \(T^j\) of the lapse, shears and torsions. More explicitly at the next order the change of derivatives uses only lower \(T\) derivatives of \(m_0 C,\Omega\hat\chi\), and \(T^j\log\Omega\) uses \(T^{j-1}P,T^{j-1}B\) and angular derivatives at previous orders. For \(P,\eta,C\) the weighted first-derivative statements follow by distributing the fixed small weights in Lemma 16.1, since \(T x^\sigma=\sigma x^\sigma\).

Now \(H=m_0^{-1}\Omega\hat\chi\) at \(r=1\). The equations for \(g,U,B\) in GC-010b recover their normalized increments and all conormal derivatives using integrable sources. By the self-similar metric relation,
\[
 Y=-I+\tfrac12 U^*({\cal L}_{B} g)+\lambda m_0 X                 \tag{3}
\]
in the orthonormal frame. This follows also by substituting \(Dg=\lambda Vg\) in \(Dg+{\cal L}_B g=2g+2Y\), with \(Y\) there in angular covariant components. Use the angular definitions and GC-010 (9) for \(\mathfrak a,\mathfrak c\). Apply Codazzi, Gauss and the torsion curl equation (GC-010 (7)) to \(p,Q,R\), and the Sachs equations for \(VH,\mathcal D Y\) to \(A,F\). In particular \(\mathcal D Y\) here is obtained from \(T Y\) and angular differentiation of known fields. The resulting list is
\[
\begin{split}
 G-G_0-(G^\circ-G^\circ_0)&=O_{\rm sm}(e x^{1-}),\qquad
 G=U,\mathfrak a,\mathfrak c,B,\eta,Y,C,P,Q,F,\\
 H,\bar\eta,p,R&=O_{\rm sm}(e x^{0-}),\qquad A=O_{\rm sm}(e x^{-1-}).
\end{split}                                                      \tag{4}
\]
All these assertions include the stated original conormal derivatives. Flat quantities are evaluated at signed \(\lambda\). For example \(Q\) uses only \(Y,\eta,U,\mathfrak a\) and their angular derivatives, and the flat part in \(F\) cancels since \(T Y^\circ=-Y^\circ-(Y^\circ)^2\). The boundary values \(G_0\) for these fields differ from their flat values by \(O(e)\) and are the same as the corresponding exterior boundary values. Indeed the metric, shift, \(\eta,C,P\) have the geometric boundary identification verified independently in GC-017 §§a–d for the raw family, \(Y_0\) is given by (3), and \(Q_0,F_0\) are then forced by the two equations just used. Formula (4) puts no uniform bound on \(H\) at zero, even though for the fine-tuned solution it has a finite trace for each fixed parameter.


## GC-011c. Affine gauge and cancellation of the lapse

On the exterior side GC-010 (25) gives the analogous bounds, with a \(.50\) gain on the increments in the first line of (4) and exponent \(-.02\) on \(H,p,R\). For the \(C\) increment use \(VC=-m_0(C^2/2+|H|^2)\) and integrate the commuted equations, using (26) of GC-010 for pure \(D\) derivatives. It gains \(\lambda^{.94}\) after subtraction of the flat increment. On this side \(\bar\eta\) is uniformly small. The leading \(A\) has size \(O_k(e\lambda^{-1-.001})\) and its residual is better. The original exterior estimate of \(m_0=\lambda^{-2\kappa}W^2\) gives \(I\asymp\lambda m_0\). Hereafter the interval separated from zero is regular by GC-010g or the regular part of the SR lemma, so we only need these singular-end estimates.

In (1), for \(x=|\lambda|\), one has on both sides
\[
 c_\delta x^{1+\delta}\le |I|\le C_\delta x^{1-\delta},\qquad
 I-\lambda=O_{\rm sm}(e x^{1-}).                             \tag{5}
\]
The second statement includes the original conormal derivatives, with a loss as small as needed by the parameter choices. Use the integral formula for \(I\), with \(m_0-1\) in the difference. In particular the new strip \(|u|/v\le1/3\) is covered within \(|\lambda|<1/2\) for small data. The conormal differential operators in the new chart are
\[
 \begin{split}
 u\partial_u &=\frac{I}{\lambda m_0}T,\\
 \partial_A|_{u,v}&=\partial_A-\frac{\partial_A I}{\lambda m_0}T,\\
 v\partial_v|_u&=-\partial_\tau|_\lambda+
       \frac{\partial_\tau I-I}{\lambda m_0}T.
 \end{split}                                                  \tag{6}
\]
On the exterior the three displayed coefficients and all their original conormal derivatives are bounded, since \(W,W^{-1}\) and their conormal derivatives are bounded and \(\kappa\) is small. On the interior these coefficients are \(O_{\rm sm}(x^{0-})\) by (5) and (4). After any fixed \(k\) derivatives this loses at most another arbitrarily small power, by choosing the original losses small depending on \(k\). On a field constant in \(\lambda,\tau\) the new angular derivatives are just the original ones and \(v\partial_v|_u,u\partial_u\) give zero. Therefore all the bounds on *increments* in (4) retain positive powers, and the leading angular functions themselves remain uniformly bounded. For example an \(O_{\rm sm}(e x^{1-})\) remainder gives \(O_k(e w^{.95})\), and an \(O_{\rm sm}(e x^{-1-})\) bound gives \(O_k(e w^{-1-.04})\). It is unnecessary here to replace the irregular lapse by its limit or to assume its angular derivatives are uniformly bounded.

Write the original physical frame from GC-010b as \(E_i^d=r^{-1}U_i\), where \(U_i=U(\mathring e_i)\) for a local round orthonormal frame \(\mathring e_i\). Put
\[
 N=-\Omega^{-1}e_4,\qquad L^d=-\Omega e_3,\qquad
 t_i(\tau,\lambda,\theta)=\int_0^\lambda m_0(\tau,x,\theta)\bar\eta_i(\tau,x,\theta)\,dx.
\]
Then
\[
 e_i=E_i^d+t_i N,\qquad L=L^d+2t_i E_i^d+|t|^2N.               \tag{7}
\]
This frame is parallel along \(N\). In fact \(N=-2\nabla r=-m_0^{-1}\partial_{v_{\rm old}}\) is affine, \(\nabla_N E_i^d=(\bar\eta_i/r)N,\ Nt_i=-\bar\eta_i/r\), and \(L\) follows by the null pair identities. Its unrotated frame is tangent to the original cuts. At \(u=0\), \(t_i\) and the angular derivatives of \(I\) tend to zero, so \(e_i\) is tangent to the new cuts as well and \(L\) generates the front. The frame of the two half-strips agrees there by the common angular and null normalization. The \(C^1\) glued metric gives uniqueness of parallel transport for the continuous connection along each affine generator. On either side \(t_i=O_k(e w^{.95})\), and it is \(O_k(e w)\) on the exterior.

The coefficients of (7) are explicitly
\[
 E_i^A=U_i^A/r,\qquad b^A=(-B^A+2t_i U_i^A)/r,\qquad
 c_i=t_i-U_i I,\qquad a=D_B I-I-2t_i U_i I+|t|^2,               \tag{8}
\]
where \(U_i I\) uses the old angular derivative at the endpoint \((\tau,\lambda)\). For \(E_i,b\) this gives the desired conclusion at once by (4)–(6) and the corresponding exterior estimates. For the other two it is important to use exact cancellations. A bound \(O(e w^{1-\delta})\) by itself would lose a factor \(w^{-\delta}\) in \(c_i/u\) or \(a/u\).

The identity \(\eta_i+\bar\eta_i=U_i\log m_0\) and the lapse equation \(D_B m_0=-4P m_0\) imply
\[
\begin{split}
 c_i&=-\int_0^\lambda m_0(x)\eta_i(x)\,dx
      +\int_0^\lambda m_0(x)(U_i(x)-U_i(\lambda))\log m_0(x)\,dx,\\
 D_B I-I&=\int_0^\lambda m_0(x)
       \big[-4P(x)+(B(\lambda)-B(x))\log m_0(x)\big]\,dx .
\end{split}                                                     \tag{9}
\]
The vector differences act by angular differentiation, and integrals are oriented also on the negative side. To get the second identity use \(D\int_0^\lambda h=\int_0^\lambda(D+1)h\). In the first integral for \(c_i\) pull out \(\eta_{0,i}\) as the main term. In the second line pull out \(P_0\). Then every remaining term includes an increment, with at least an \(x^{.50}\) gain on the exterior and \(x^{1-}\) on the interior, including endpoint terms with \(|\lambda|\) replacing \(|x|\). The \(U_i\) increment also includes the ordinary flat \(O(x)\) increment. All angular derivatives of \(\log m_0\) are small at the cost of arbitrarily weak powers. The two quadratic terms in \(a\) are \(O_k(e^2 w^{1.90})\). Thus (5)–(6) give
\[
 c_i=-\eta_{0,i} I+O_k(e w^{1.40}),\qquad
 a=-4P_0 I+O_k(e w^{1.40}).
\]
Since \(u=-rI\), this proves the coefficient bounds. The volume assertion also follows by the frame determinant \(E_i^A\), or by changing variables in the old volume density using \(\partial_{v_{\rm old}}u=-m_0\).

For the boundary comparison fix \(y=-v\) on the face \(\lambda=1\), \(Ny=1\), and choose the initially tangent screen orientation to be \(E_i^d|_{\lambda=1}\). Then
\[
 y=u+f,\qquad f(v,\theta)=v\big(I(\tau,1,\theta)-1\big),\qquad
 z_i(v,\theta)=t_i(\tau,1,\theta).
\]
Indeed the screen parallel from that face is \(E_i^d+(t_i(\lambda)-t_i(1))N\). Integral bounds above and the regular collar of GC-010 therefore give \(f/v,z_i=O_k(e)\) in \((v\partial_v,\partial_\theta)\) at all required orders.


## GC-011d. Connection and Weyl estimates

We give details so that a loss from the unrotated incoming torsion is not hidden in a gauge change. With the torsion sign of RSR,
\[
\begin{array}{ll}
 \nabla_{E_i^d} N=-(\eta_i/r)N+n_{ij}E_j^d,&n_{ij}=-X_{ij}/r,\\
 \nabla_{E_i^d} L^d=(\eta_i/r)L^d-(Y_{ij}/r)E_j^d,&
 \nabla_{L^d}N=-(4P/r)N+(2\eta_i/r)E_i^d,\\
 \nabla_{L^d}L^d=(4P/r)L^d,&
 \nabla_NL^d=(2\bar\eta_i/r)E_i^d .
\end{array}                                                      \tag{10}
\]
These follow by rescaling the original frame, for example the angular logarithmic derivative of the lapse combines with \(\zeta_i\) to give \(\eta_i\). The singular \(\bar\eta\) in the last entry will be multiplied by \(t\) or \(t^2\). For a direction \(Z\), write \(\nabla_Z N=h_Z^d N+n_{Zi}E_i^d\), \(P^d_{Zij}=g(\nabla_Z E_i^d,E_j^d)\), and \(l^d_{Zi}=g(\nabla_Z L^d,E_i^d)\). The letters \(P^d_{Zij}\) denote screen connection components here. They have no relation to the scalar \(P\). In directions \(E_i^d\) and \(L^d\) they are obtained from the round connection, \(\mathfrak a,\mathfrak c,U,B\) in GC-010b with the \(1/r\) normalization. In direction \(N\) they vanish. Their differences from the flat polar coefficients are \(O_k(e)\) in those directions. Direct substitution of (7) gives
\[
\begin{split}
 h_Z&=h_Z^d-t_j n_{Zj},\qquad g(\nabla_Z N,e_i)=n_{Zi},\\
 P_{Zij}&=P^d_{Zij}+t_i n_{Zj}-t_j n_{Zi},\\
 l_{Zi}&=l^d_{Zi}+2t_i h_Z^d+2Zt_i+2t_jP^d_{Zji}
              -2t_it_j n_{Zj}+|t|^2 n_{Zi}.
\end{split}                                                      \tag{11}
\]
Here \(Z\) can be \(L\) or \(e_j\). In particular \(n_{e_i j}=n_{ij}\). The \(n\) trace bound follows from \(C\) and its conormal estimates, while the trace-free part uses the weak power estimate on \(H\). For the \(L\) direction \(n_{Li}=2\eta_i/r+2t_j n_{ji}\) is uniformly small. In (11) the remaining direction terms are
\[
 l^d_{e_j i}=-Y_{ji}/r+2t_j\bar\eta_i/r,\qquad
 l^d_{L i}=-2t_j Y_{ji}/r+2|t|^2\bar\eta_i/r .
\]
Thus \(l_{e_ji}\) differs from the flat value by \(O_k(e)\) and \(l_{Li}=O_k(e w^{.90})\), since by (8)–(9) the operators \(r e_j,rL\) have bounded conormal coefficients and \(t_i=O_{k+1}(e w^{.95})\). The terms with \(h,P_{Zij}\) have the same asserted regular bounds. This proves the connection claim by metric compatibility. On the front the tangential values \(l_{ij}=-Y_{0,ij}/r,\ h_i=-\eta_{0,i}/r\) determine the trace variable \(H_i=e_i\operatorname{tr}l+(\operatorname{tr}l)h_i\) of MS-2-geometry.md, with the required small angular and tangential derivatives.

The Weyl components in the unrotated frame are fixed linear combinations, respecting index \(h\), of \(r^{-2}(A,p,R,Q,F)\). Under a null rotation fixing \(N\), \(W_h\) changes by a sum of terms homogeneous of degree \(h-j\) in the real rotation parameters \(t_1,t_2\) times the unrotated \(W_j\), for \(j<h\). This follows by replacing \(q\) by \(q+\zeta_{\rm rot}p\) in the symmetric spinor, with \(\zeta_{\rm rot}\) linear in the rotation parameters. On the interior each power of \(t\) gains \(w^{1-}\), with the loss as small as needed. In particular in the \(W_1\) term \(t W_0\) choose the exponent loss in both fields below \(.01\) before applying this product. On the exterior \(t=O_k(e w)\). The unrotated exterior bounds on \(p,R\) follow also from (25); \(\lambda^{-.02}\lesssim w^{-.03}\) for sufficiently small \(\kappa\). The leading \(A_*\) bound there gives \(\lambda^{-1+2\kappa-.001}\lesssim w^{-1-.003}\). These facts establish (2) including the gains on \(W_3,W_4\) from the rotation factors. The latter two have the same traces as the normalized \(Q_0,F_0\) projections, since all new terms vanish. Their differentiated tangential traces agree as well by (4) and the exterior increment bounds.

## GC-011e. Consequences and limits for comparison

All functions occurring in the weighted norms in GC-011a have small norms also on a shrinking layer \(0<w<\delta\) whenever the norm integrates transversely and the associated power has positive integral margin. For example
\[
 \|w^{2/3}D^I W_0\|_{L^\infty_v L^2_u L^\infty_\theta(0<w<\delta)}
  \lesssim_k e\,\delta^{\,1/6-.04},\qquad
 \|\widehat n\|_{L^\infty_v L^2_u L^\infty_\theta(0<w<\delta)}
  \lesssim_k e\,\delta^{\,1/2-.04}.
\]
The same conclusion holds for the terms with \(w^{-1/4}W_h\), \(h\ge2\), with exponent at least \(1/4-.04\). Thus the reference solution by itself carries no fixed portion of these norms in a layer collapsing to the front. This is useful for cutting off estimates away from \(u=0\). To pass to a different solution one still needs either a corresponding uniform margin or a comparison in weaker norms.

There is a distinct issue for the *energy identity through the front*. On each punctured side the classical identity holds. For a current built from the five original components, the transverse fluxes through \(u=\pm\delta v\) involve regular and mixed components as well as the weighted extreme. A bound such as \(W_1=O(e w^{-.04})\) suffices for spacetime integration, not automatically for convergence of these fluxes. For the fixed fine-tuned glued solution one can use its stronger parameter-dependent trace information. For a regularization family the above bounds do not give such traces by themselves. A proof using cross-front flux cancellation must check this separately.


## GC-011f. Strong traces of the corrected flux on the singular solution

The concern at the end of GC-011e can be resolved for the current (11) of MS-2-energy.md as follows. It is useful to make explicit one choice in the commutator of MS-2c. For a word \(I\) of lifted symmetries write \(Z^I\) for the composition of their underlying scalar vector fields in the same order.

**Scalar correction.** The operator \(P_I\) there can be taken to be exactly \(Z^I\). Indeed for an infinitesimal Lorentz motion plus dilation write the unprimed spin action in the polar frame as
\[
 p\longmapsto A p+B q,\qquad q\longmapsto C p-A q
\]
at first order, and the infinitesimal dilation by \(\sigma\). The diagonal zeroth-order coefficient of the curvature lift on component two is zero, since it contains two slots of each kind. The second equation of \(h=1\) has the remaining unprimed slots \(p,p,q\) and primed slot \(\bar p\). Its diagonal coefficient is \(A+\bar A+\sigma=\partial_u Z^u\). To see the last equality, push the flat \(N=\partial_u=p\bar p\) by the homothety in the polar frame. Its \(N\) coefficient changes by \(2\operatorname{Re} A+\sigma\) from the spin action and by \(\partial_u Z^u\) from differentiating its coordinate \(u\) component. Thus
\[
 (Z+\partial_u Z^u)NP=N(ZP)-(\partial_u Z^\theta)\partial_\theta P,
\]
using \(\partial_u Z^v=0\). The term with an ordinary angular derivative has no \(N\). Every path starting from that equation and returning to it through another component of the lift has an \(O(u)\) factor. A step into higher \(h\), or replacing the primed \(\bar q\) by \(\bar p\) in the input of a first-row output, has such a coefficient since the flat generator \(q\) is preserved on the cone. A path through the lower second-row component \(h=0\) needs a subsequent increase to return. Conormal differentiation preserves the \(O(u)\) factors. Thus exactly the remainder permitted in MS-2c results, with at most \(|I|-1\) derivatives on a leaked \(NP\) or \(uNP\). No zeroth-order multiple of \(P\) has to be added to \(Z^I P\).

**Intrinsic cancellation.** Work first in any adapted null pair \(N,L^d\) normalized by \(g(N,L^d)=-2\) with screen tangent to two-surfaces, and \(m=e_1+i e_2\). Let
\[
 n_{ij}=g(\nabla_{e_i}N,e_j),\quad l_{ij}=g(\nabla_{e_i}L^d,e_j),
 \qquad h_i=-g(\nabla_{e_i}N,L^d)/2.
\]
Both forms are symmetric here. With the conventions of MS-2-current.md, \(4\operatorname{Re}W_2=R_{NL^dNL^d}\) and \(2\operatorname{Im}W_2=R_{12NL^d}\). These follow by the two spinor blocks, using \(R_{m\bar m NL^d}=-2i R_{12NL^d}\). The product \(P=C_{\bar m}B_m\) is
\[
 \tfrac12\widehat l\cdot\widehat n+
  \tfrac i2(l_{1j}n_{2j}-l_{2j}n_{1j}).
\]
Gauss gives the real part of the following identity, and the normal connection curvature gives its imaginary part:
\[
 W_2-P=-K_{\rm cut}-\tfrac14\operatorname{tr}n\operatorname{tr}l
           +i(dh)(e_1,e_2).                                   \tag{12}
\]
For the latter, use \(\nabla_{e_i}N=h_iN+n_{ij}e_j\) and \(\nabla_{e_i}L^d=-h_iL^d+l_{ij}e_j\) in the curvature commutator. This yields \(R_{12NL^d}=2(dh)_{12}+l_{1j}n_{2j}-l_{2j}n_{1j}\). With the opposite convention for the complex screen vector conjugate all scalar identities.

For the original cuts (12) becomes
\[
 (W_2-P)^d=r^{-2}(-K_g-C\mu/4-i\operatorname{curl}\eta).
\]
Every term on the right has a common bounded trace on both sides, of size \(O_k(e)\) in the sum since the flat combination vanishes. The difference from this trace has positive power decay including all the prescribed conormal derivatives by GC-011b–c. In the rotated frame (7), \(W_2\) changes by \(O(t W_1^d)+O(t^2 W_0^d)\), so by \(O_k(e^2 w^{.80})\). The tensor \(n\) is unchanged and \(l\) changes by \(O_k(e w^{.90})\) in the screen directions by (11). Hence \(P\) changes by \(O_k(e^2 w^{.80})\) as well. We conclude that for the actual parallel frame the trace of the *difference* \(W_2-P\) is precisely
\[
 r^{-2}(-K_0-C_0\mu_0/4-i\operatorname{curl}_0\eta_0).             \tag{13}
\]
This conclusion did not require a small pointwise bound on either uncorrected trace.

**Lifted variables and transverse flux.** Let \(Y_h^I=(\mathcal Z^I W)_h\). The lifted variable \(Y_2^I-Z^I P\) has leading term \(Z^I(W_2-P)\). Every other term returning to component two from component two uses at least one off-diagonal loop and has a factor \(O(u)\). Terms from components one and zero have respectively \(O(u),O(u^2)\) coefficients. Terms from three and four have common traces by (2). This proves a common \(O_k(e)\) trace of the corrected component, including all tangential derivatives allowed by the reserve. The same reasoning gives common \(O_k(e)\) traces of \(Y_3^I,Y_4^I\). On boundary functions a scalar conormal vector field restricts to its tangential part. All powers of \(u\partial_u\) on the decaying remainders retain the positive decay margin.

For the current of MS-2d, evaluate the transversal density on \(u=\pm\delta v\) as \(\mathcal J u\mp\delta\mathcal J v\), with \(v\) bounded above and below in shell units. In pair zero the singular term has size at most
\[
 C e^2 w^{4/3}\,(w+w)\, w^{-2-.08}\le C e^2 w^{.25}.
\]
Here the two factors of order \(w\) in the sum are from \(a\) and the tilt of the cut. The mixed term has the \(O(w)\) coefficient of the screen and tends to zero as well. In all other rows the \(L\) and mixed terms vanish since \(a,c_i=O(w)\) and the worst remaining fields are \(O(e w^{-.04})\). Only the second entries in rows \(1,2,3\) survive. Their common limiting flux density, before multiplication by the common smooth volume factor, is
\[
 v\sum_I\left(|Y_2^I-Z^I P|^2+2|Y_3^I|^2+|Y_4^I|^2\right)\Big|_{u=0}.
\]
Thus the interior and exterior boundary contributions cancel in integration across the front. The classical divergence identity on the two truncated halves passes to the limit on each bounded annulus. Its lower-order terms are absolutely integrable by the same estimates as MS-2d (the only pair using an ordinary \(NP\) correction is first rewritten before estimating). Equivalently this follows by testing the truncated divergence identities against a smooth compactly supported multiplier, since the current is locally integrable and the limiting cut terms agree. There is no delta contribution on \(u=0\) for this reference current. Control of a *difference* of two such currents or of the current for a difference field is a separate issue.


