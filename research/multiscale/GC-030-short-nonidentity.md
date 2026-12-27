# GC-030. The short completion (F) does not recover the actual old cone

**Claim.** For either direct reference of GC-027 or a supplied one in GC-023 or GC-037, at every sufficiently small positive amplitude with fixed estimate constants the physical sheet \(u=-r_*\), \(r_*=a_0^2\), has nonzero outgoing shear somewhere on \(1.1r_*<v<1.2r_*\). This is in the retained old solution before any §8 free choice, but beyond \(A_2\) of (F) in the given marking. We use tensor components in a fixed coordinate frame.

Use the original vertex labels on \(H\) extended along outgoing rays. Put \(t=-\cos\theta,\ J=\partial_\phi,\ Z=tJ,\ T=S_q Z\). Then \(Z^\flat_q\) is coexact of degree two and \(\operatorname{div}_q T=-4Z^\flat_q\). Use round component projections \([\,\cdot\,]_Z,[\,\cdot\,]_T\) by pairing with the indicated tensor and dividing by its squared norm. By GC-017 (4), GC-037 and the direct verifications in GC-027, \(B=\epsilon(\beta+c_\epsilon)J+O_\gamma(\epsilon^2)\) with bounded \(c_\epsilon\), and \(g_0-q,C-2,\eta_0=O_\gamma(\epsilon)\) at the required orders. The auxiliary rule is tensorial under this fixed change of angles. Since \(S_qJ=0\), one has \(S_{g_0}B=\epsilon S_q(\beta J)+O_\gamma(\epsilon^2)\). Errors from replacing \(g_0,C\) by \(q,2\) in the torsion and forcing equations multiply a first-order field. In particular \(b_2=[\beta J]_Z>0\) since \((1-t^2)t\beta(t)\) has positive integral. By (2) of GC-028 the coefficients of the normalized incoming shear, torsion and frozen forcing, divided by \(\epsilon\), are
\[
          y_0=b_2/2,\qquad n_0=-b_2,\qquad f=n_0-y_0=-3b_2/2
\]
up to \(O_\gamma(\epsilon)\). Indeed \(2\eta_0=\epsilon\operatorname{div}_q S_q(\beta J)/2+O_\gamma(\epsilon^2)\) since \(d_0=O_\gamma(\epsilon^2)\), and \([S_q\alpha]_T=[\alpha]_Z\) by angular integration by parts, identifying one-forms and vectors with \(q\).

Take \(r=-u,\ \tau=-\log r,\ R=1+v/r,\ m=\Omega^2\) on \(0\le\tau\le-\log r_*,\ 0<v<v_m\) with \(1.2r_*<v_m<a_0/2\). Use \(X,Y,\theta,\mu\) of GC-028b in **physical coordinate indices**. Define
\[
 h=\frac{[\widehat X]_T}{\epsilon rR^2},\qquad
 y=\frac{[\widehat Y]_T}{\epsilon rR^2},\qquad
 n=\frac{[\eta]_Z}{\epsilon R}.
\]
Their limiting system is
\[
 \begin{split}
 h_\tau+(1-1/R)h&=(n-y)/R,\qquad h(0,v)= f\log(v/a_0),\\
 (r+v)y_v&=h-y-n,\qquad (r+v)n_v=-4h-3n,\\
 y(\tau,0)&=y_0,\qquad n(\tau,0)=n_0 .                         \tag{1}
 \end{split}
\]
All errors in these equations and data for the actual projections are bounded by \(C_{\gamma,a_0}\epsilon v^{-.06}\) on the open side and \(C_{\gamma,a_0}\epsilon\) in the last line.

To check this use the first shear transport (1) of GC-028, its opposite obtained by interchanging \(D=\partial_u+b,L=m^{-1}\partial_v\) with \(\partial_v,m^{-1}D\), and the torsion identity there. The last two equations take the exact form
\[
\begin{split}
 \partial_v\widehat Y_{AB}
     -2m X_{(A}{}^C\widehat Y_{B)C}+(m\theta/2)\widehat Y_{AB}
     &=m(S_\gamma\bar\eta+\bar\eta\widehat\otimes\bar\eta-\mu\widehat X/2)_{AB},\\
 \partial_v\eta&=\operatorname{div}_\gamma(m\widehat X)
                            -\tfrac12 d(m\theta)+m\theta\bar\eta,\qquad
 \bar\eta=d\log m-\eta .
\end{split}
\]
The derivative of \(m^{-1}\widehat Y\) cancels the outgoing nonaffinity in the first equation. Use the flat coefficients \(\gamma=(r+v)^2q,\ \theta=-\mu=2/(r+v),\ m=1\) multiplying the variations. Round gradients and their deformations have zero projection. In the incoming equation \(r\partial_u\log(rR^2)=1-2/R\), the two tensor slots contribute \(2/R\), the trace adds \(-1/R\), and the source is \((n-y)/R\) after normalization. In the other two equations the derivative of \(rR^2\) cancels the two outgoing slots, and \(\partial_v\log R=1/(r+v)\) gives the third copy of \(-n\). This proves (1) to first order. More precisely GC-010 (24)–(25) with the consistency cancellation GC-027h, and the regular wedge bounds, give deviations of every coefficient used above, including their required angular derivatives, at most \(C_{\gamma,a_0}\epsilon v^{-.02}\). Thus products omitted after division are within the asserted error. In GC-028 (3) the angular term \((\mathscr L-2\kappa)H_*=O_{\gamma,a_0}(\epsilon^2v^{-.001})\) by GC-010 (4), using one spare angular derivative. Integrate \(v\partial_v H_*=\mathcal F-(\mathscr L-2\kappa)H_*\) from \(a_0\), then use its symmetrization against \(\gamma\), which at flat order multiplies by \(R^2\). This gives the stated initial error. The cancellation uses only the corner equations and frozen transports, valid in all cases. No differentiation of a solution choice in amplitude occurs.

For completeness solve (1) in the holomorphic norm \(\sup |v|^{.1}|h(v)|\) on \(0<|v|<v_m,\ |\arg v|<\pi/3\). At fixed \(\tau\) integrate the last two transports radially from zero. Since \(|r+v|\ge r_*\), they give bounded holomorphic \(y,n\) of norm at most \(C_{a_0}(1+\|h\|)\) by the integral equations, affine in \(h\). The first row is now a bounded affine ODE in that Banach space with continuous coefficients. Its usual integral series converges on the finite time interval. On the real interval the same integral estimates and Gronwall give \(O_{\gamma,a_0}(\epsilon)\) convergence in the weighted norm from the displayed equation and data errors. Since \(1-1/R=O(v)\) as \(v\downarrow0\), integration yields \(h(\tau,v)=f\log(v/a_0)+O_{a_0,\gamma}(1)\) for the limiting mode. At \(\tau=-\log r_*\) analyticity forbids vanishing throughout the asserted interval. A single fixed nonzero limiting value there therefore persists for the actual shear.

Finally \(\Lambda=1+v/r_*+O_{\gamma,a_0}(\epsilon)\) there by the actual affine clock, uniformly in direction. This exceeds \(A_2=2+3c_*<2.03\) in MS-4F. The prescription (F) has \(c=q\) and zero shear from \(A_2\) onward. Nonvanishing of shear survives angular relabeling, change of cut and positive rescaling of the generator. Thus the **marked** data cannot agree, for either prescription and any extension retaining the old overlap.

