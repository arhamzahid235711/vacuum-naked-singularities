# UE-013. Short integration note for the longer prescription

Let \(a_0=\underline v\), \(r_*=a_0^2\). In the angular coordinates of RSR §8 let \(D=\partial_v+b\partial_\theta\) on \(u=-r_*\). The terminal-zero shear condition concerns the earlier face \(u=-1\). On \(u=-r_*\) the data are retained all the way to \(v=a_0\), are free subject to the constraint and matching thereafter, and the raw triple equals \((q,1,0)\) after 2. If \(\widehat\gamma=\widehat R^2\widehat c\) is the raw representative with \(\det_q\widehat c=1\), write \(\Phi_v\) for its angle flow in the original vertex directions \(\xi\) and \(J_v=d{\rm vol}_{\Phi_v^*q}/d{\rm vol}_q\). Use the old affine and angle initial values on the overlap, including any fixed angular calibration. Since \(-2\nabla u=\Omega^{-2}D\), the geometric affine normalization after division by \(r_*\) gives
\[
 \partial_v\Phi_v=b(v,\Phi_v),\quad
 \partial_v\Lambda=\Omega^2(v,\Phi_v)/r_*,\quad
 c=J_v^{-1}\Phi_v^*\widehat c,\quad
 \phi=r_*^{-1}\sqrt{J_v}\,(\varphi\widehat R)(v,\Phi_v).
\]
Here \(\varphi^2\widehat\gamma\) is the physical metric. Take the pullback at fixed v before evaluating at \(v(\Lambda,\xi)\). The additional tangent terms of the moving cuts are multiples of the null generator. On the tail put \(\Phi_v=\Theta_\infty,\ \Lambda=v/r_*+d\). If the physical metric in the shifted angles is \((v+Q)^2Hq\), the two coefficients of \(\phi=A\Lambda+B\) are
\[
 A=\sqrt{J_\infty(H\circ\Theta_\infty)},\qquad
 B=A((Q\circ\Theta_\infty)/r_*-d).
\]
Thus angular relabeling affects the late slope, while the additive radial shift does not.

Here is a sufficient finite-order criterion for a preassigned long completion, in addition to the explicit controlled choice in UE-006. On \([a_0/2,2]\) assume the lapse and smallest raw eigenvalue are bounded below by \(\nu>0\), the positive angular derivatives of \(b,\widehat\gamma\) through order 3 are \(O(\sigma)\), and the mixed norms
\[
 \sup_v\|\partial_v^i\nabla_q^j(\Omega,b,\widehat\gamma)\|_{L^2(q)}
                 \le K,\qquad i+j\le91
\]
are bounded with \(\nu,K\) fixed independently of the amplitude. The same proof uses mixed bounds on the physical metric if its eigenvalue bound and raw relative anisotropy bound hold. Indeed the round sphere has no nonzero parallel vector or trace-free symmetric two-tensor by the curvature action. Angular Poincaré and \(H^2\subset C^0\) thus give \(C^0\) smallness \(O_\nu(\sigma)\) of \(b,\widehat c-q\). The mixed bound gives \(W^{89,\infty}\) by angular Sobolev. Interpolation gives \(C^{88}\) smallness \(O_{K,\nu,a_0}(\sigma^{1/89})\), for instance by convolution at radius \(\sigma^{1/89}\) in extended charts. The angle map stays \(C^{88}\) close to the identity, including its initial error, and the affine map and inverse have bounded \(C^{88}\) norms by positivity. In the pullback above spend one derivative on \(\Phi\). Since the baseline q is constant in v, this gives the required \(C^{87}\) smallness for c in marked coordinates. The lapse need not be small in its angle-independent part. The terminal affine coordinate is bounded by a fixed \(L_b\), and ordinary differentiated Raychaudhuri from the earlier regular interval gives the rest of UE-006. Constants may depend on K, \(\nu\) and \(a_0\).

Finiteness of mixed norms separately for each profile, as in the literal hypothesis of RSR Proposition 8.3, gives no uniform K. On a free interval with unit lapse, zero shift and raw class q, insert \(q\exp(f(v)T)\), T a fixed nonzero smooth axisymmetric trace-free q-symmetric endomorphism, \(f=\sigma k^{-2}\chi(v)\sin(kv)\) with a compactly supported cutoff equal to 1 on an interval. This keeps the stated angular smallness and even \(C^2_v\) smallness, affects the slope by \(O(\sigma^2/k^2)\) by Raychaudhuri, and gives \(\|\partial_\Lambda^3c\|_\infty\gtrsim r_*^3\sigma k\) on that fixed compact interval. Thus angular control alone cannot justify the needed radial bounds. UE-013-long-sheet §§5–6 gives a reduction to 84 mixed derivatives, local necessity for the stated \(C^{80}\) conformal input, and the separate obstruction to inferring any uniform lower slope from the angular raw bounds alone.

