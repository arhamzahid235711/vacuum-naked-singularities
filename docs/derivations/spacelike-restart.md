# Local uniqueness across a spacelike level using transport along straight timelike lines

Mathematical derivation, 2026-12-27 UTC. This is an independent reduction of the spacelike restart in regular comparison. The linked comparison note records the implementation. It does not supply the null collar. See [the comparison argument](regular-comparison.md) for the support and the continuation chart.

## Input and target

In source and target coordinates let \(D,E\) be ordinary vacuum Lorentz metrics \(C^4\) near \(p,\ H(p)\), with their Levi-Civita connections, and let \(L\) be \(C^3\) near \(p\) with \(L(p)=0\) and \(dL(p)=D_p(w,\cdot)\) for a future timelike \(w\). The \(C^3\) map \(H\) is a time-oriented local isometry on the side \(L>0\) near \(p\), and \(dH_p\) is an isometry. This is exactly what the preceding continuation-chart argument gives by putting \(L=\ell-\ell(p)\) in a chart. Seek a \(C^2\) open time-oriented local isometry on a full neighborhood of \(p\) agreeing with \(H\) on that side.

## Straight transport

Choose the constant vector \(U=w\) and the affine origin \(b(y)=y-t(y)U\), where \(t(y)=s+\lambda(y-p)\) with \(s>0\) small and \(\lambda(U)=1\). Thus \(b\) is constant along \(U\). Solve the ordinary flow on \((x,\phi,J)\)
\[
 x'=U,\qquad \phi'=J U,\qquad
 J'v=J\Gamma_D(x)(U,v)-\Gamma_E(\phi)(JU,Jv).
\]
Start at \((b(y),H(b(y)),dH_{b(y)})\) and evaluate at \(t(y)\), writing \((y,\Phi(y),J(y))\) for the result. Local smooth dependence jointly on time and initial data makes the construction valid for fixed small \(s\) on a neighborhood. At \(p\), and for \(y\) on the known side, the whole preceding interval lies in that side except possibly its endpoint. The two-jet agreement through the level and ODE uniqueness imply \(\Phi=H,\ J=dH\) there. Thus \(J\) is invertible locally. The difference \(E_\Phi(Jv,Jz)-D_y(v,z)\) has homogeneous linear evolution along the lines, hence vanishes. One can also include this difference among the transport errors, but exact vanishing simplifies the vacuum contraction.

## Gaps and transport equations

Use \(A(v)=d\Phi(v)-Jv\) and \(K_v(z)=\partial_v J(z)+\Gamma_E(d\Phi(v),Jz)-J\Gamma_D(v,z)\) for constant vectors \(v,z\). Let
\[
 Q(v,z,a,b)=E_\Phi(R_E(Jv,Jz)Jb,Ja)-D_x(R_D(v,z)b,a).
\]
Here \(R\) is the commutator curvature in `Vacuum.Geometry`, and \(\nabla^\Phi\) denotes the target derivative along \(\Phi\). The imposed equations give \(A(U)=K_U=0\) everywhere. Commuting straight derivatives, using torsion freedom and the commutator curvature, gives
\[
 \nabla^\Phi_U A(v)=K_v(U),\qquad
 \nabla^\Phi_U K_v(z)
 =R_E(JU,d\Phi(v))Jz-JR_D(U,v)z+K_v(\Gamma_D(U,z)).
\]
The curvature difference on the right pairs with \(Ja\) to give \(Q(U,v,a,z)\) and a term linear in \(A(v)\), by the exact metric identity. Consequently all \(U\) derivatives of \(A,K\) are \(O(|Z|)\) locally, for \(Z=(A,K,Q)\).

## Bianchi and a local energy current

Choose a smooth orthonormal frame \(e_0,\ldots,e_3\) near \(p\) with \(e_0(p)\) a positive multiple of \(U\). One construction transports a chosen orthonormal basis from \(p\) along the straight coordinate radius by the connection ODE. Put \(Q_{ijab}=Q(e_i,e_j,e_a,e_b)\). Differentiating \(Q\) in direction \(e_c\), the principal part is the difference of the covariant derivative tensors at the two points, evaluated respectively in \(J e\) and \(e\). All remaining terms are linear in \(A,K,Q\) with locally bounded coefficients. Indeed, the leading target derivative uses \(d\Phi(e_c)=Je_c+A(e_c)\); a differentiated target slot gives \(J\nabla_{e_c}e_i+K_{e_c}(e_i)\). Thus the frame derivatives of the gaps obey
\[
 \sum_i \sigma_i e_i Q_{ijab}=O(|Z|),\qquad
 e_k Q_{ijab}+e_i Q_{jkab}+e_j Q_{kiab}=O(|Z|),\qquad \sigma=(-1,1,1,1).
\]
The principal difference cancels by vacuum divergence and the second Bianchi identity in the two orthonormal frames, with no derivative lost on the errors. These equations imply a divergence bound \(O(|Z|^2)\) for a vector field \(P\). For each pair \(a,b\) set \(F_{ij}=Q_{ijab}\). Use energy \(E_F=\frac12\sum_{i<j}F_{ij}^2\), and spatial components \(P^i_F=-\sum_{j>0}F_{0j}F_{ij}\). Indeed \(e_0F_{0j}=\sum_{i>0}e_iF_{ij}+\mathrm{err}\) and \(e_0F_{ij}=e_iF_{0j}-e_jF_{0i}+\mathrm{err}\); product rule gives \(e_0 E_F+\sum_{i>0}e_i P^i_F=O(|Z|^2)\). Sum \(E_F e_0+\sum_{i>0}P^i_F e_i\) over all pairs, add \((|A|^2+|K|^2)U\), and take ordinary coordinate divergence. Derivatives of the frame are bounded. No Lorentz volume density is needed. At \(p\), \(dL(e_i)=0\) for \(i>0\), \(dL(e_0)<0\). Shrinking the neighborhood gives
\[
 |P|\le C |Z|^2,\qquad |\mathrm{div} P|\le C|Z|^2,\qquad dL(P)\le -c |Z|^2
\]
with \(c>0\). The last bound needs only the elementary \(|P_F^i|\lesssim E_F\).

## Localization without a boundary term

On the known open side all gaps vanish, since the transported pair there is the isometry and its derivative. Let \(\theta(y)=L(y)+\delta-\sum_\alpha(y^\alpha-p^\alpha)^2\), with arbitrarily small positive \(\delta\). After shrinking, \(d\theta(P)\le -c|Z|^2/2\). Choose a small closed coordinate box with \(p\) in its interior, and then \(\delta\) so small that the weighted current \(e^{aL}(\theta_+)^2 P\) vanishes on its whole boundary. Indeed for \(L>0\) the current vanishes already, while for \(L\le0\) the squared distance there exceeds \(\delta\). For \(a>C/c\) its divergence is nonpositive and strictly negative wherever \(\theta>0\) and \(Z\ne0\). Integrate by the Euclidean box divergence theorem. Continuity and the zero boundary term imply \(Z=0\) in a full neighborhood of \(p\), proving the desired local isometry. For the regularity needed here, all currents are \(C^1\) since \(\Phi,J\) are \(C^2\), and \(L\) and the starting \(H\) are \(C^3\).

Finally use the past-set property. If the new isometry agrees on the strict side, each point of the original domain close to \(p\) can be joined to a strict-side point by a straight timelike displacement to its past inside the common box. The whole segment is in the original domain. Uniqueness of local isometric germs propagates agreement forward. This permits adjoining the missing point by the existing one-sided comparison argument.
