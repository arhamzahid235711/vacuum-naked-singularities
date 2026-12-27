## GC-023. Interior input and normalization

For the raw family we can use just the existence and the indicated individual estimates from SR Theorem 9.1(1), the projected data (3) for \(\ell\ge2\), symmetry (4) and SR Theorem 16.1 (\({\rm Ric}=0\) on the open interior). We do not reprove these external assertions. We give the derivation of the conormal and axis inputs, bypassing SR Lemma 16.1, Proposition 17.1 and §18. In particular it avoids the signed lapse discrepancies at lines 5154 and 6276 of the arXiv TeX. The variables below are at \(u=-1\) in angular coordinate indices.

Let \(x=-v,\ R=1+v,\ T=v\partial_v,\ B=b,\ g=\gamma,\ l=\log\Omega=t+h,\ m=\Omega^2\) with \(t=\log\Omega_{\rm sing}\) spherical, and set \(E=\epsilon_{\rm SR}\|(T_{\rm low},T_{\rm high})\|_{H^{N_1-3}}\). Let \(K_*\) exceed all desired orders including those on the original characteristic data. Choose \(N_1\) sufficiently large with \(N_2=\lfloor3N_1/4\rfloor\ge4(K_*+20)\), \(\check\delta<1/4\), and \(\check p\) sufficiently small, as permitted by SR lines 566–77. At lines 1008, 1019 and 1026–27 the tensor length uses \(R^2q\), with fixed round area. The weights in the supremum terms of \(\mathscr S,\check{\mathscr S}\) are \(R^{p_1}x^{p_2}\), \(R^{p_1}x^{p_2+|\alpha|p_3}\), respectively. The rotation Lie derivatives span ordinary angular derivatives with a finite atlas and lower order terms. Thus the \(\mathscr B_{00},\mathscr B_{01},\mathscr B_1,\mathscr B_2\) terms of Theorem 9.1(1), specifically lines 1081–82, 1088–89, 1091, 1100–01, 1105 and 1107–09, give for \(s\le N_2-5\), with norms in \(C^s(q)\) unless indicated, on \(0<x\le1/2\)
\[
\begin{split}
 &|\kappa|+|t+\kappa\log x|+|T(t+\kappa\log x)|+\|h\|_{C^0}
                 +\|g-R^2q\|+\|B\|\lesssim E,\\
 &\|h\|+\|Th\|\lesssim E x^{-\epsilon_{\rm SR}^{9/10}},
          \qquad \|(-T-B)h\|\lesssim E x^{1/4},\\
 &\|\partial_v(g-R^2q)\|\lesssim E x^{-\check p-2\kappa},
          \qquad\|\partial_v B\|\lesssim E x^{-50\check p(s+3)-2\kappa}.
\end{split}
\]
The last exponent allows two spare angular derivatives for Sobolev. On \(0<R\le1/2\), \(j=0,1\), the same definitions give
\[
 \|\partial_v^j l\| + R\|\partial_v^j B\|
          +R^{-2}\|\partial_v^j(g-R^2q)\|\lesssim E R^{1-\check\delta-j}.
\]
The weighted estimates concern one vacuum solution on the whole open interval. The cut \(v=-1/2\) is an ordinary interior cut.

Put \(X=(2m)^{-1}\partial_vg=Cg/2+H,\ Y=-g+\mathcal L_B g/2+vmX,\ \mu={\rm tr}_gY,\ \eta=d_\theta l-g(\partial_vB,\cdot)/(4m),\ \bar\eta=2d_\theta l-\eta,\ 2P=(-T-B)l\). These are the normalized fields by self-similarity and the standard null equations. With \(\rho=-K_g-C\mu/4+H\cdot\widehat Y/2\), those same equations give the closed system
\[
\begin{split}
 T l&=-B l-2P,\qquad
 \partial_v g=2mX,\qquad \partial_v B=-4m(\eta-d_\theta l)^\sharp,\\
 \partial_v C&=-m(C^2/2+|H|_g^2),\\
 \partial_v\eta&=\operatorname{div}_g(mH)-\tfrac12 d_\theta(mC)+mC\bar\eta,\\
 \partial_v P&=m(\rho/2+|\eta|_g^2/2-\eta\cdot\bar\eta),\\
 T H&=-\mathscr L_{g,B}H+4PH+\nabla_g\widehat\otimes\eta+
          \eta\widehat\otimes\eta-\tfrac14 C S_g B+vm|H|_g^2 g .
\end{split}
\]
Here use the coordinate torsion equation of GC-001 after Codazzi, Gauss for the equation of \(P\), and GC-017 (11) for \(H\), which is a self-similar identity independent of any limiting estimates.

On the first half the deviations of all these variables and \(m^{\pm1}\) from the full flat fields have bounds \(O(E x^{0-})\) in the convention of GC-011b. Indeed \(|l+\kappa\log x|\lesssim E\), and all powers in the differentiated products can be made arbitrarily small by the parameter choices. Subtract the exact flat equations. The five \(\partial_v\) equations have right sides differing by \(O(E x^{0-})\) at two fewer angular orders. Integrating gives traces differing from the flat traces by \(O(E)\), with differences of increments \(O(E x^{1-})\). In particular \(2P=(-T)t+(-T-B)h\) has a limit. The second term tends to zero, so the limit is constant. Since \(t+\kappa\log x\) is bounded, integrating its logarithmic derivative shows \(2P_0=\kappa\). For higher conormals multiply the \(\partial_v\) equations by \(v\) and repeatedly apply \(T\) to the system. At most two angular derivatives occur on the right, all at the preceding conormal orders. The five equations retain the factor \(v\) after each differentiation. This proves the same increment and weak-power estimates through \(K_*+3\) conormal orders with at least \(K_*+10\) angular orders. Subdivide the permitted power loss among the finitely many product factors first. On compact regular intervals the same argument uses \(1/v\) bounded. These are all the interior estimates required before GC-011 (3), including the normalization of \(P_0\).

On the axis side use the Cartesian chart of GC-015 at unit time. The weaker \(R\) bounds above give \(|g_{(4)}-\eta_{\rm M}|\lesssim E|z|^{1-\check\delta}\), \(|\partial g_{(4)}|\lesssim E|z|^{-\check\delta}\) near \(z=0\). Each \(d\omega\) costs an inverse radius, and one Cartesian derivative costs at most one further inverse radius. Extension by the flat value is continuous with the given weak derivatives. This is a \(W^{1,12}\) bound since \(12\check\delta<3\). In Step 2 of GC-015 the lower coefficients of the reduced wave operator are now small in \(L^{12}\), which still gives an \(O(E)\) operator from \(W^{2,12}\) to \(L^{12}\) by \(W^{2,12}\hookrightarrow C^1\). The same Neumann series therefore gives the \(W^{2,12}\) coordinate estimates, and the wave metric has the needed \(W^{1,12}\) estimate by composition with the bi-Lipschitz change and the product rule. Steps 3–4 of GC-015 are unchanged. In particular the original Cartesian marking is \(C^1\) relative to a smooth chart at the vertex and \(\Omega\to1\), so the outgoing affine velocities there are exactly the normalized ones in GC-017e.

