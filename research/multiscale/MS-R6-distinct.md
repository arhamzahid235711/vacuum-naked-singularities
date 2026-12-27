## MS-R6. The marked data really change at the rough cut

Let \(K\subset(0,\infty)\times\mathbb S^2\) be a compact neighborhood of the entire rough cut \(\lambda=\Lambda_H(\xi)\). This cut lies at \(v=0\) on the marked cone, before the regular spatial crossing. The reference and every smooth repair differ on \(K\). In fact the reference curvature \(\mathcal R\) of (MS.6) is not square integrable there in marked affine and angular measure. This holds for both fixed families and the axial inputs of GC-017a with the same auxiliary prescription.

Work at \(r=r_*\), \(v>0\), writing \(z=v/r_*\) for the ratio called \(\lambda\) in GC-010, and \(\Lambda\) for marked affine length. Write \(S_b=S_{g_0}B\), \(D=\operatorname{div}_{g_0}B\) and use \(g_0\) for contractions and area. The forcing \(F_*\) in GC-017 (15) is nonzero. Indeed \(\|S_b\|_2\ge c_\gamma\epsilon\) by GC-017 (4), or the prescribed azimuthal field in the conformal family. We have \(D=O_\gamma(\epsilon^2)\) with one derivative, \(B,\eta_0=O_\gamma(\epsilon)\) with one derivative and \(C_0=2+O_\gamma(\epsilon)\). Thus by (7) there \(\operatorname{div}_{g_0}S_b=4\eta_0+O_\gamma(\epsilon^2)\). Integration by parts gives
\[
 \begin{split}
 \int\langle F_*,S_b\rangle
 &=-2\int\langle\eta_0,\operatorname{div}_{g_0}S_b\rangle
     -\tfrac14\int C_0|S_b|^2+O_\gamma(\epsilon^3)\\
 &=-8\|\eta_0\|_2^2-\tfrac12\|S_b\|_2^2+O_\gamma(\epsilon^3)<0 .
 \end{split}
\]

The angular distortion cancels exactly in the integrated square. With \(t=\log(a_0/z)\), set \(M(t)=z\partial_z H_*(z)\). By (15), \(M(0)=F_*\) and \(\partial_tM=\mathcal A M\). The skew action in GC-017 (13) drops out, giving
\[
 \frac d{dt}\int |M|^2
   =\int \left[B(|M|^2)+(D-4\kappa)|M|^2\right]
   =-4\kappa\int |M|^2 .
\]
Consequently the leading normalized curvature of GC-010, with \(W_0=1\), obeys
\[
 \|A_*(z)\|_2^2
   =z^{-2+4\kappa}\|M(t)\|_2^2
   =a_0^{-4\kappa}z^{-2+8\kappa}\|F_*\|_2^2 .
\]
Identify the frozen tensor by the initial isometry \(U_0\) of GC-010 and integrate in \(dA_{g_0}\). The actual \(A\) in the parallel screen has the same leading squared norm up to a relative \(o(1)\) as \(z\downarrow0\), by (23) there and equivalence of the positive area densities. Indeed \(z^{-.10}=o(z^{-1+4\kappa})\). This estimate is available on the physical cone \(r=r_*,\ 0<z\le a_0\) within the common bounded-ratio wedge. The angle labels are constant along its generators in this range.

After dilation the affine velocity is \(r_*\Omega^{-2}\partial_v\), so the orthonormal screen components of \(\mathcal R\) are, up to sign, \(r_*^2\Omega^{-2}\alpha=A\). Changing cuts adds multiples of the generator to angular vectors, which disappear in this curvature contraction. The Lie screen norm of (MS.6) and the orthonormal one are uniformly equivalent on this band by cut nondegeneracy. The angular change to the marked directions is a fixed regular diffeomorphism. The change \((z,\xi)\mapsto(\Lambda,\xi)\) has triangular differential, even for a varying offset \(\Lambda_H(\xi)\). Since \(d\Lambda/dz=\Omega^2\asymp z^{-2\kappa}\), on any sufficiently short band \(0<z<z_1\),
\[
 \int |\mathcal R|_q^2\,d\Lambda\,dA_q
       \ \ge\ c_\epsilon\int_0^{z_1} z^{-2+6\kappa}\,dz
       \ =\ \infty .
\]
Here \(6\kappa<1\), and the positive constant is for the fixed nonzero seed. The continuous first derivatives and cut positivity make \(2(\phi'/\phi)S\) bounded here. Thus even the second affine derivative of \(c\) is not in joint \(L^2\). Compactness of the cut and the uniform bound \(\Lambda-\Lambda_H\lesssim z^{1-2\kappa}\) put a whole such band in \(K\). No smooth \(D_a\) agrees with \(D_0\) on \(K\). No lower bound on every ray is asserted. On \(K\) the \(L^2\) norms of the smooth \(\mathcal R_a\) tend to infinity, since a bounded subsequence would have an \(L^2\) weak limit equal to \(\mathcal R\) by (MS.6). This is consistent with the integrable majorant in MS-6 and with the absence of an impulse. \(\square\)
