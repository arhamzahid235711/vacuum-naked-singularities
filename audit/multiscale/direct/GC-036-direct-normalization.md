# GC-036. Selected GC-023 bounds for the direct fixed points

**Claim.** Both direct fixed points satisfy the individual interior bounds displayed in GC-023 in the true regular-axis angles. Use (1) of GC-017 for the first and the actual induced pair (27) of GC-027 for the second. This checks the selected estimates and normalization only. Use the direct cap, MS-7e and GC-027g, independently of any supplied solution.

**Finite orders and amplitude.** First fix the geometric and auxiliary orders including the chosen \(m_0,h,J,M,s_*,J_*\) in GC-027j for the actual exterior construction. Take \(K_*\) above its required characteristic orders, then choose \(N_1\) with \(N_2=\lfloor3N_1/4\rfloor\ge4(K_*+20)\), \(\ell_0\ge2\) sufficiently large, \(0<\check\delta<1/4\) and \(\check p>0\) sufficiently small as in GC-023. For this additional verification enlarge only the stationary angular order \(k\) of UE-016 and MS-7 to cover GC-027g through \(N_1+10\) angular orders and the few conormals used below. For instance take \(k\ge100(N_1+J_*+100)\). MS-7e allows \(j\le k-8\) and spends two angular orders per logarithmic order plus a fixed reserve. Even allowing \(N_1+20\) logarithmic orders for the angular changes fits. This uses the high angular estimates of the actual cap and its regular Fermi core. It does not require \(N_1\) ordinary derivatives of an exterior approximation, an increase of \(m_0\) to \(N_1\), or the stationary shear at order \(k\). Choose the weak losses in GC-027g sufficiently small compared with \(\check p\) before taking the amplitude small. The fixed shape, multiplier and smallness choices are made with these finite counts.

In both cases \(E=\epsilon_{\rm SR}\|(T_{\rm low},T_{\rm high})\|_{H^{N_1-3}}\asymp_\gamma\epsilon\), \(\epsilon=d_\gamma\epsilon_{\rm SR}\). The upper bound follows from GC-017a or GC-027i. For the lower bound, pair the unscaled low output with \(P_2(t)=(3t^2-1)/2,\ t=-\cos\theta\). For \(B_*=\beta J\), \(\operatorname{curl}_q B_*=\partial_t((1-t^2)\beta)\) in the usual orientation. Its pairing is \(-6\pi\int_{-1}^1t(1-t^2)\beta(t)\,dt\ne0\). The induced unscaled low output differs from \(\epsilon\) times this projected curl by \(O_\gamma(\epsilon^2)\) by GC-027i and MS-7e. All constants below may depend on the fixed parameters and orders.

**Axis and lapse.** At \(U=-1\) use \(x=-V,\ R=1+V,\ s=-\log x,\ T=V\partial_V=-\partial_s\). Use \(g=\gamma,\ B=b,\ l=\log\Omega,\ D_{\rm r}=2\Omega\underline\omega=(-T-B)l\). Take the true directions \(\xi\) before comparing the axis metric to the round \(q\). A fixed nonisometric angular change would change the leading \(R^2q\). The Fermi expansion in GC-027g with MS-7e gives, for \(R\le1/2\),
\[
 \partial_V^j(l,B,g-R^2q)
       = \big(O(E R^{2-j}),O(E R^{1-j}),O(E R^{4-j})\big)
\]
at the needed angular orders for \(0\le j\le3\), using the regular compact band away from the vertex. Thus the second GC-023 display holds for \(j=0,1\), with exactly the \(R,R^{-2}\) factors from tensor lengths in \(R^2q\) (SR 1008). In particular \(l(0)=0\) in the \(s\)-variable and \(D_{\rm r}=O(E R)\) there.

With \(\Pi_0\) the round mean in these directions set
\[
 t(s)=\int_0^s\Pi_0 D_{\rm r}(z)\,dz,\qquad h=l-t,\qquad
 (\partial_s-B)h=G=(1-\Pi_0)D_{\rm r}.
\]
These are exactly SR 1128, 3092 and the two zero initial values of 3095. The bounded logarithm need not have zero mean. Near the axis \(t,h=O(E R^2)\), with the same derivative weights as \(l\). For \(x\le1/2\), GC-027g, (20) and the shift estimates following (21), give
\[
 D_{\rm r}-\kappa=O_j(E x^{1/3}),\qquad
 B=O_j(E),\qquad \partial_sB=O_j(E x^{1-\nu})
\]
with one spare logarithmic derivative on the first bound and any needed fixed small \(\nu>0\). These estimates use the preliminary remainder \(l+\kappa\log x\) of GC-027g. No identification of that remainder with \(h\) is required. Since \(\kappa=O_\gamma(\epsilon^2)\), integration gives \(|t+\kappa\log x|+|T(t+\kappa\log x)|\lesssim E\).

The characteristic formula gives \(\|h\|_\infty\lesssim E\). Commuting round derivatives through order \(j\) gives a linear bound \(C_j E\) on the coefficient of the differentiated norms and source \(C_j E e^{-s/3}\). Thus \(\|h\|_{C^j}\le C_j E e^{C_j E s}\). Using one extra order for \(Bh\) gives the same type of bound for \(Th\). For these finitely many orders decrease the amplitude until \(C_j E\le\epsilon_{\rm SR}^{9/10}\). Consequently
\[
 \|h\|_{C^j}+\|Th\|_{C^j}\lesssim E x^{-\epsilon_{\rm SR}^{9/10}},
 \qquad \|(-T-B)h\|_{C^j}\lesssim E x^{1/3}\le E x^{1/4} .
\]
Even the pointwise derivatives in SR 1088 are uniformly small. Commute \(\partial_s\) once to get
\((\partial_s-B)\partial_s h=\partial_sG+(\partial_sB)\cdot dh\).
The source is integrable with integral \(O(E)\) by the preceding bounds, choosing \(C_1E+\nu<1/2\). Transport yields \(\|\partial_s h\|_\infty+\|Bh\|_\infty\lesssim E\).

**Remaining rows.** On \(x\le1/2\), GC-027g gives \(\|g-R^2q\|_{C^j}+\|B\|_{C^j}\lesssim E\) and \(\partial_V(g-R^2q),\partial_VB=O_j(E x^{-a})\) for any preassigned fixed \(0<a<\check p\), choosing all preliminary losses smaller and then decreasing the amplitude. These are stronger than both displayed derivative weights \(-\check p-2\kappa\) and \(-50\check p(j+3)-2\kappa\). This proves all rows through \(j=N_2-5\). The compact overlap is classical across \(V=-1/2\). The remaining conormal consequences in GC-023 follow from its displayed vacuum system with the same order count. The two projections have already been fixed in the stated respective senses and axiality holds in the true directions. No claim about the unused SR norm hierarchy or an unspecified existence witness enters this verification.

