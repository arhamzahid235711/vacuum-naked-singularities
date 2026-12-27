# Weights, continuation and the final sphere

## SP-006. Energy comparison with the formal solution

**Status.** A priori estimate on every smooth vacuum subrectangle. Dependencies SP-001–SP-005. The main restriction is the data profile in SP-003. In particular the estimate is not for arbitrary perturbations with bounded shear and no control of their derivatives in the rescaled variable.

Fix an angular order $m\ge12$. We will choose a positive integer $p$ and approximation order $n=p+4$ depending on $m$, the fixed smooth terminal profiles and uniform bounds for the small geometric inputs in (1). Neither depends on $\epsilon$ or on the norm of $Y_0$. Choose the differentiability budget and the thresholds in SP-002, SP-005 after these integers, then fix the background. All remaining smallness requirements on $R$ may depend on the fixed background and on $\|L_0\|$. Let $\Delta$ mean exact minus approximate, with the same initial frame. Assume provisionally
\[
 \|\Delta U(\tau,z)\|_{H^{m-1}}\le d
 \tag{14}
\]
for the collection of all fields in (9)–(11) and $\ell,W,e$. In particular the frames and the inverses of $e$ are uniformly bounded and $q$ is comparable with $\mu$.

Put
\[
 f=1+d/q,\qquad g=dq+d^2=dq f.
\]
Here $q$ is the exact lapse squared. In the following table each multiplier is applied to the indicated equation for the difference after commuting up to $m$ angular derivatives in the fixed bundle. Use a further numerical factor $1/2$ in the two trace-free curvature tensor energies. A dash means no equation in that direction is being used for that field.

| Unknown | $\tau$ multiplier | $z$ multiplier |
|---|---:|---:|
| $H_4$ | $f$ | — |
| $B_4$ | $g$ | $g$ |
| $P_c$ | $d/q$ | $f$ |
| $B_3$ | $dq$ | $1$ |
| $H_3$ | — | $1$ |
| $Y,Q$ | — | $f$ |
| $\bar A,\bar E,V$ | $1$ | — |
| $E,\bar V,\ell,W,e,\Gamma,M$ | — | $1$ |

Write $\mathcal E_\tau,\mathcal E_z$ for the resulting sphere energies and $\mathcal S=\mathcal E_\tau+\mathcal E_z$. Their sum controls squared angular $H^m$ norms with weights comparable to
\[
 H_4,P_c,Y,Q:\ f,\qquad B_4:\ g,\qquad
 \text{all others}:\ 1 .
 \tag{15}
\]
Weights inside estimates may be replaced by the corresponding functions of $\mu$ in place of $q$. Principal cancellation uses the exact functions of $q$. Since $d\le R^{3\kappa/2}$ and $\mu\ge R^{2\kappa}$, we have $q\gtrsim d^{4/3}$ and
\[
 1\le f\lesssim d^{-1/3},\qquad d\le\sqrt g\lesssim1,\qquad
 q\sqrt f\lesssim1,\quad d\sqrt f\lesssim1,\quad dq\sqrt{f/g}=\sqrt{dq}.
 \tag{16}
\]

**Bounds for the approximate coefficients.** Through $m+1$ angular derivatives the approximate fields are bounded by a quantity of the form
\[
 C_0+C_\epsilon r^\kappa.
 \tag{17}
\]
This remains true after multiplying $Y^a,Q^a,P_c^a,H_4^a$ by $\sqrt f$ as a scalar norm weight. The constant $C_0$ is independent of the background and of $p,n$ for fixed $m$ and bounded terminal profiles $P$. First all positive powers of $d$ are $O_\epsilon(d)$ after truncation before weighting. Even $C_\epsilon d\sqrt f$ tends uniformly to zero as $R\to0$. At order zero the fixed incoming fields are uniformly bounded, and $\mu\sqrt f\lesssim r^\kappa$. The large $Y_0$ is always multiplied by $\mu$. For the pulse in (13), write $t=T-\tau=\log(r/R)$. Its unweighted norm is $O_\epsilon(R^{\kappa/8})$, while
\[
  \sqrt{d/\mu}\,a_R=e^{-(1/2+\kappa)t}.
\]
Thus the rough uniform $e^{t/8}$ bound following (5) suffices for the extra weight. The $L_0$ term has the additional small ratio $R^{2\kappa}/a_R$. For $P_c$ use Gauss and curl, giving terms of types $q(K_h,D_xE),\,Y\bar Y,\,Q\bar Q$. For $H_4$ use $-\partial_zY$ at order zero. The $V$ equation at order zero is damped by one and has sources bounded by $C_\epsilon(\mu+R^{\kappa/8})$, giving the same bound on its solution. The two Codazzi equations and incoming shear transport give (17) for the remaining curvature variables. These arguments hold also for the exact fields through $H^{m-1}$ using (14) and (16). Any fixed polynomial in bounds of type (17) is again of type (17), with enlarged constants. In particular the possibly large part is integrable in $\tau$ at fixed $\epsilon$. There is no assumption $C_\epsilon\kappa\ll1$.


**Differential inequality.** With changed constants of type (17),
\[
 \partial_\tau\mathcal E_\tau+\partial_z\mathcal E_z
 \ \le\ (C_0+C_\epsilon r^\kappa)\mathcal S+C_\epsilon d^{2n-1}.
 \tag{18}
\]
Treating $q$ as a constant of order one in the third curvature pair would give a different, uncontrolled estimate. Here are details of the argument.

1. Subtract the equations with the exact differential operator on the left. All products of coefficient differences with derivatives of approximate fields use the $m+1$ bound just obtained. Commute fixed angular derivatives before multiplication by weights. In each pair the scalar factors of the two principal angular inner products agree, successively $g,g,d,dq$. Integration by parts on the sphere cancels derivatives of order $m+1$. The derivative of the remaining coefficient, including the frame and measure, is bounded by its scalar factor times (17) because $d_x\log q=2d_x\ell$. The same bound applies to logarithmic derivatives of every nonzero multiplier along the direction of its equation, using $X\log q=-4\bar V$, $\partial_z\log q=-4d V$ and $Xd=d$. The transport divergence is controlled by one derivative of $W$.
2. For the commuted equations use the elementary angular product bound
\[
 \|FG\|_{H^m}\lesssim\|F\|_{L^\infty}\|G\|_{H^m}
               +\|G\|_{L^\infty}\|F\|_{H^m}
\]
and its commutator form for $[D^j,F]\partial_x G$, bounded for $j\le m$ by $C(\|F\|_{C^1}\|G\|_{H^m}+\|F\|_{H^m}\|G\|_{C^1})$. These follow by the Leibniz rule and Sobolev interpolation on the fixed compact sphere. Treat the exact coefficient as approximate plus difference in the second term of the commutator, using (14) for the low norm of a difference. All commuted advections have the same field weight on both sides. If all derivatives fall on $W$ or $M$ then a differentiated field with a large multiplier is controlled at low order with its $\sqrt f$ weight from (17). The principal source coefficients relative to their partners, in row order of the Bianchi table, are bounded by
\[
 dq\sqrt{f/g},\quad \sqrt{g/f},\quad \sqrt{g/f},\quad
 dq\sqrt{f/g},\quad q\sqrt{d/q},\quad d/\sqrt f,\quad
 \sqrt{dq},\quad dq .
\]
Here the fifth row uses $B_3$ with weight one from the sum of the two fluxes. These quantities are bounded by (16). The bounds also cover derivatives of $q$ by extracting the factor $q$ from its logarithmic derivatives. If all derivatives instead hit a coefficient difference, the adjacent approximate field or low-order difference is bounded in the indicated norm, and the same ratios suffice. No derivative of $\Gamma$ or $M$ beyond order $m$ occurs.
3. In the algebraic terms of the Bianchi table the potentially large multipliers occur on $H_4$ and $P_c$. For $\bar Y H_4$ in the $z$ equation of $P_c$, the $\sqrt f$ weight can be placed entirely on $H_4$. For $Y H_3$ in its $\tau$ equation one places $\sqrt{d/q}\le\sqrt f$ on $Y$. Terms $L H_4,L P_c,d L'P_c$ are treated with the same rule. When the differentiated difference is in the other factor, (17) supplies exactly that weighted bound for the undifferentiated field. In $dY P_c$ either weighted factor suffices. Couplings from $B_4$ to the unweighted $B_3$ equation have coefficient $d$, and $d/\sqrt g\le1$. The remaining $U$ terms have the ratios already bounded in step 2. For (10) the only unscaled forcing of a weight-$f$ field is $H_4$ in the $Y$ equation. Factors of type $d V A$ cost at most $d\sqrt f$. In (10)–(11) every occurrence of $B_4$ is multiplied by $d$. All other fields in these equations have weight at least one in (15). This accounts also for the normal connection products in (11).
4. The residuals are $O_\epsilon(d^n)$ in $H^m$, and the largest squared norm weight is $O(d^{-1/3})$. Apply the quadratic inequality to bound their contribution by $\mathcal S+C_\epsilon d^{2n-1}$. This proves (18). All constants above were obtained from a fixed number of low-order bounds (17). Contributions from the higher formal coefficients were absorbed by taking $R$ smaller after fixing $p,n$.

**Integration and pointwise recovery.** Choose $p\ge4$ strictly larger than the uniform part of the constant in (18) and that in the incoming transport estimate below, plus two. Enlarge $C_\epsilon$ to cover both estimates. Multiply (18) by
\[
 w=d^{-2p}\exp\left(-A_*z-2C_\epsilon\int_0^\tau e^{-\kappa s}\,ds\right),
 \qquad A_*> 2(C_0+C_\epsilon+1).
\]
Then $\partial_\tau(w\mathcal E_\tau)+\partial_z(w\mathcal E_z)+w\mathcal S\le C_\epsilon w d^{2n-1}$. On each past rectangle $[0,t]\times[0,y]$, $w$ is between two fixed positive multiples of $d^{-2p}$, independent of $T$. The integrated right side is bounded by $C_\epsilon\int_0^t d^{2n-1-2p}\,d\tau\le C_\epsilon$ because $Xd=d$ and $n=p+4$. The initial energies obey the same bound by SP-005. Thus
\[
 \int_0^y\mathcal E_\tau(t,z)\,dz\le C_\epsilon d(t)^{2p},\qquad
 \int_0^t d(s)^{-2p}\mathcal E_z(s,y)\,ds\le C_\epsilon .
 \tag{19}
\]

At fixed $\tau$ integrate all variables with a $z$ equation in $H^{m-1}$ from $z=0$. Their angular sources are controlled by $\sqrt{\mathcal E_\tau}$ in $L^2_z$ because $1/\sqrt f$, $dq/\sqrt g$, $d/\sqrt{d/q}$ and $dq/\sqrt{dq}$ are bounded in the four rows respectively. Every variable without a $z$ equation has $\tau$ weight at least one. All remaining algebraic terms involve variables of this $z$ group or terms just bounded, with bounded coefficients by (14). There is no derivative in $z$ on the right. Grönwall on $[0,1]$ yields an unweighted $H^{m-1}$ error at most $C_\epsilon d(\tau)^p$ for the entire $z$ group.

The variables with no $z$ equation are $H_4,\bar A,\bar E,V$. For $H_4$ the angular derivative of $B_4$ is multiplied by $dq$, and $dq/\sqrt g$ is bounded. All forcing terms involving the $z$ group are bounded by a factor of type (17) times $\sqrt{\mathcal E_z}$, since $B_4$ only enters with $dq$ in the $H_4$ equation. Integrate this transport group at fixed $z$ in $H^{m-1}$, commuting the fixed angular derivatives at that order. The Grönwall kernel is at most $C_\epsilon e^{C_0(t-s)}$, using (17) for the low-order coefficients, and (14) for their differences. By the second bound in (19) and Cauchy–Schwarz, the contribution of the forcing to the error is at most
\[
 C_\epsilon\left(\int_0^t e^{2C_0(t-s)}d(s)^{2p}\,ds\right)^{1/2}
 \le C_\epsilon d(t)^p .
\]
The initial contribution is at most $C_\epsilon e^{C_0t}\delta^n\le C_\epsilon d(t)^p$. Thus on every smooth past rectangle
\[
 \|\Delta U\|_{H^{m-1}}\le C_\epsilon d^p .
 \tag{20}
\]
For $R$ small this improves (14) by a factor at least four. The order choices are noncircular. The constants needed for $p$ come only from estimates of fixed order $m$ on the leading fields, the frame, the uniform terminal profiles and a unit margin in (14) and the higher coefficients. Large constants depending on the fixed background are absorbed by the integrable coefficient in (17), a fixed exponential in $z$, or the final choice of $R$.


## SP-007. Reaching the full strip

**Status.** Continuation argument for the preceding smooth a priori estimate and a finite-regularity approximation argument. Uses only smooth characteristic local existence in the form of RSR exterior Theorem 2.3 (Rendall and Luk), on fixed compact segments. No uniform lower bound for the lifespan supplied by that theorem is needed.

First suppose the data on the two segments are smooth, or smooth approximations as specified below. Start on the two strips supplied by smooth local existence. For the data (8), the constraints and the Gaussian and Codazzi identities give the small initial errors used in SP-005 along the two axes. For clarity, on $\tau=0$ the additional fields $E,\ell,W,e,\bar V$ are computed from the first group of (12) and the $\partial_z\bar V$ equation. The fields $\Gamma,M$ are obtained by (11). The remaining $H_3$ on that axis is obtained from its $z$ Bianchi equation. The same ODE argument gives $O_\epsilon(\delta^n)$ errors in these fields at least through $H^{m-1}$. On $z=0$, $H_4$ and $V$ can alternatively be integrated using their $\tau$ equations. The first strip in $\tau$ starts the bootstrap on $0\le z\le1$ by continuity and smallness at $\tau=0$. Estimate (20) prevents a first loss of (14) anywhere on a full past rectangle.

Here is a smooth continuation criterion at fixed $R$. Write $t_*$ for a putative upper endpoint of full rectangles $[0,t]\times[0,1]$, $t<t_*$. All powers of $d,q$ are now bounded above and below by positive constants which may depend on $R$. Bounded $H^{m-1}$ angular norms and frame nondegeneracy give bounds for every higher angular order of a smooth solution up to $t_*$. Indeed repeat the energy estimate for the fields themselves at the higher order, with the same positive multipliers. The tame commutator and product estimates in step 2 of SP-006 are linear in the top norm with bounded low coefficients. Exponential damping $e^{-C(\tau+z)}$ with a constant depending on the order and on $R$ suffices in both directions. Integrating gives the two fluxes, and the pointwise argument after (19) bounds the fields one angular order lower. Smooth data supply as many extra derivatives as needed. This also proves uniqueness of smooth solutions on common rectangles by the zero-order difference estimate, since the constraints determine the initial values for each flux.

Mixed normal derivatives are bounded by induction. At order $j$, derivatives containing an evolution derivative of that field follow directly from the equations, using at most one additional angular derivative at normal order $j-1$. For pure $\partial_z^j$ derivatives of the fields having only a $\tau$ equation, commute that derivative into their $\tau$ equations and integrate from $\tau=0$. The only angular principal source of this group is $dq\,D_xB_4$ and $\partial_z^j B_4$ has already been computed. The other top pure $z$ derivatives enter linearly with bounded coefficients. The same argument for pure $\partial_\tau^j$ derivatives of the fields with only a $z$ equation uses the $z$ equations from $z=0$. The principal angular source for $H_3$ uses $B_3$, which has a $\tau$ equation, and the other equations in this group are algebraic in their sources. Terms involving $\partial_\tau^j W$ from commuted advections, whenever needed, multiply known lower-order derivatives. This induction also works with a finite reserve of angular derivatives, losing at most two angular orders per normal order by applying the product estimates on each sphere. For the uniform low-order compactness step below, take $m$ large enough for the desired number of normal derivatives.

Consequently the metric extends smoothly to $\tau=t_*$, all one-sided derivatives have limits there and the limit data are nondegenerate and satisfy the constraints. The existence of these limits follows by the fundamental theorem of calculus from the bounds one order higher. Apply the same smooth two-strip local theorem to the entire new outgoing segment $\tau=t_*$ and the remaining part of $z=0$, with the limiting corner torsion. This provides a positive additional width in $\tau$ for all $0\le z\le1$. To check smooth matching, all traces at $\tau=t_*$ agree by the triangular outgoing equations and the angular curvature identities, followed by the $H_3$ transport. Higher $\partial_\tau$ jets agree inductively by the preceding calculation of pure derivatives with initial values on $z=0$. This contradicts $t_*<T$. The same argument up to the last face includes its one-sided regularity.

For finite regularity, fix $R$ first. Approximate the initial metrics, lapse and shift and corner tensors by smooth ones in the requisite finite-order norms. The following explicit procedure respects the constraints.

* On $H$ approximate $h_0$, $B$, $\ell_0$ smoothly. Write the new scaled metric as $\lambda^2\tilde h$ with the chosen smooth $\tilde h$ independent of $\tau$, and set $\lambda=1$ initially. In mixed indices the trace-free part of $\bar A$ is the trace-free part of $\frac12\tilde h^{-1}\mathcal L_{\tilde B}\tilde h$, independent of $\lambda$. The incoming Raychaudhuri equation in (10) is a scalar ODE along the new generators for $\bar Q$. Give it the smooth corner value close to $-2+D$ and solve $2X\log\lambda=\bar Q+2-\operatorname{div}_{\tilde h}\tilde B$. Ordinary continuous dependence on a fixed compact interval gives positivity and convergence to the original fields as the smoothing is removed.
* On $C$ use the resulting corner metric and smoothed lapse, smooth the prescribed trace-free frame data using the positive isometry between nearby corner metrics, and solve the two ODEs in SP-003 with smoothed corner $Q_0$. Choose the common corner torsion by smoothing. Compute the constraints on both faces. On $H$ the incoming Ricci equation for $E$ is linear along the generators with known geometry. The incoming equations for $Q,Y$ are then linear in that order. Codazzi, Gauss, curl and incoming shear transport give $B_4,B_3,P_c,H_3$. On $C$ use the preceding outgoing hierarchy. Every step is continuous at the required orders with the fixed derivative reserve, on this fixed compact rectangle.

These approximations need not retain the self-similar form. Compare their smooth developments with the same formal fields computed for the given data. The equations of SP-004 are exact for each approximation. The residuals of SP-005 remain unchanged. Choose the smooth approximations sufficiently close, depending on $R$, that the additional errors on both axes are at most $\delta^{n+2}$ in all orders used in (18)–(20). For varying initial frames identify the screen bundles by the corner isometry and use the corresponding $z=0$ orthonormal frames smoothly converging to the given ones. The resulting frame connection errors on $z=0$ tend to zero as well. This starts the same bootstrap and gives (20) uniformly. In particular no formal expansion for smoothed nonsimilar incoming data is invoked.

With $R$ fixed, the uniform low-order angular bounds and the normal-derivative induction give compactness through at least $C^2$ on the closed strip for $m\ge12$ and the data regularity above. More generally take $m\ge 2j+10$ for $C^j$ compactness. Pass to a subsequence and obtain a classical vacuum metric attaining the required data. Inequality (20) passes in lower angular orders, or at order $m-1$ by weak lower semicontinuity on each sphere. This proves local existence up to the prescribed terminal scale under the stated trace and regularity hypotheses. It is a two-segment characteristic result. A theorem embedding this solution into an entire development of a complete cone would still need its own hypotheses.


## SP-008. A terminal expansion profile and a coordinate trapped sphere

**Status.** Consequence of SP-007. This is a local assertion for the stated trace and seed hypotheses. The angular tensor bundle has no need for a nowhere-zero global section.

Let $t=T-\tau$, $\varrho=e^t=r/R$, $\mu_R=R^{2\kappa}$, $d_R=R^{3\kappa/2}$. Define
\[
 m_z=\int_0^z|P(y)|^2\,dy,\qquad
 M_t(z,x)=J_t(x)\,m_z(F_t x).
\]
On each fixed $0\le t\le L$ and uniformly for $0\le z\le1$, in the fixed sphere norm through any prescribed finite number of angular derivatives by choosing $m$ sufficiently large,
\[
 \frac{Q}{\mu_R}=e^{2\kappa t}Q_0-e^{-t}M_t(z,\cdot)+o_{R\to0}(1),
 \qquad
 \bar Q=-2+D+o_{R\to0}(1).
 \tag{21}
\]
In fact $\ell,h,W,E,\bar E,\bar A$ all differ from the traces (1) by $O_\epsilon(d)$ by (12), (13) and (20). The first equation of (10) with the lapse derivative is exactly
\[
 \partial_z(Q/q)=-\frac d q\left(Q^2/2+|Y|^2\right),\qquad
 Q/q|_{z=0}=e^{-2\ell_0}Q_0.
 \tag{22}
\]
Here $Y/a_R=\mathcal T_t P+o(1)$ and $Q=O_\epsilon(\mu+d)=o(a_R)$ by the formal approximation. Since $d_Ra_R^2=\mu_R$, the $Q^2$ and lower order terms in (22) are negligible in (21). The area Jacobian occurs in $M_t$ with a positive power because the energy target is prescribed at the terminal time. At $t=0,z=1$, $m=4$ gives $Q/\mu_R=Q_0-4+o(1)$, strictly negative on every generator. The incoming expansion has the sign of $-2+D+o(1)$ and is negative as well. Thus $u=-R,\ v=\delta$ is a closed strictly trapped coordinate sphere. If an interior sphere is preferred use the same strict inequalities for $t>0$ sufficiently small and $z<1$ after the profiles vanish. This avoids any need to deform the sphere by an angularly varying graph.

For $m=4$ and background geometry sufficiently close to round, (21) is positive at $t=\log 4$, $z=1$, because $J_{\log4}=1+o_{\epsilon\to0}(1)$. Between the cuts there is an explicit bounded annulus in the rescaled incoming cone on which the expansion changes sign. This last assertion alone is not a MOTS existence proof.

