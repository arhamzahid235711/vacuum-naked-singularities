# GC-008. The first magnetic obstruction is removed by a quadratic control

**Claim and status.** This is a proof of the higher-order endpoint step for every fixed $6\le p\le37$, conditional on the affine jet transport (JT), early inverse (OP), regularization by a small constant boost (NE), and lower linear calculation (HZ and the regular radial calculation of TJ) in the manuscript. Only the derivatives through the fixed order $p$ are asserted. The order of smallness can depend on $p$. The construction takes place at the matched horizon and preserves the weak topology of VC. It does not control the mass or asymptotic slope. This proof is self-contained for the new mixed variation. No novelty claim has been checked. An optional exact arithmetic check is in kk.py and kk-check.txt.

Normalize $2M=1$. The affine parameter along the round Schwarzschild horizon is $s=e^{\nu/2}$, with final cut $s=2$. In the chart of JT set $r=1-sw$. Thus $g_{\nu r}=1$, $g_{rr}=g_{ra}=0$ and at $r=1$ the incoming tangent is $\bar L=-s\partial_r$. Write $x=r-1$, $D=s\partial_s=\partial_t=2\partial_\nu$ at fixed $r$, with $t=\log s$. All equations below concern finite Taylor coefficients in $x$ at zero, not convergence of radial power series. The conventions for signs of $F$ may be reversed in both input and output without affecting the coefficient.

## 1. Reduction to one finite-dimensional equation

Let $\mathcal G$ be the endpoint residual at the late stage of NE. Its arguments include the small boost parameter $\lambda$, the late conformal seed $k(s,\omega)$, and the cut function $f$. The background at $\lambda=0$, $k=f=0$ is the unit Schwarzschild horizon on finite $s>0$. At this parameter the incoming tensors at the bifurcation cut $s=0$ vanish, regardless of the earlier nonsymmetric controls, because their prescribed powers of $\lambda$ are positive. The optics and torsion are propagated backwards from the same round terminal values. Thus the late endpoint equations at $\lambda=0$ are equivariant under the entire orthogonal group of $q$, including inversion and reflections. This is a statement only at $\lambda=0$. It does not require symmetry of any positive-boost solution.

Take a right inverse for the moments of the seed of orders $0,\ldots,p+1$, using a common compactly supported smooth scalar bump times a polynomial and its positive definite Gram matrix. The diagonal multiplier at the magnetic mode of degree $\ell$, $n=\ell(\ell+1)$, for the moment of order $j+1$ is, up to nonzero factors, $n(n-2)-3(j+2)$. This is the finite triangular calculation of TJ. The first zero is at $\ell=2$, $j=6$, and the next is at $\ell=3$, $j=38$. The electric multipliers are nonzero. At the displayed range of $p$ omit the $F_2$ component in the domain moment of order seven and the $F_2$ component of the order-six incoming curvature derivative $A_6$ in the target. Here $F_\ell(Y)=\mathcal D{}^*dY$ for a degree $\ell$ scalar harmonic, and $E_\ell(Y)=\mathcal DdY$. Write $\mathcal F_2$ for the corresponding five-dimensional magnetic tensor space and use its round orthogonal projection.

The resulting derivative in the retained moment variables and graph is a Banach isomorphism. Use the same Sobolev levels as JT with $m\ge2p+10$, seed moments and graph in $H^m$, incoming second form in $H^{m-2}$ and incoming curvature derivative of order $j$ in $H^{m-4-2j}$. Lower blocks are HZ. Beyond them the fixed finite row estimates of TJ are unchanged by removing the one vanishing block. Off its finite exceptional set the diagonal multipliers are bounded below in modulus by $c_p n^{j+2}$, by the diagonal product and same-sign recurrence of TJ, after changing the constant to include the finite low modes. The graph variation of all incoming extreme curvature derivatives is zero, and the graph contribution to the second form is electric. The remaining triangular rows are bounded by JT. The omission is made using the output $A_6$ itself, before any subtraction depending on lower outputs.

Allow additional finite-dimensional kernel seeds with all moments through degree $p+1$ zero. Apply the ordinary Banach implicit function theorem to solve the retained equations near the background, leaving a smooth map $\mathcal R$ from the boost and these kernel parameters to $\mathcal F_2$. Derivatives of the solved controls in the kernel directions vanish at zero by triangularity. At $\lambda=0$ the solution of the retained equations, and hence $\mathcal R$, commute with the orthogonal transformations preserving the chosen seed family. Equivalently use all rotations of the finitely many kernels when forming this statement. All differentiations in the following sections are at this zero-boost point.

The mixed variation computed below is that of **the reduced map**, so second-order corrections to the lower rows are included. In particular a bare projection of the uncorrected $A_6$ would in general give a different number.

## 2. Two real profiles with exact moment conditions

Take $m_0=p+2$ and $\mathcal P(D)=\prod_{i=1}^{m_0}(D+i)$. Choose a real nonzero $C_c^\infty$ bump $\eta$ in a short interval of $(0,\log2)$ and a shift $a>0$ so that the interval and its translate are disjoint and both lie strictly inside that interval of log times. Put
\[
 E_N(t)=N^{-m_0}\mathcal P(D)(\eta(t)\cos(Nt-m_0\pi/2)),\qquad
 H_N(t)=N^{-m_0}\mathcal P(D)(\eta(t)\sin(Nt-m_0\pi/2)).
\]
Use
\[
 e(t)=E_N(t)+E_N(t-a),\qquad
 h(t)=H_N(t)-H_N(t-a).
\]
Each profile has all stated moments zero, since
$\int_1^2 s^j e(\log s)\,ds=\int_0^{\log2} e^{(j+1)t} e(t)\,dt$
and the factor $D+j+1$ annihilates this moment by integration by parts. The same holds separately on each support interval. Moreover
\[
 \int_0^{\log2}e\,Dh\,dt=0 .
\]
For later use put $\langle b\rangle=\int_0^{\log2}\exp(8t)b(t)\,dt=\int_1^2 s^7 b(\log s)\,ds$. Then
\[
 \langle e\,Dh\rangle
 =\frac{N}{2}(1-\exp(8a))\int_0^{\log2}\exp(8t)\eta(t)^2\,dt+O(1).
\]
Indeed the first terms of $E_N,H_N$ are $\eta\cos Nt,\eta\sin Nt$ with uniform $O(1/N)$ errors and differentiated errors $O(1)$. Integrate the remaining double frequency by parts. Throughout the proof $N$ is eventually fixed and finite. These estimates are used only on the mixed derivative, not as uniform nonlinear existence estimates.

For the mixed calculation take the common real scalar harmonic $Y=P_2(z)=(3z^2-1)/2$ in $z=\cos\theta$ and set $A=1-z^2$, $q=A^{-1}dz^2+A\,d\varphi^2$. Choose the orientation with $\star dz=A\,d\varphi$. The nonzero entries of these angular tensors are
\[
 E_{zz}=3,\qquad E_{\varphi\varphi}=-3A^2,\qquad
 F_{z\varphi}=F_{\varphi z}=3A .
\]
The electric variation of the seed is $e E_2(Y)$ and the magnetic one $h F_2(Y)$. Their mixed curvature and metric variations below mean the derivative $\partial_\epsilon\partial_\delta|_{0}$ of the family with seed $\epsilon e E+\delta h F$ including the implicitly solved second-order controls. No factor $1/2$ is used.

At $r=1$ the prescribed conformal representative is the exponential of the seed. The two matrices $q^{-1}E,q^{-1}F$ anticommute and have trace-free product. The bare mixed variation of this exponential vanishes. Raychaudhuri has zero mixed source by the same orthogonality, so the bare mixed determinant variation vanishes as well. The first torsions vanish off the profiles. The bare mixed derivative of the torsion equation on the initial face has only angular coefficients times $eDh$ or $hDe$ as sources in $t$. Both have zero integral by construction. Thus the mixed torsion is zero before the first support and after the last. Any second-order correction to the seed is compactly supported and enters linearly here. It produces no initial change either. The starting incoming jets all have zero variations at $s=0$ by the boost. Consequently the first and mixed jets on the preprofile part through $s=1$ agree with Schwarzschild, by uniqueness of the outgoing transport hierarchy. This justifies zero initial terms in all integrations below. It is important to impose the unweighted cancellation, or else to include the earlier torsion in this step.

Axisymmetry holds for the jets at $\lambda=0$ in this calculation. It follows either from the equations or from equivariance of the retained inverse. Under azimuthal reflection only the magnetic input changes sign. The mixed perturbation is therefore odd under this reflection and at linear level in the mixed unknowns contributes only to metric components with a single $\varphi$ index. The angular basis in these formulas is fixed by the original horizon coordinates. Even if positive-boost spacetimes are not axisymmetric, all identities below apply to the limiting jets. Indeed the Ricci equations and their finitely many differentiated identities hold at positive boost using smooth realizations. Passing to the zero-boost jets by JT preserves the identities. At zero boost the $\partial_\varphi$ derivatives of those metric jets vanish. One may take all needed extra finite jet orders before the limit, with smooth finite harmonic seeds, as in the direct radial calculation of TJ. The mixed correction can also be treated after differentiation, as a separate linearized solution. No common open spacetime of uniform width or nonlinear solution-map differentiability is required.


## 3. An exact axial vacuum identity

Use the Killing field $\partial_\varphi$ away from the poles. Write
\[
 g=g_3+\Lambda(d\varphi+a\,dz+b\,d\nu)^2,\qquad
 g_3=2d\nu\,dr+H\,d\nu^2+2B\,d\nu\,dz+Q\,dz^2 .
\]
All $H,B,Q,\Lambda,a,b$ here are full coefficients, not variations. Define $K=Q^{1/2}\Lambda^{3/2}$ and $T=\Lambda^{3/2}/Q^{1/2}$. Vacuum gives
\[
 \begin{aligned}
 \partial_r(Kb_r-TB a_r)+\partial_z(Ta_r)&=0,\\
 \partial_\nu(Ta_r)+\partial_r[T(a_\nu-b_z-Ha_r+B b_r)]&=0,\\
 \partial_\nu(Kb_r-TB a_r)-\partial_z[T(a_\nu-b_z-Ha_r+B b_r)]&=0.
 \end{aligned} \tag{1}
\]
These identities follow from $\nabla_\mu(dX^\flat)^{\mu\beta}=0$ for a vacuum Killing field $X$, directly by the Ricci commutator and the Killing equation. Here $X^\flat=\Lambda(d\varphi+a\,dz+b\,d\nu)$. For contravariant components with both indices in $\nu,r,z$, only the two-form $\Lambda\,d(a\,dz+b\,d\nu)$ raised in $g_3$ contributes, because the raised vertical covector is proportional to $X$. The volume density is $\sqrt{Q\Lambda}$. The inverse three-metric has $g_3^{\nu r}=1$, $g_3^{rr}=B^2/Q-H$, $g_3^{rz}=-B/Q$, $g_3^{zz}=1/Q$, $g_3^{\nu\nu}=g_3^{\nu z}=0$. Substitution gives (1), with an irrelevant overall sign in the first line. These are algebraic differential identities, valid also at the level of the limiting jets as in §2.

To first order in the electric perturbation write
\[
 H=-D_0+\epsilon f_0Y,\quad B=\epsilon\,3z b_0,\quad
 Q=r^2 A^{-1}\{1+\epsilon(T_0Y+3kA)\},\quad
 \Lambda=r^2 A\{1+\epsilon(T_0Y-3kA)\},
 \qquad D_0=1-1/r.
\]
The subscript $0$ here denotes an electric coefficient in the first variation. It is unrelated to an $x$ coefficient. The magnetic variation has
\[
 a=\delta\,3l,\qquad b=\delta\,3z j .
\]
The corresponding first magnetic angular metric coefficient is $r^2 l F$, and the $\nu$-angular coefficient is $r^2j\,\star dY$. In particular $k|_{r=1}=e$, $l|_{r=1}=h$. The mixed potential coefficients $\chi,\psi$ are defined as the $F_2$ projections of the mixed derivatives of $a,b$ respectively, namely
\[
 \chi=\frac{\int_{-1}^1 A^2\,\partial_{\epsilon\delta}a\,dz}{3\int_{-1}^1 A^2\,dz},
 \qquad
 \psi=\frac{\int_{-1}^1 z A\,\partial_{\epsilon\delta}b\,dz}{3\int_{-1}^1 z^2 A\,dz}.
\]
At linear order these are exactly the angular coefficients because the potential harmonics are $P_\ell''$ and $P_\ell'$, orthogonal with weights $A^2$ and $A$ respectively. At mixed order the definition incorporates the product from dividing metric components by $\Lambda$. In particular at the horizon $\chi$ is not just the mixed coefficient of $g_{z\varphi}$.

The linear coefficient changes of $K,T$ relative to their backgrounds $r^4A,r^2 A^2$ are respectively
\[
 2T_0Y-3kA,\qquad T_0Y-6kA .
\]
Project the mixed first equation of (1) by integrating against $z/(3\int z^2 A)$, and the second by integrating against $1/(3\int A^2)$. Integrations here are in $dz$ from $-1$ to $1$. The boundary terms vanish by regularity at the poles and the indicated factors of $A$. Use $\int A^2=16/15=4\int z^2 A$, $-(A^2)'=4zA$. The normalized means of $Y,A$ with weights $z^2 A$ are $1/7,4/7$, and with weights $A^2$ are $-2/7,6/7$. This gives
\[
 \begin{aligned}
  \partial_r(r^4\psi_r+\mathfrak q)&=4(r^2\chi_r+\mathfrak s),\\
  \partial_\nu(r^2\chi_r+\mathfrak s)
    +\partial_r\{ r^2(\chi_\nu-\psi+D_0\chi_r)+\mathfrak t\}&=0, \tag{2}\\
  \mathfrak q&=r^4 G j_r-\tfrac{12}7r^2 b_0 l_r,\qquad
  \mathfrak s=r^2 J l_r,\\
  \mathfrak t&=r^2\{J(l_\nu-j+D_0l_r)+\tfrac27 f_0l_r+\tfrac37 b_0j_r\},\\
  G&=(2T_0-12k)/7,\qquad J=(-2T_0-36k)/7 .
 \end{aligned}
\]
For example the $B b_r$ projection has factor $3\int z^2A^2/\int A^2=3/7$, and the $B a_r$ projection factor is four times that. This gives the signs and normalizations independently of any twist-potential convention.

At $r=1$ we have $H=B=b=0$ exactly. The third line of (1), projected against $z/(3\int z^2 A)$ at this cut, gives
\[
 D(\psi_r+\mathfrak q)+4(D\chi+J\,Dl)=0 .
\]
Here $J=-36e/7$, and the transverse angular shift derivative has vanishing projected value at the terminal cut because the torsion is prescribed to be zero and all seeds vanish near the cut. The conformal data also give $\psi|_{r=1}=0$ and
\[
 \chi(t,1)=k_c(t)+\tfrac{18}7 e(t)h(t),\quad
 (\psi_r+\mathfrak q)(t,1)=-4\chi(t,1)-\tfrac{144}7\int_t^{\log2} e\,Dh\,du . \tag{3}
\]
Here $k_c$ denotes the unknown mixed magnetic quadrupole coefficient of the second-order correction to the seed. In the integral the functions are evaluated at $u$. The extra product in $\chi$ arises from $a=g_{z\varphi}/\Lambda$ and the electric fractional change $-3Ae$ in $\Lambda$ at the horizon. This term has mean coefficient $3\cdot6/7$. Equation (3) is the source of the leading quadratic response. Dropping the history of the angular connection would change the result.

## 4. Bounds for the first radial variations

All bounds in this step refer to the finite coefficients required for (2), through $x^8$ for $k,l$ and to the corresponding orders for the other fields. Write $[u]_i$ for the $x^i$ coefficient in this section. The direct linearized Ricci equations of TJ read, with $P=r(r-1)$,
\[
 (r^2(T_0)_r)_r=0,\qquad
 (b_0)_{rr}-2b_0/r^2=4k_r+(T_0)_r,\qquad
 (b_0)_r=r^2 Dk_r+r Dk+(P k_r)_r .
\]
The same equations hold for $l$ and $r^2 j$ instead of $k,b_0$, with $T_0=0$ in that parity. The boundary values of $b_0,r^2j$ are zero and their $r$ derivatives are $-4e,-4h$ at $r=1$. Indeed the affine equation gives first torsion $-\operatorname{div}(eE)/2=2e\,dY$ and similarly $2h\,\star dY$, and $g_{\nu a,r}=-2z_a$ from JT. The determinant variation vanishes at $r=1$, and HZ gives the change $-48\int_1^s e\,ds$ in $\operatorname{tr}N$ on this harmonic. On the other hand this change is $-s(T_0)_r(t,1)$. Therefore
\[
 T_0=\alpha(t)D_0,\qquad (D+1)\alpha=48 e
\]
with zero initial data. In particular $\alpha=O(1/N)$ and $D\alpha=O(1)$ uniformly by a single integration by parts.

For the electric $f_0$ the remaining equation needed is
\[
 r^2(f_0)_r=6b_0+(r^2-1)\partial_\nu\alpha+\alpha D_0,\qquad f_0(t,1)=0 . \tag{4}
\]
For verification let $C^\lambda_{\mu\nu}=\delta\Gamma^\lambda_{\mu\nu}$ in the electric sector. Then $C^r_{r\nu}=(f_0)_rY/2$, $C^\nu_{r\nu}=0$, $C^A_{r\nu}=(b_0)_r\nabla^A Y/(2r^2)$, $C^A_{A\nu}=(T_0)_\nu Y$ and $C^\lambda_{\lambda r}=(T_0)_rY$. Also $C^\lambda_{rr}=0$. Substitution in the $r\nu$ Ricci variation gives
\[
 (f_0)_{rr}+2(f_0)_r/r
   =6(b_0)_r/r^2+2(T_0)_\nu/r+2(T_0)_{r\nu}+D_0'(T_0)_r .
\]
Multiplying by $r^2$ and integrating, using $(f_0)_r(t,1)=0$ from affine normalization, proves (4).

For explicit control of the frequency dependence insert the formal derivative variable $v$ in place of $D$. Let $k_i,b_i$ denote the transfer coefficients from $e$ to $[k]_i,[b_0]_i$. The first boundary values are $k_0=1,b_0^{\rm coeff}=0,b_1=-4$. For $i\ge2$ obtain $b_i$ directly by the second radial equation from coefficients of $k$ through $i-1$, lower $b$ coefficients and $[T_0]_{i-1}$. For $i\ge1$ the last radial equation is
\[
 i(v+i)k_i=i b_i-\{(2i-1)v+i(i-1)\}k_{i-1}-(i-1)v k_{i-2}, \tag{5}
\]
with negative subscripts zero. Induction gives bounded rational functions as $|v|\to\infty$, with denominators dividing $\prod_{j=1}^i(v+j)$ for $k_i$ and with $k_i=(-1)^i+O(1/v)$. The last statement follows by taking the top degree in (5). The induction for $b_i$ uses only the previous denominators, including $v+1$ from $\alpha$, so no pole is repeated. Equation (4) gives bounded transfers for $f_0$ as well. The same proof applies to $l,j$.

The transfer statement has an exact interpretation for the compact profiles of §2. All denominators cancel against $\mathcal P(D)$, giving differential operators applied to the original bump times its sinusoid. The resulting functions have zero initial data and satisfy the equations and hence are the actual variations. A transfer of order $O(1/v)$ gives a polynomial of degree at most $m_0-1$ after cancellation, and therefore an $O(1/N)$ bound with differentiated bound $O(1)$. In particular
\[
 k=e/r+O(1/N),\qquad l=h/r+O(1/N),\qquad
 Dl=Dh/r+O(1),\qquad T_0=O(1/N).
\]
All other undifferentiated first coefficients used in (2) are bounded. The same calculation shows the first fields vanish near $s=1,2$ through all the required orders. Higher derivatives of the graph or of implicit corrections do not enter these first-field estimates.

It follows coefficientwise that $\mathfrak q,\mathfrak s=O(1)$ in the needed orders. In $\mathfrak t$ the only possibly large term is
\[
 r^2J l_\nu=-\tfrac{18}7 e\,Dh+O(1).
\]
Its leading part is independent of $r$. Thus $[\mathfrak t]_i=O(1)$ for $1\le i\le8$, exactly the orders entering $\partial_r\mathfrak t$. Here a top radial derivative of $l_r$ in that term is never needed, since $D_0$ and $f_0$ vanish at $r=1$. The analogous statement for $j_r$ follows from $b_0(t,1)=0$. No uniform control of second-order corrected profiles as $N$ increases is being presumed.


## 5. The weighted compatibility equation and its coefficient

Put
\[
 X=\langle\chi\rangle,\quad P=\langle\psi\rangle,\quad
 Q_c=\langle\mathfrak q\rangle,\quad S_c=\langle\mathfrak s\rangle,\quad
 T_c=\langle\mathfrak t\rangle,
\]
using $P$ now for the integrated shift. All subscripts on these five symbols in this step denote $x$ coefficients. Formula (3) and $\int e\,Dh\,dt=0$ give
\[
 X_0=\langle k_c\rangle+\tfrac{18}7\langle eh\rangle,\qquad
 P_0=0,\qquad
 P_1+(Q_c)_0=-4X_0-\tfrac{18}7\langle e\,Dh\rangle . \tag{6}
\]
Indeed integration of the history term against $\exp(8t)$ gives $\langle e\,Dh\rangle/8$. No bound independent of $N$ for $\langle k_c\rangle$ is needed.

At $s=1$ all mixed angular coefficients vanish. At $s=2$, $[\chi]_i=0$ for $0\le i\le7$ by the retained endpoint equations. To check this, the first variations of the endpoint fields, graph and metric coefficients through order eight vanish. Thus at mixed order products of these first variations are zero. In the magnetic quadrupole the linear graph term in $N$ is zero and those in all extreme curvature derivatives are zero. Use $G_w=2N$ and successively the principal terms $-G_{w^{j+2}}/2$ of the curvature derivatives in JT. The trace and parallel-frame terms involve only lower jets. Induction gives the vanishing of the mixed magnetic metric jets up to degree seven. At the endpoint division by $\Lambda$ has no first-order cross terms to these orders, so the same holds for $\chi$. This argument also identifies the remaining coefficient of the reduced residual as
\[
 [\partial_{\epsilon\delta}\mathcal R]_{F_2(Y)}
   =-\tfrac12\,2^8 8![\chi(2,\cdot)]_8 . \tag{7}
\]
Here and below $\chi(2,\cdot)$ denotes the final $s=2$ value. The factor is from $\partial_w=-s\partial_r$ and ordinary Taylor coefficients in $x$. Derivatives of the screen frame multiply only lower-order changes or the vanishing background extreme component.

Integrating (2) using $\langle Du\rangle=[s^8 u]_{s=1}^{s=2}-8\langle u\rangle$, and noting that $\mathfrak s$ vanishes at both endpoints, gives
\[
 \begin{aligned}
 \partial_r(r^4 P_r+Q_c)&=4(r^2 X_r+S_c),\\
 -8r^2 X_r-8rX+\partial_r\{r(r-1)X_r\}
      -\partial_r(r^2P)-4S_c+\partial_rT_c
      +2^8(r^2\chi_r+r\chi)|_{s=2}&=0 . \tag{8}
 \end{aligned}
\]
The last term first enters at $x^7$, with coefficient $2^8\cdot8[\chi(2,\cdot)]_8$. For $2\le i\le8$ the first equation gives
\[
 iP_i=-\sum_{m=1}^4 {4\choose m}(i-m)P_{i-m}-(Q_c)_{i-1}
       +\frac4{i-1}\{[r^2 X_r]_{i-2}+(S_c)_{i-2}\}.
\]
Define for $1\le i\le8$
\[
 L_i=\{i(i-1)-8(2i-1)\}X_{i-1}-8(i-1)X_{i-2}
          -i[r^2P]_i-4(S_c)_{i-1}+i(T_c)_i .
\]
Use zero for all negative subscripts. The second equation at $x^{i-1}$ is
\[
 i(i-8)X_i+L_i=0\quad(i<8),\qquad
 L_8+2^8\cdot8[\chi(2,\cdot)]_8=0.
\]
Consequently (7) is $2520 L_8$.

Two very small linear recurrence calculations determine $L_8$ up to bounded terms. Set $Q_c=S_c=T_c=0$ and take initial columns $(X_0,P_1)=(1,-4)$ and $(0,1)$. The first is the unknown freely corrected moment of (6). The second is the history response.

| $i$ | $X_i$, first | $P_i$, first | $X_i$, second | $P_i$, second |
|---:|---:|---:|---:|---:|
| 1 | $-4/7$ | $-4$ | $-1/7$ | $1$ |
| 2 | $4/7$ | $48/7$ | $13/42$ | $-16/7$ |
| 3 | $-4/7$ | $-72/7$ | $-44/63$ | $272/63$ |
| 4 | $4/7$ | $100/7$ | $145/84$ | $-52/7$ |
| 5 | $-4/7$ | $-132/7$ | $-1606/315$ | $1297/105$ |
| 6 | $4/7$ | $24$ | $39379/1890$ | $-2858/135$ |
| 7 | $-4/7$ | $-208/7$ | $-17018/105$ | $13382/315$ |
| 8 | | $36$ | | $-13103/90$ |
| $L_8$ | $0$ | | $88744/9$ | |

These values follow by the two displayed recursions without any harmonic differentiation. The optional companion script verifies the entries with rational arithmetic. Since the third set of data, namely all the other sources appearing in (8) including $(Q_c)_0$, are bounded by §4 at fixed orders, linearity gives the exact leading term
\[
 L_8=-\frac{177488}{7}\langle e\,Dh\rangle+O(1). \tag{9}
\]
The entire first column vanishes at the compatibility row, even if the implicit correction grows with $N$. The second is nonzero. Equation (9) and §2 prove that
\[
 c_N=[\partial_{\epsilon\delta}\mathcal R]_{F_2(Y)}\ne0
\]
for a sufficiently large fixed $N$.

## 6. A nonsingular control and the nonlinear conclusion

Identify the real degree-two harmonics with symmetric trace-free real $3\times3$ matrices via $Y_A(n)=n^t A n$. Then $Y=P_2$ corresponds to $A_*=\operatorname{diag}(-1/2,-1/2,1)$. Vary the electric kernel $e E_2(Y_A)$ and the magnetic kernel $h F_2(Y_B)$ independently. The mixed derivative of the reduced equation is a rotation-equivariant bilinear map into the same angular degree, written via $F_2$. The degree-two representation occurs once in its tensor square. For a direct count, the complexification has torus weights $-2,-1,0,1,2$, each once. Their pair sums have weight-2 multiplicity three and weight-3 multiplicity two. Taking their difference in the decomposition into the usual integer spin representations of rotations gives one spin-2 summand. Alternatively use the elementary Clebsch–Gordan rule. The nonzero equivariant map $\operatorname{tf}(AB+BA)$ therefore spans the space. It takes $(A_*,A_*)$ to $A_*$. The actual mixed derivative is hence
\[
 c_N\,F_2\big(Y_{\operatorname{tf}(AB+BA)}\big).
\]
At $A=A_*$ the operation on $B$ has eigenvalues $1$ on the axial line, $1/2$ on the two entries coupling the third coordinate to the first two, and $-1$ on the two trace-free entries in the first coordinate plane. It is an isomorphism.

Set the electric kernel coefficient equal to $\rho A_*$ and the magnetic coefficient to $B$. At $\lambda=0,B=0$ the reduced equation vanishes for every small $\rho$ by the inversion symmetry of an electric quadrupole and the opposite parity of the magnetic quadrupole. The derivative in $B$ there is $\rho c_N$ times the displayed isomorphism, plus $O(\rho^2)$ in the fixed finite-dimensional norms. Choose any sufficiently small $\rho\ne0$. The finite-dimensional implicit function theorem solves the remaining five equations for all sufficiently small positive $\lambda$, with $B(\lambda)\to0$ at fixed $\rho$. Together with the retained inverse this solves the full endpoint conditions through order $p$. Smooth angular regularity follows as for the earlier inverse by rotations. At the final positive-boost solution the full derivative in the retained controls and $B$ is an isomorphism by block elimination. Rotating all fixed smooth coefficients in the equations, including the fixed profiles, and using uniqueness of this local branch makes the orbit smooth in the original Sobolev norm. Differentiating this orbit gives arbitrarily many angular derivatives by ellipticity of the sum of squares of the rotation fields. The finite-dimensional omissions and projections commute with rotations. At positive boost fixed nonsymmetric data may simply be included among the parameters being rotated.

For smallness, at each fixed $p$ first choose $N$ sufficiently large for (9), and keep it fixed. Take $\rho$ as small as needed. The effect of the corresponding kernel on the affine integral of shear and on the supremum of the conformal displacement can be made arbitrarily small because its smooth generator profiles are now fixed. The retained corrections at $\lambda=0$ are $O(\rho^2)$ in the Banach norms. Then choose $\lambda>0$ sufficiently small, depending on all earlier parameters. This order works even with no frequency-uniform inverse estimate, and the physical affine rescalings and the earlier controls of NE are unchanged. Matching through order $p$ gives the $p+2$ metric derivatives of JT. This completes the extension of the endpoint construction through any fixed order $6\le p\le37$.

**Limit of this note.** The second resonance at $j=38$ introduces another finite-dimensional target. The quadrupole calculation alone does not prove surjectivity there. Nor does matching to any prescribed finite order imply matching in the smooth topology with one construction. All claims above are limited to the stated finite range.

