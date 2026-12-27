# Linearized gluing along an affine Schwarzschild horizon

**Conclusion.** With fixed generator normalization, the two conformal moments and one scalar cut variation give an isomorphism onto the pair of final incoming fields at the linearized level. There are no harmonic exceptions. This supplies a bounded inverse in the natural derivative hierarchy. Exact two-sided zero outgoing expansion would, separately, rule out any nontrivial compact conformal deformation by nonlinear Raychaudhuri.

These calculations use the conventions of Stefan Czimek, *Characteristic gluing to extremal Kerr horizons and the third law of black hole thermodynamics in vacuum*, [arXiv:2610.35836v1](https://arxiv.org/abs/2610.35836), Section 2, file $\texttt{sec02\_null.tex}$. The formulas below were independently derived from the frame and curvature identities. No assertion of priority is made.

## GF-020. The horizon linearization

**Status and assumptions.** Proved. Write $q$ for the unit round metric. Let $s\in[1,2]$ be affine, $L=\partial_s$, $U=\underline L'$ and $\langle L,U\rangle=-2$. Fix the angular labels along $L$. Define
\[
 \chi_{AB}=\langle\nabla_A L,e_B\rangle,\quad
 N_{AB}=\langle\nabla_A U,e_B\rangle,\quad
 e_A^{\rm tor}=\underline\eta_A=-\tfrac12\langle\nabla_A L,U\rangle,
 \quad A_{AB}=\mathbf R_{A3B3},\quad b_A=\tfrac12\mathbf R_{A334}.
\]
Indices $3,4$ denote $U,L$, respectively. The curvature order is $\mathbf R_{WZXY}=\langle W,R(X,Y)Z\rangle$. The background has $\gamma=q$, $\chi=0$, $N=-s q$, $e^{\rm tor}=0$, $A=b=0$, $\rho=\tfrac14\mathbf R_{3434}=-1$, $\sigma=0$. The nonaffinity is zero, including in the variation. The initial incoming fields and initial torsion are fixed.

Use a compactly supported trace-free perturbation $k(s,x)$ of the conformal metric, supported in $1<s<2$. Write $n=\delta N$, $t=\delta\operatorname{tr}N$, $h=\delta\widehat N$, $e=\delta e^{\rm tor}$, $a=\delta A$, $\beta=\delta b$. Use
\[
 (\mathcal D\xi)_{AB}=\nabla_A\xi_B+\nabla_B\xi_A-q_{AB}\operatorname{div}\xi,\qquad
 P=\mathcal D\operatorname{div},\qquad J=\operatorname{div}\operatorname{div}
\]
with angular operations relative to $q$. Dots denote $s$ derivatives. Then
\[
 \delta\gamma=k,\quad \delta\chi=\tfrac12\dot k,\quad
 \delta\operatorname{tr}\chi=0,\quad e=-\tfrac12\operatorname{div}k,\quad
 t=\operatorname{tr}_q n,\quad h=n+s k-\tfrac12t q .
 \tag{20.1}
\]
In particular, all the outgoing metric, outgoing shear, expansion and torsion variations vanish on both collars. Put $M(s)=\int_1^s k(\sigma)\,d\sigma$. Then
\[
 \begin{aligned}
 \dot t&=-2Jk, &t&=-2JM(s),\\
 \dot h&=\tfrac s2\dot k-\tfrac12 Pk,\qquad&
 h&=\tfrac s2 k-\tfrac12(I+P)M(s),\\
 \beta&=\operatorname{div}h-\tfrac12dt+s e
     =-\tfrac12\operatorname{div}(I+P)M(s)+dJM(s),\\
 \dot a&=-\mathcal D\beta+3h .
 \end{aligned} \tag{20.2}
\]
Here $d$ is the angular differential. In particular the two local terms in $\beta$ proportional to $s\operatorname{div}k$ cancel.

**Derivation.** Affine Raychaudhuri, with fixed zero initial outgoing expansion, implies its first variation vanishes identically. Since $\partial_s\gamma=2\chi$, the determinant variation vanishes and the conformal perturbation is the whole metric perturbation. For the torsion use $\tau=-e^{\rm tor}$. The frame identities are
\[
 \nabla_A L=\chi_A{}^C e_C-\tau_A L,\qquad
 \nabla_A U=N_A{}^C e_C+\tau_A U,\qquad
 \nabla_L U=-2\tau^\sharp,\qquad
 \nabla_L e_A=\nabla_A L .
\]
Differentiating $\tau$ along $L$ and using $\operatorname{Ric}(e_A,L)=0$ gives
$\partial_s\tau=\operatorname{div}\chi-d\operatorname{tr}\chi-\tau\operatorname{tr}\chi$.
Thus $e=-\operatorname{div}k/2$. The $+sk$ in (20.1) comes from differentiating the metric in $N-\tfrac12(\operatorname{tr}N)\gamma$.

The curvature contribution to $\partial_sN_{AB}$ is
$\langle R(L,e_A)U,e_B\rangle=\mathbf R_{B34A}$, whose symmetric part is $\rho\gamma_{AB}$ in vacuum. This follows from the tangential components of $\operatorname{Ric}=0$ and the trace from $\operatorname{Ric}(U,L)=0$. The other two terms are the tangential part of $\nabla_A\nabla_LU$ and the pairing $\langle\nabla_A U,\nabla_B L\rangle$. At first order, after symmetrizing, these give $\nabla_Ae_B+\nabla_Be_A$ and $-s\dot k_{AB}/2$. In vacuum the Gauss relation gives $\delta\rho=-\delta K$, since $\delta\operatorname{tr}\chi=0$ and both background shears vanish. Scalar curvature variation on the unit sphere gives $\delta K=Jk/2$ for trace-free $k$. Hence
\[
 \dot n=-s\dot k/2+\nabla e+(\nabla e)^T-(Jk/2)q-k .
\]
Taking its trace and differentiating $h$ gives the first two lines of (20.2). For Codazzi, $\operatorname{Ric}(e_A,U)=0$ and the frame identities give
\[
 b=\operatorname{div}\widehat N-\tfrac12 d\operatorname{tr}N+
      \widehat N\cdot e^{\rm tor}-\tfrac12(\operatorname{tr}N)e^{\rm tor}.
\]
Its derivative is the third line of (20.2).

**Independent Bianchi sign check.** Use $\nabla^\mu\mathbf R_{\mu A3B}=0$ in vacuum and take the symmetric trace-free part in $A,B$. The $\nabla_3\mathbf R_{4A3B}$ term has zero such part. At the point one may extend the frame parallel in direction $3$ and use that $\mathbf R_{4A3B}$ is pure trace plus antisymmetric. The term $-\tfrac12\nabla_4\mathbf R_{3A3B}$ gives $-\dot a/2$ at first order. Frame corrections there are at least quadratic since $A,b,\tau,\chi$ vanish on the background.

The algebraic identity $\mathbf R_{CA3B}=\gamma_{AB}b_C-\gamma_{CB}b_A$ follows by antisymmetry and contraction with $\gamma^{CB}$. Its angular divergence has trace-free symmetric part $-\mathcal D\beta/2$. For the difference between spacetime and angular covariant differentiation use
\[
 (\nabla_C e_D)^\perp=\tfrac12 N_{CD}L+\tfrac12\chi_{CD}U,\qquad
 (\nabla_C U)^\top=N_C{}^D e_D .
\]
In $\nabla^C\mathbf R_{CA3B}$ the first slot produces pure trace or antisymmetric contributions and terms quadratic in perturbations. The second gives $-\rho h/2$ via $\mathbf R_{C43B}=\rho\gamma_{CB}$ up to an antisymmetric term. The third gives $-\rho h$ via
$\mathbf R_{CADB}=-\rho(\gamma_{CD}\gamma_{AB}-\gamma_{CB}\gamma_{AD})$. The last has zero linear trace-free symmetric contribution since $\mathbf R_{CA34}$ is antisymmetric and zero on the background, and $N$ initially pure trace at zeroth order. Thus the linear equation is
$0=-\dot a/2-\mathcal D\beta/2-3\rho h/2$, giving exactly the last line of (20.2).

## GF-021. Endpoint and cut

**Status.** Proved from GF-020 and the explicit Schwarzschild cut formulas. Put
\[
 M_0=\int_1^2 k(s)\,ds,\qquad M_1=\int_1^2(2-s)k(s)\,ds .
\]
If the final cut of the generated data is changed to $s=2+f(x)$ while maintaining the same generator $L$, the combined linear endpoint variations are
\[
 \boxed{\begin{aligned}
 t&=-2JM_0+2(\Delta-1)f,\\
 h&=-\tfrac12(I+P)M_0+\mathcal Ddf,\\
 a&=3M_0+\big[\tfrac12(P^2-2P-6I)-\mathcal DdJ\big]M_1,\qquad
 n=h+\tfrac12tq .
 \end{aligned}} \tag{21.1}
\]
A cut change on the target side has the opposite signs in the residual. If the alternative moment convention uses $\int s k$, replace $M_1$ by $2M_0-\int s k$. A moment normalized with a different sign must be transformed before comparing coefficients.

**Proof.** Fubini gives $\int_1^2 M(s)\,ds=M_1$ and $\int_1^2 s k(s)\,ds=2M_0-M_1$. Integrating (20.2) therefore gives the uncut part.

For the cut, the new tangents and conjugate normal in Schwarzschild are
\[
 X_A=e_A+f_A L,\qquad U_f=U+2\nabla f+|df|^2L .
\]
The induced metric is exactly $q$. Since $\nabla_L L=0$, $\nabla_A L=0$, one has $\tau_f=0$, $\chi_f=0$. Direct pairing with $-U_f$ gives
\[
 N_f=-(2+f)q+2\nabla^2 f .
\]
The first-order variation of $A_f=\mathbf R(X_A,U_f,X_B,U_f)$ vanishes, since the only possible linear terms contain the background incoming one-form curvature $b$ or the derivative of the identically zero $A$. More explicitly, expanding with $\mathbf R_{4A3B}=-\rho q_{AB}$, $\mathbf R_{3434}=4\rho$ and the purely angular curvature given above gives the exact formulas
\[
 b_f=-3\rho\,df,\qquad A_f=6\rho\,(df\widehat\otimes df),\qquad
 (df\widehat\otimes df)_{AB}=2f_Af_B-q_{AB}|df|^2 .
\]
Terms of higher order vanish by the type D horizon curvature. Codazzi independently gives $b_f=3df$ since $\operatorname{div}\mathcal Ddf=d(\Delta+2)f$ and $\rho=-1$. This also checks the cut and torsion signs.

**Normalization caveat.** A change $L\mapsto (1+\epsilon c(x))L$ would add $\delta\underline\eta=dc$ and change $N$ by $-cN$. Such an angular boost is not used in (21.1). A pure cut translation along the same affine field has no such torsion variation. In a fixed domain construction, the horizon on the *target* side may be evaluated along the translated foliation $s\mapsto s+f(x)$, which preserves the affine field.

## GF-022. Full harmonic inverse and boundedness

**Status.** Proved. For integer $m\ge6$ the map (21.1) is a bounded isomorphism
\[
 H^m_{\rm STF}\times H^m_{\rm STF}\times H^m
 \ \longrightarrow\
 H^{m-2}\times H^{m-2}_{\rm STF}\times H^{m-4}_{\rm STF},
 \quad (M_0,M_1,f)\mapsto(t,h,a).
\]
The statements about compactly supported $k$ are surjectivity with a bounded right inverse, since the full $s$-dependent input has a kernel of moment-free variations.

**Proof.** For a scalar unit-norm harmonic $Y$ let $\Delta Y=-\ell(\ell+1)Y=-\lambda Y$, $\nu=\lambda-2$, $Q=\lambda\nu$. Use the unnormalized tensor harmonics $E=\mathcal DdY$ and $B=\mathcal D({}^*dY)$ when $\ell\ge2$. Since $\operatorname{div}\mathcal D$ on one-forms is $\nabla^A\nabla_A+1$ on the unit sphere, one has
\[
 \operatorname{div}E=-\nu dY,\quad \operatorname{div}B=-\nu{}^*dY,\quad
 P(E,B)=-\nu(E,B),\quad JE=QY,\quad JB=0 .
\]
They are orthogonal with squared norms $2Q$ by $\mathcal D^*=-2\operatorname{div}$. They span the STF modes. Indeed Hodge decomposition spans all one-forms by gradients and their duals. An STF tensor orthogonal to the image of $\mathcal D$ is divergence free and thus Codazzi in two dimensions. Commuting derivatives gives $\nabla^A\nabla_A T=2T$ on the unit sphere, impossible for a nonzero tensor after integration by parts. The kernel of $\mathcal D$ on one-forms consists of the $\ell=1$ conformal Killing modes.

Write $t=T Y$, $h=H_E E+H_B B$, $a=A_E E+A_B B$, $f=F Y$ for the given mode, and $M_i=m_{iE}E+m_{iB}B$. With $c_\lambda=(\lambda-3)/2$, (21.1) gives
\[
 \begin{pmatrix}H_E\\T\end{pmatrix}
 =\begin{pmatrix} c_\lambda&1\\-2Q&-2(\lambda+1)\end{pmatrix}
   \begin{pmatrix}m_{0E}\\F\end{pmatrix},
 \qquad H_B=c_\lambda m_{0B},
 \qquad
 A_E=3m_{0E}-\tfrac{Q+6}2m_{1E},\quad
 A_B=3m_{0B}+\tfrac{Q-6}2m_{1B}.
\]
The electric block determinant is $Q+3$, and $\lambda\ge6$, $Q\ge24$ for $\ell\ge2$. For example the first tensor mode $\ell=2$ gives $c_\lambda=3/2$, determinant $27$, and $M_1$ multipliers $-15,9$. The inverse is
\[
 \begin{aligned}
 m_{0E}&=\frac{-2(\lambda+1)H_E-T}{Q+3},&
 F&=\frac{2QH_E+c_\lambda T}{Q+3},&
 m_{0B}&=H_B/c_\lambda,\\
 m_{1E}&=\frac{2(3m_{0E}-A_E)}{Q+6},&
 m_{1B}&=\frac{2(A_B-3m_{0B})}{Q-6}.
 \end{aligned}
\]
For $\ell=0,1$ only $T$ and $F$ occur, with $F=-T/(2(\lambda+1))$. In particular neither the constant trace nor the dipole trace is lost when cut variation is allowed.

To check Sobolev boundedness use the normalized coefficients $\sqrt{2Q}H_{E,B}$ for tensors. Since $\sqrt{2Q}\asymp\lambda$ for $\ell\ge2$, the inverse for $(M_0,f)$ gains two derivatives from $(h,t)$ and that of $M_1$ gains four from $(a,M_0)$. This gives
\[
 \|M_0\|_{H^m}+\|M_1\|_{H^m}+\|f\|_{H^m}
 \le C_m\big(\|h\|_{H^{m-2}}+\|t\|_{H^{m-2}}+\|a\|_{H^{m-4}}\big).
\]
The forward estimate is immediate from (21.1). The equivalence with the harmonic Sobolev weights follows from the rough tensor Laplacian or the rotation Casimir. In particular the covariant STF harmonics have rough Laplacian eigenvalue $4-\lambda$, by commuting derivatives on the trace-free Hessian and using that the left dual is parallel.

Finally take a nonnegative smooth bump $\varphi$ of integral one, supported in $(1,2)$ and symmetric about $3/2$. Then $\varphi'$ has moments $(0,1)$ and $\varphi-\varphi'/2$ has moments $(1,0)$. Thus
\[
 k(s)=(\varphi(s)-\varphi'(s)/2)M_0+\varphi'(s)M_1
\]
works with bounded norms of every fixed number of $s$ derivatives. For a smooth nonlinear conformal parametrization one may take $\gamma_{\rm conf}=q\exp(q^{-1}k)$, with pointwise determinant fixed.

## GF-023. What the inverse cannot accomplish by itself

**Status.** Exact obstruction. If a smooth affine vacuum segment has outgoing expansion zero at both ends on every generator, Raychaudhuri gives
\[
 0=-\int_1^2\left(\tfrac12(\operatorname{tr}\chi)^2+|\widehat\chi|^2\right)ds.
\]
Hence $\chi$ vanishes identically, the angular metric is constant in $s$, and the moment controls cannot be realized nonlinearly on that segment. An arbitrary nonaffine change does not remove this obstruction, by the positive integrating factor for the nonaffinity term. For a first-order perturbation $\epsilon k$ with initial expansion fixed at zero, the final defect is
\[
 (\operatorname{tr}\chi)(2)=-\tfrac{\epsilon^2}4\int_1^2|\dot k|_q^2ds+o(\epsilon^2).
\]
This is pointwise in the angle. A nonlinear use of GF-022 requires room for the outgoing optical constraints and a proof that the accompanying controls give the desired final torsion and optics. A gluing argument must track those changes in the incoming residual. No statement about existence of such a controller follows from this linear calculation.

## GF-024. Nonlinear incoming matching with the initial optical quantities free

**Status.** Proved for the null hierarchy of Czimek, Section 2. This is a boundary-value statement on a single null hypersurface, with an explicit list of free initial quantities. Spacetime realization, arbitrary initial optics and global completeness are separate problems.

Fix $m\ge6$ and the radial profiles of GF-022. Prescribe $N(1)$ in $H^{m-2}(\operatorname{Sym}^2)$ and $A(1)$ in $H^{m-4}_{\rm STF}(q)$ sufficiently close to $-q$ and $0$, respectively. Let $\epsilon$ be the sum of these distances. There is a unique small triple $(M_0,M_1,f)$ in this profile family, of norm $O(\epsilon)$ in the domain of GF-022, giving a solution of the affine null hierarchy which agrees on a final collar with the Schwarzschild horizon data in the cut foliation $s\mapsto s+f(x)$. At the initial cut the conformal metric is $q$, the outgoing shear vanishes, and one has
\[
 \|\gamma(1)-q\|_{H^m}+\|\operatorname{tr}\chi(1)\|_{H^m}
       +\|\underline\eta(1)\|_{H^{m-1}}\le C\epsilon^2 .
\]
These three initial quantities are outputs. They cannot in general be prescribed simultaneously by this argument.

**Proof.** Set $c=q\exp(q^{-1}k)$ for $k$ built from the moments. It is a positive metric with $\det c=\det q$. Solve backward with $\gamma=r^2 c$,
\[
 r''=-\tfrac18 |\dot c|_c^2r,\qquad r(2)=1,\quad r'(2)=0 .
\]
Indeed $\chi=\dot\gamma/2$ gives $\operatorname{tr}\chi=2r'/r$ and $\widehat\chi=r^2\dot c/2$. The Volterra formula
\[
 r(s)=1-\tfrac18\int_s^2 (\sigma-s)|\dot c|_c^2r(\sigma)\,d\sigma
\]
gives $\|r-1\|_{C^1_sH^m}\lesssim\|k\|_{C^1_sH^m}^2$ and $r>1/2$ for small controls. Moreover $r'(1)=\frac18\int_1^2|\dot c|_c^2r\,ds\ge0$. Initial $A(1)$ remains trace free relative to $\gamma(1)=r(1)^2q$. Solve the torsion equation backward with zero final torsion. Its differential at the background is $e=-\operatorname{div}_q k/2$, including for this backward integration since $k(2)=0$. Hence its initial value vanishes to quadratic order.

Integrate the incoming equations forward from the prescribed $N(1),A(1)$. In the notation of the source these are the equations with labels $\texttt{eq:H4}$ and $\texttt{eq:H5}$ together with $\texttt{eq:Cod}$, $\texttt{eq:Gauss}$, $\texttt{eq:curl}$. For a trace-free $A$ the full derivative is recovered by adding $(\widehat\chi,A)\gamma$ to its trace-free derivative. This preserves trace freeness under $\dot\gamma=2\chi$. Equivalently one can project the right-hand side to trace free before adding this trace term and work with the full fixed tensor bundle. The equation for $N$ is affine linear in $N$ with coefficients determined by the preceding levels. Its source uses at most two angular derivatives of the metric and one of torsion. Codazzi then gives $b\in H^{m-3}$ and the curvature equation gives $A\in H^{m-4}$. All these maps are smooth between the indicated Sobolev spaces, uniformly on the compact affine interval near the background. This follows from the algebra property $H^{m-4}(S^2)\cdot H^{m-4}(S^2)\subset H^{m-4}(S^2)$, the smooth matrix operations on positive metrics, differentiation between the indicated orders, and smooth dependence of linear Banach space ODEs on their coefficients. In particular the assertion about the quadratic order of the initial torsion follows by Taylor's theorem in these spaces.

Form the endpoint residual by subtracting the target fields
\[
 N_f(2)=-(2+f)q+2\nabla^2 f,\qquad
 A_f(2)=-6(df\widehat\otimes df)
\]
and splitting the first difference into $q$-trace and $q$-trace-free parts. Everything else in the outgoing fields agrees exactly at $s=2$. The derivative with respect to $(M_0,M_1,f)$ at zero is (21.1) with $f$ replaced by $-f$. The backward optical choice gives exactly the same first variations by (20.1). The Banach implicit function theorem with GF-022 gives the claimed controls and bounds. Since the deformation $k$ vanishes near the upper endpoint, $c=q$ and backward integration yields $r=1$ and $\underline\eta=0$ on that collar. The target fields $N_f(s)=-(s+f)q+2\nabla^2 f$, $A_f(s)=-6(df\widehat\otimes df)$ solve the same incoming system there, with $b_f=3df$. In particular $-\mathcal D b_f+3\widehat N_f=0$. Uniqueness of the incoming ODEs backward on the collar proves exact agreement.

**Independent checks.** The accompanying script $\texttt{verify\_horizon.py}$ uses SymPy to check the electric inverse symbolically, the cut transformation using an explicit Ricci-flat algebraic curvature tensor, and 32 endpoint examples by integrating the original time derivatives for two radial polynomials, both parities and $2\le\ell\le9$. The radial test polynomials vanish at the endpoints, as needed for this algebraic check. The analytic right inverse uses genuinely compact smooth bumps.

