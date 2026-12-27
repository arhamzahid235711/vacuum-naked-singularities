# GC-009. Simultaneous removal of all finite sets of magnetic resonances

**Result.** Under the baseline hypotheses and analytic setup of GC-008, the endpoint matching step extends to every prescribed **finite** order $p$. The proof below replaces the quadrupole-specific calculation of that note and uses its exact axial current and first variation. It gives a different control for each $p$. It supplies no implication that a single control matches infinite jets, no uniform regularity estimates as $p$ grows and no mass or limiting-slope improvement. This remains a proposed mathematical argument requiring independent scrutiny. The direct finite recurrences can be checked with general_verify.py. No novelty claim is made.

## 1. All resonant blocks

For magnetic harmonic degree $\ell\ge2$ define
\[
 n=\ell(\ell+1),\qquad \kappa=n-2,\qquad
 m=m_\ell=n\kappa/3=(\ell-1)\ell(\ell+1)(\ell+2)/3.
\]
This $m$ denotes the radial resonance index, not the angular Sobolev order in the manuscript. It is a positive multiple of eight. For the prescribed finite $p$ the exceptional set is
\[
 \mathcal L=\{\ell\ge2:m_\ell-2\le p\}.
\]
It is finite since the $m_\ell$ strictly increase. If empty, the original TJ inverse applies. Otherwise set
$\mathcal Z=\bigoplus_{\ell\in\mathcal L}\mathcal F_\ell$,
$d=\sum_{\ell\in\mathcal L}(2\ell+1)$,
where $\mathcal F_\ell$ is the degree $\ell$ magnetic tensor space on the round sphere. Keep the full endpoint map but omit in its retained variables each $\mathcal F_\ell$ component of the moment of degree $m_\ell-1$, and in its retained rows each $\mathcal F_\ell$ component of the incoming curvature derivative of order $m_\ell-2$. Use the common compactly supported smooth moment realization of GC-008. The determinant of that realization is nonzero by the positive definite Gram matrix. All these choices commute with spherical rotations and reflections.

The triangular derivative of the retained system is a Banach isomorphism as in GC-008 §1. In fact for order $j$ the magnetic factor is proportional to $n(n-2)-3(j+2)$ and is bounded in absolute value below by $c_p n^2$ away from the indicated finite exceptions. The electric factor always has this lower bound. The other nonzero factors have the same $n^j$ estimate by the sign recurrence of TJ at any fixed order $j$. Removing a matched domain and target component at the same diagonal block leaves the retained matrix triangular with all diagonal blocks invertible. Its finite row estimates follow at any fixed angular Sobolev order $\ge2p+10$ by JT. Solving these equations leaves the smooth reduced map $\mathcal R(\lambda,v)$ to $\mathcal Z$ for any finite-dimensional family of additional kernel seeds $v$ with moments vanishing through degree $p+1$. It has $\mathcal R(0,0)=0$, $D_v\mathcal R(0,0)=0$. At $\lambda=0$ the map is orthogonally equivariant by GC-008 §1. Take the family of permitted kernel seeds to include the finite-dimensional rotation spans of all selected angular modes and profiles. We will use $B=D^2_v\mathcal R(0,0)$.

## 2. A nonzero response in any one prescribed degree

Fix $\ell\in\mathcal L$. Work in an arbitrary short open time interval $I\Subset(0,\log2)$, in $t=\log s$. Use exactly the two real generator profiles $e,h$ of GC-008 §2, with both disjoint translated bumps in $I$, $\mathcal P(D)=\prod_{i=1}^{p+2}(D+i)$, $D=\partial_t=2\partial_\nu$. Thus each profile has all required moments zero, $\int e\,Dh\,dt=0$, and with $\langle u\rangle_m=\int_0^{\log2}\exp(mt)u(t)\,dt$,
\[
 \langle e\,Dh\rangle_m
 =\tfrac12N(1-\exp(ma))\int_0^{\log2}\exp(mt)\eta(t)^2\,dt+O(1).
\]
The parameters $a>0$ and $\eta$ can depend on $I$ but the coefficient of $N$ is nonzero.

Use electric seed $e E_2(P_2)$ and magnetic seed $h F_\ell(P_\ell)$ about the common $z$-axis. Here $P_\ell$ is the usual real Legendre polynomial and $A=1-z^2$. Write $P_\ell',P_\ell''$ for $z$ derivatives. For any zonal $Y$ the electric tensor components are $E_{zz}=Y''$, $E_{\varphi\varphi}=-A^2Y''$, while the magnetic tensor has $F_{z\varphi}=A Y''$. Therefore the electric and magnetic endomorphisms anticommute and have trace-free product pointwise even in distinct harmonic degrees. The mixed variations of the bare initial conformal representative and the area are zero. The mixed torsion sources are again sums of angular coefficients times $eDh,hDe$, with zero integral. As in GC-008 §2 this gives zero initial first and mixed data at $s=1$, including the mixed endpoint correction in the retained controls. All computations until the later rotation step are axisymmetric at zero boost.

Use the axial metric variables $K,T,H,B_0,Q,\Lambda,a_0,b$ and the three equations (1) of GC-008 §3, writing $B_0$ for its shift $B$ and $a_0$ for its potential $a$ to avoid confusion with the bilinear map and the fixed time shift. The electric variations $T_0,k,f_0,b_0$ there are unchanged. The first magnetic potentials are now $l P_\ell''$ and $j P_\ell'$, with $l(t,1)=h(t)$, $j(t,1)=0$. Let $\chi,\psi$ denote the mixed derivatives of these two full potentials projected onto $P_\ell''$ and $P_\ell'$ in weights $A^2$ and $A$ respectively. For example
\[
 \chi=\frac{\int A^2 P_\ell''\partial_{\epsilon\delta}a_0\,dz}
                  {\int A^2(P_\ell'')^2\,dz},\qquad
 \psi=\frac{\int A P_\ell'\partial_{\epsilon\delta}b\,dz}
                  {\int A(P_\ell')^2\,dz}.
\]
The integrals are over $-1<z<1$. Set
\[
 I_1=\int A(P_\ell')^2\,dz,\quad I_2=\int A^2(P_\ell'')^2\,dz,\quad
 [f]_1^*=\frac{\int A(P_\ell')^2 f\,dz}{I_1},\quad
 [f]_2^*=\frac{\int A^2(P_\ell'')^2 f\,dz}{I_2}.
\]
The differentiated Legendre equation gives $(A^2P_\ell'')'=-\kappa A P_\ell'$ and hence $I_2=\kappa I_1$. Write
\[
 C_\ell=3[A]_2^*>0,\quad W_\ell=[P_2]_2^*,\quad
 V_\ell=\frac{3}{I_1}\int z A^2P_\ell'P_\ell''\,dz,\qquad
 G=[2T_0P_2-3kA]_1^*,\quad J=W_\ell T_0-2 C_\ell k.
\]

Project the first and third equations of the axial current by integrating against $P_\ell'/I_1$, the second against $P_\ell''/I_2$. Integration by parts using the last Legendre identity gives
\[
 \begin{aligned}
 \partial_r(r^4\psi_r+\mathfrak q)&=\kappa(r^2\chi_r+\mathfrak s),\\
 \partial_\nu(r^2\chi_r+\mathfrak s)+
     \partial_r\{r^2(\chi_\nu-\psi+D_0\chi_r)+\mathfrak t\}&=0,\\
 \mathfrak q&=r^4G j_r-V_\ell r^2 b_0 l_r,\qquad
 \mathfrak s=r^2 J l_r,\\
 \mathfrak t&=r^2\{J(l_\nu-j+D_0l_r)-W_\ell f_0 l_r+
                        (V_\ell/\kappa)b_0 j_r\}, \tag{10}\\
 D(\psi_r+\mathfrak q)+\kappa(D\chi+J\,Dl)&=0 \quad\text{at }r=1 .
 \end{aligned}
\]
The last equation uses that $H,B_0,b$ vanish at $r=1$. At that cut $\chi=k_c+C_\ell e h$ where $k_c$ is the unknown retained mixed correction in this magnetic mode. Also $J=-2 C_\ell e$. The integral identity at the horizon then gives
\[
 (\psi_r+\mathfrak q)(t,1)
 =-\kappa\chi(t,1)-2\kappa C_\ell\int_t^{\log2}e\,Dh\,du,\qquad
 \psi(t,1)=0. \tag{11}
\]
There is no missing endpoint constant because the torsion and the final seed are fixed.

The estimates of GC-008 §4 extend through $x^m$, $x=r-1$, with $m\le p+2$. The electric transfer is unchanged. For the magnetic transfer use the radial equations there replacing $4$ by $\kappa$ in the equation for $(r^2 j)_{rr}-2j=\kappa l_r$ and the initial derivative $(r^2 j)_r|_{1}=-\kappa h$. This follows also by the first and third axial current equations at linear order. The last radial equation and its leading derivative recurrence are unchanged. The transfer through any finite order $i\le p+2$ remains a bounded-at-infinity rational function of $D$ with denominator dividing $\prod_{k=1}^i(D+k)$ in the angular field. Its leading term at high frequencies is $(-1)^i$. The other transfer functions are bounded at high frequency. The chosen kernel profiles cancel the denominators. In particular the first fields are supported inside their prescribed interval through the needed orders, and
\[
 k=e/r+O(1/N),\qquad l=h/r+O(1/N),\qquad
 Dl=Dh/r+O(1),\qquad T_0=O(1/N).
\]
The changes in the radial shift, the $\nu\nu$ metric coefficient and the other undifferentiated terms are $O(1)$. These estimates imply the coefficients of $\mathfrak q,\mathfrak s$ needed below are bounded, and
\[
 \mathfrak t=-C_\ell e\,Dh+O(1)
\]
through $x^m$. All its positive order coefficients are therefore bounded. The sole leading radial constant is killed by $\partial_r$ in (10).


## 3. General radial obstruction coefficient

Use $X,P,Q_c,S_c,T_c$ for the weighted integrals of $\chi,\psi,\mathfrak q,\mathfrak s,\mathfrak t$ with weight $\exp(mt)$ as above. Write subscripts for ordinary $x$ coefficients. Equations (10)–(11) give
\[
 \begin{aligned}
 P_0&=0,\qquad P_1+(Q_c)_0=-\kappa X_0
               -\frac{2\kappa C_\ell}{m}\langle e\,Dh\rangle_m,\\
 \partial_r(r^4 P_r+Q_c)&=\kappa(r^2X_r+S_c),\\
 -m(r^2 X_r+r X)+\partial_r\{r(r-1)X_r\}
     -\partial_r(r^2P)-\tfrac m2 S_c+\partial_r T_c+
        2^m(r^2\chi_r+r\chi)|_{s=2}&=0 . \tag{12}
 \end{aligned}
\]
In the first line we used the unweighted moment cancellation in the history term. There is no assumption of bounded $X_0$.

The endpoint projection $[\chi(2,\cdot)]_i$ vanishes for $0\le i<m$ by the retained equations. Only the degree-$\ell$ magnetic sector is considered here. Even if another degree has an earlier omitted row, it cannot affect these coefficient equalities. All first changes of endpoint jets through the needed orders vanish by the individual moment cancellations. Thus the relation between mixed jets of the corrected metric and the mixed endpoint equations is the *linear* relation at Schwarzschild, which preserves degree and parity. At degree $\ell$ there is no earlier omitted equation. The graph contributes only an electric linear variation of the incoming second form. Exactly as in GC-008 §5 this proves vanishing through $i=m-1$ and identifies the projected mixed curvature residual with $-(-2)^m m![\chi(2,\cdot)]_m/2$.

For $1\le i<m$ the $x^{i-1}$ row of the last equation in (12) contains $i(i-m)X_i$ plus terms determined by earlier coefficients and the displayed sources. The first radial equation with $P_1$ given fixes $P_i$ for $i\ge2$ from $X_k$, $k<i$. At $i=m$ the diagonal term vanishes. Denote the residual there, excluding the endpoint term, by $L_m$. We have
\[
 L_m+2^m m[\chi(2,\cdot)]_m=0,\qquad
 [B(eE_2,hF_\ell)]_{F_\ell(P_\ell)}=\frac{(m-1)!}{2}L_m , \tag{13}
\]
using evenness of $m$. All bounded source terms in (12) contribute $O(1)$ to $L_m$, since these are fixed finite recurrences. Only the columns $(X_0,P_1)=(1,-\kappa)$ and $(0,1)$ of the homogeneous equations remain.

We prove that their respective $L_m$ are zero and a strictly positive $c_\ell$. Temporarily set all sources to zero and omit the final endpoint term. Let $\beta=r^2P$, so $\beta''-2\beta/r^2=\kappa X'$, primes denoting $r$ derivatives only in the rest of this section. Solve this equation in formal series from $P_0=0,P_1$ prescribed, extending $X$ arbitrarily beyond the determined coefficients through $m-1$. Put
\[
 U=-m(r^2 X'+rX)+(r(r-1)X')'-\beta',\qquad
 T=-\tfrac12r^5(X''+2X'/r).
\]
Thus $U=L_m x^{m-1}+O(x^m)$. Direct differentiation gives
\[
 r(r-1)T''+(7-4r-mr^2)T'+(6-n-15/r)T
       =-\tfrac12 r^3 (r^2 U''+2rU'-2U). \tag{14}
\]
Indeed applying $r^2\partial_r^2+2r\partial_r-2$ to $\beta'$ gives $\kappa(r^2X')'$ by differentiating the equation for $\beta$. The other terms are exactly the scalar radial calculation of TJ with $2\partial_\nu=-m$. This identity can equally be checked by expanding the displayed definitions.

The first two evolution rows give
\[
 X_1=\frac{P_1+mX_0}{1-m},\qquad
 2(2-m)X_2=(\kappa-2+3m)X_1+mX_0 .
\]
Consequently
\[
 T_0^{\rm rad}=-(X_2+X_1)=\frac{(n+m)X_1+mX_0}{2(m-2)} .
\]
For $(1,-\kappa)$ this is zero because $n\kappa=3m$. For $(0,1)$ it is $-(n+m)/(2(m-1)(m-2))<0$.

For clarity denote the coefficients of $T$ by $t_i$. Divide (14) by $r^2$. For $0\le i<m-3$ the $x^i$ row gives
\[
 (i+3-m)t_{i+1}=\sum_{k=0}^i b_{ik}t_k,\qquad
 b_{ik}=\frac{(-1)^{i-k}}{i+1}
 \left(k(k-1)+k(3(d+2)+4(d+1))+
                 (n-6)(d+1)+15\binom{d+2}{2}\right),\quad d=i-k.
\]
The formula follows from the series of $x/(1+x)$, $(3-4x)/(1+x)^2$ and $(6-n)/(1+x)^2-15/(1+x)^3$. All parenthetical coefficients are strictly positive, and $i+3-m<0$ in these rows. Induction gives $t_i=(-1)^i c_i t_0$ with $c_i>0$ through $i=m-3$. At $x^{m-3}$ the left diagonal vanishes, and the right side from $U$ is $-(m-1)(m-2)L_m/2$. Therefore
\[
 L_m=\frac{2}{m-1}\sum_{k=0}^{m-3}b_{m-3,k}t_k .
\]
It vanishes in the first column, and in the second all summands are positive because $m-3$ is odd and $t_0<0$. Denote that positive response by $c_\ell$. In particular $c_2=88744/9$ as in the direct table of GC-008. The companion script independently compares the direct and transformed recurrences for $\ell=2,3,4,5$ in exact fractions, while (14) proves the statement in general.

Returning to (12), linearity now gives
\[
 L_m=-\frac{2\kappa C_\ell c_\ell}{m}\langle e\,Dh\rangle_m+O(1).
\]
This quantity is nonzero for $N$ sufficiently large, even allowing arbitrary frequency dependence of the implicitly solved corrections. Equations (12)–(13) therefore prove that in any prescribed interval one can find a pair of kernel seeds whose mixed response has nonzero component in the prescribed $\mathcal F_\ell$.

## 4. Different intervals and the full finite-dimensional rank

Two facts about these kernel pairs remove potential interactions between distinct target degrees.

**Vanishing on separate support intervals.** If two chosen first variations have disjoint containing time intervals, then $B(v_i,v_j)=0$. To verify this, each first variation is supported within its own containing interval in *all* order-$p+2$ fields entering the transport. In the axial chart this follows from the rational transfers and the exact denominator cancellation in §2. The electric lapse coefficient is covered by (4) of GC-008, and the axial shift by the first radial equation. Equivalently, the first perturbation is zero in the outgoing optics and torsion before and after the interval by the linear equations and compact seed support. All incoming changes vanish before the interval by initial conditions and after it by the zero endpoint moments and reversibility of the linear transport on the intervening round collar. This reasoning commutes with rotations. The first graph and retained-control derivatives are zero as well. The bare mixed forcing in every equation for these two directions is a local bilinear product of first fields and derivatives at the same $s$, and hence vanishes identically. The horizon optical terminal conditions and bifurcation incoming conditions introduce no extra mixed data. The mixed solution of the uncorrected hierarchy is therefore zero. The retained inverse has zero correction in this variation by invertibility of its derivative. Thus the reduced mixed variation is zero.

**Zero magnetic response to a single electric slot.** A single axial electric kernel $v_i$ is invariant under rotations about its axis and reflection through a plane containing that axis. At $\lambda=0$ this symmetry is inherited by the uniquely solved retained controls. There is no nonzero vector in $\mathcal F_\ell$ invariant under both transformations, since an invariant under the axial rotations is a multiple of $F_\ell(P_\ell)$ in that frame and the reflection changes its sign. Hence $\mathcal R(0,\rho v_i)=0$ for small $\rho$, and $B(v_i,v_i)=0$.

For the rank argument we only need that for any $w\in\mathcal Z$ with nonzero component in $\mathcal F_\ell$ the linear span of its rotation orbit contains $\mathcal F_\ell$. This span is invariant under each infinitesimal rotation and hence under their sum of squares. The latter acts on $\mathcal F_k$ by $-k(k+1)$, since the tensor construction intertwines rotations on scalar harmonics. Polynomial interpolation at the distinct finitely many eigenvalues projects onto $\mathcal F_\ell$, so the span contains the nonzero component. Degree-$\ell$ harmonics are irreducible under rotations. For a direct verification, average a nonzero harmonic over rotations fixing a point where its value is nonzero. This gives a nonzero multiple of the zonal Legendre harmonic at that point. Its rotations span the degree-$\ell$ space by the reproducing formula for spherical harmonics, which also follows by averaging the $L^2$ inner product against the rotated zonal harmonic. The tensor construction is injective in degree $\ell\ge2$.

Choose at most $d$ pairwise disjoint short intervals in $(0,\log2)$, each large enough to contain its two translated subbumps. Use them sequentially. If the span of the already obtained mixed responses is not all of $\mathcal Z$, choose any $\ell$ for which that span does not contain $\mathcal F_\ell$. In the next interval §3 gives a pair with nonzero projection there. By the preceding orbit argument there is a *joint* rotation of this pair whose response lies outside the previous span. Fix such a rotation. This increases the rank by one. After $d$ steps there are electric kernels $v_i$, magnetic kernels $u_i$, $1\le i\le d$, with the vectors $B(v_i,u_i)$ forming a basis of $\mathcal Z$.

Let $v=\sum_i v_i$ and $U y=\sum_i y_i u_i$ for $y\in\mathbb R^d$. The two facts above now give
\[
 B(v,v)=0,\qquad B(v,Uy)=\sum_i y_i B(v_i,u_i),
\]
and the last map is a linear isomorphism. The sum $v$ need not have any common symmetry. No assertion of vanishing of higher pure-electric variations of this sum is needed.

## 5. Closing the nonlinear equations

At zero boost consider
\[
 F(\rho,y)=\rho^{-2}\mathcal R(0,\rho(v+Uy)).
\]
Taylor's integral formula extends $F$ smoothly to $\rho=0$ with value $B(v+Uy,v+Uy)/2$. Thus $F(0,0)=0$ and $D_yF(0,0)y=B(v,Uy)$ is invertible. The implicit function theorem gives $y(\rho)\to0$ for all sufficiently small $\rho$, with $F(\rho,y(\rho))=0$ and derivative in $y$ still invertible. Fix any sufficiently small nonzero $\rho$. Now $\mathcal R(\lambda,\rho(v+Uy))=0$ is solvable for positive $\lambda$ sufficiently small, since its $y$ derivative at $\lambda=0$ and $y=y(\rho)$ is $\rho^2 D_yF(\rho,y(\rho))$. This closes all omitted and all retained equations simultaneously.

The full derivative in the retained implicit variables and the final $d$ real controls is invertible by block elimination. The smooth angular bootstrap by rotations and the final parameter choices are those of GC-008 §6. There are finitely many compact smooth profiles and their frequencies, amplitudes before multiplication by $\rho$, and support widths are fixed before choosing $\rho$, then $\lambda$. Their shear integral and uniform conformal costs after multiplication can be made arbitrarily small. Any nonuniform bound depending on $p$ is harmless for this conclusion.

**Consequences and limitations.** Together with the baseline jet and gluing argument, this gives any prescribed finite transverse order, for a separately chosen family at each order. A correspondingly higher finite-regularity cap can be obtained by taking the Cauchy cutoff at the associated integer Sobolev index, with constants and widths chosen anew. This reasoning does not yield a single smooth matching or a quantitative result uniform in derivative order. The weak perturbation topology and the mass and slope limitations of the original construction are unchanged.

