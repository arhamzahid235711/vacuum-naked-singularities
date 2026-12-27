# SP-034. A divergence energy with two scalar curvature coefficients

**Status.** Nonlinear a priori theorem. This sharpens SP-033 in the presence of a first-order angular coercivity inequality. It dispenses with separate upper bounds for $\nabla X,d\kappa,\Delta\ell,\nabla z,K,\rho,\sigma$ in the spacetime energy. Only two combinations occur in its curvature source. The initial-cone implications and the limitations of an assumed double-null foliation remain separate.

Use the geometry, transported frames and modified spin connection of SP-033. For a trace-free symmetric tensor $P$, define
\[
 \delta^\sharp P=\operatorname{div}^\sharp P
                =\operatorname{div}P+2P\cdot\eta.
\]
All tensor conventions, including the left dual $\,{}^*P$, are those of Cz §2. Define
\[
 \mathfrak r=\operatorname{div}z-\rho,\qquad
 \mathfrak s=\sigma-\operatorname{curl}z .
\]
Use the assumptions in SP-033 with
\[
 Q=1+\|z,\eta\|_\infty^2+\|\mathfrak r,\mathfrak s\|_{L^p_x},
                                                                    \tag{34.1}
\]
in place of its previous $Q$, and the additional Gårding inequality
\[
 \|\nabla^\sharp P\|_2\le C\big(\|\delta^\sharp P\|_2+\|P\|_2\big).
                                                                    \tag{34.2}
\]
Retain the scalar Sobolev bound and the weighted assumptions (33.3), including the additional weight in (34.9) below if $z$ is not uniformly bounded. In particular $d\theta$ and $dT$ are still present. Then the estimate (33.5) holds for the modified energy
\[
 R(P,V)=\int e^{3\ell}
            \big(2\langle\delta^\sharp P,\delta^\sharp V\rangle
                              +\langle P,V\rangle\big),\qquad
 R(P,V)=\int e^{2\ell}A:V\quad\text{for every }V,\qquad
 f=R(P,P).                                                        \tag{34.3}
\]
The second equality defines $P$. Either $A=0$ on $v=b$ or bounded terminal flux of this $f$ is enough, just as in SP-033.

## Angular coercivity

A sufficient condition for (34.2) is the one-sided bound
\[
 K^\sharp:=K-\operatorname{div}\eta\ge-C.
\]
In fact the exact integrated identity is
\[
 2\int|\delta^\sharp P|^2
       =\int|\nabla^\sharp P|^2+2\int K^\sharp |P|^2.             \tag{34.4}
\]
To prove it, write $p_0=P_{11}+iP_{12}$ in an oriented orthonormal frame, so $|P|^2=2|p_0|^2$. Its connection is $D^\sharp=d+2i\omega^\sharp$ and the complex components of $\delta^\sharp P$ are $(D^\sharp_1-iD^\sharp_2)p_0$. Since $d\omega=-K\,d\mu_g$ and $d({}^*\eta)=-(\operatorname{div}\eta)d\mu_g$, one has $(D^\sharp)^2=-2i K^\sharp d\mu_g$. The one-form $\bar p_0 D^\sharp p_0$ is global. Integrating its exterior derivative and taking imaginary parts gives
\[
 \int\operatorname{Im}(\overline{D^\sharp_1 p_0}\,D^\sharp_2 p_0)
                        =\int K^\sharp |p_0|^2.
\]
Expansion of the squared complex divergence proves (34.4).

Other sufficient conditions include an ordinary Gårding inequality for $\operatorname{div}$ and a uniform $L^\infty$ bound on $\eta$. One can also replace the pointwise lower bound by uniform $L^s$ control of $(K^\sharp)^-$, $s>1$, with a scalar angular Sobolev estimate of sufficiently high finite exponent. Indeed choose $r>2s/(s-1)$, interpolate between $L^2$ and $L^r$, use $|d|P||\le|\nabla^\sharp P|$, and absorb a small fraction of $\|\nabla^\sharp P\|_2^2$ in (34.4).

An exact optical expression for this curvature is
\[
 K^\sharp=|\eta|^2-\tfrac12(N\theta+T\theta).                    \tag{34.5}
\]
To see it, reverse the generator-normalized cross equation using generator $\Omega^2 N=\partial_u$ and partner $\Omega^{-2}L$. Its expansion, paired expansion, torsion and non-affinity are respectively $\Omega^2 T,\Omega^{-2}\theta,\eta,\partial_u\ell$. Substitution cancels the lapse derivative and gives (34.5). Bounded $T,\theta$ alone do not bound the positive part of $N\theta$ pointwise.

## Exact scalar source cancellation

By (34.2) the energy in (34.3) controls (33.4). Its variation with the arguments parallel satisfies
\[
 |\dot R(P,P)|\le C H(v) f.
\]
Indeed in the transported frame the angular contraction in $\delta^\sharp$ differentiates with coefficients of size $C|\chi|$. The connection derivative is that of (33.2), costing at most $C(|X|\,|\eta|+|\theta|\,|z|)$. Thus the change of each derivative argument is bounded by $C|\chi||\nabla^\sharp P|+C(|X|\,|\eta|+|\theta|\,|z|)|P|$. The area and lapse factors are handled as in SP-033. Equations (33.6)–(33.7) hold for this $R$ by the same product rule.

Write $G=e^{2\ell}$. The Bianchi source satisfies the exact identity
\[
 \int G P:\mathcal B=
 2\int G\,(\delta^\sharp P-3P\cdot z)\cdot B
        +\int G(-3\rho\,P:W+3\sigma P:{}^*W).                   \tag{34.6}
\]
Indeed $G^{-1}\operatorname{div}(G P)=\delta^\sharp P+2P\cdot z$ by (33.10a), and $P:(z\widehat\otimes B)=2P(z,B)$. Also
\[
 e^\ell\delta^\sharp(e^{-\ell}W)=\operatorname{div} W+
                                                W\cdot(\eta-z).
\]
Insert Codazzi into the first term of (34.6) and subtract $R(P,e^{-\ell}W)=\int e^\ell A:W$. The only terms containing derivatives of $W$ or any curvature component which remain are
\[
 -6\int G (P\cdot z)\cdot\operatorname{div}W+
            \int G(-3\rho\,P:W+3\sigma P:{}^*W).
\]
In the first integrate by parts once. The derivative falling on $z$ has coefficient
\[
 6 W^{ij}P_{jk}\nabla_i z^k
   =3(P:W)\operatorname{div}z-3(P:{}^*W)\operatorname{curl}z .
\]
This uses the two-dimensional identity
$W^{ij}P_{jk}=\tfrac12(P:W)\delta^i_k-\tfrac12(P:{}^*W)\epsilon^i{}_k$.
Thus the full differentiated-torsion and curvature part of the difference equals
\[
 3\int G\,P:\big(\mathfrak r\, W+\mathfrak s\,{}^*W\big).
                                                                    \tag{34.7}
\]
The other terms, including the remaining parts of the preceding integration by parts, are exactly
\[
 \begin{split}
 &\int G\,\left[
    2\,\delta^\sharp P\cdot W(2z-\eta)
    -\delta^\sharp P\cdot(dT+Tz)
    -6(P\cdot z)\cdot(W\cdot z)
    +3P(z,dT)+3T P(z,z)-P:W\right]\\
 &\hspace{7mm}+6\int G W^{ij} z^k
                        \big(\nabla_i P_{jk}+2(d_i\ell)P_{jk}\big).
 \end{split}                                                       \tag{34.8}
\]
Here $W(2z-\eta)$ stands for contraction in one index. The scalar curvature cancellations in (34.7) are exact, independently of the size or sign of $\mathfrak r,\mathfrak s$.

## Precise coefficient variants

With uniformly bounded $|z|+|\eta|$, the quantity (34.1) suffices for all terms in (34.8). Without a separate torsion supremum, assume
\[
 \int_0^{U/2}\int_a^b H(v)^{-1}
          (1+\|z\|_\infty^2)\|dT\|_2^2\,dv\,du\le C.             \tag{34.9}
\]
Alternatively integrate $P(z,dT)$ by parts and add $\|\nabla z\|_p$ to $Q$. Only the first option preserves the scalar-only curvature hypothesis.

Indeed use $\nabla P=\nabla^\sharp P+\Gamma P$, $d\ell=z+\eta$ and (33.4). The absolute value of the difference between $\int G P:\mathcal B$ and $\int e^\ell A:W$ is bounded by
\[
 C f^{1/2}\big\{Q(u,v)(\|W\|_2+\|T\|_2)+
                                  (1+\|z\|_\infty)\|dT\|_2\big\}.
\]
The rest of the proof is the energy and backward integration in SP-033, with (34.9) when needed. This proves the assertion.

**Scope.** A bound on the scalar mass aspect in a different convention cannot be substituted for (34.1) without first converting its signs and curvature corrections. In particular the magnetic term here is $\sigma-\operatorname{curl}z$ with the curl convention of Cz §2. The identity $\sigma=-\operatorname{curl}z+\tfrac12 X\wedge W$ does not eliminate this term.

