# SP-036. A candidate incoming normal form beyond the scalar curvature estimate

**Status.** The algebra below is a further direction for SP-034. The proposed coefficient closure is not part of SP-034 or SP-035. In particular the uniform gauge and inverse estimates for $Y$ below remain to be proved or imposed.

Use an $L$-parallel oriented frame. Denote the spin-two components of $W,X$ by $w=W_{11}+iW_{12}$ and $x=X_{11}+iX_{12}$, one-forms by their analogous ordinary complex components, and write $D_\pm=\nabla_1\pm i\nabla_2$, with the induced spin connection on the input. Thus $D_-z=\operatorname{div}z+i\operatorname{curl}z$, the left dual on spin two acts by $-i$, and $(X:W+iX\wedge W)/2=\bar x w$. From the Gauss, curl and traced incoming equations the scalar coefficient of (34.7) has the exact form
\[
 \mathfrak r-i\mathfrak s
  = 2D_-z-\tfrac12 LT +|z|^2-(\kappa/2+\theta/4)T-\bar xw .
\]
Take a spin-one $Y$ with $D_+^\sharp Y=w$, where $D_\pm^\sharp$ are the modified connection derivatives of (33.2). Let $R=D_-^\sharp Y$ and $E=LY-z$, interpreting $L$ on components in this transported frame. On spin one $D_+^\sharp Y=D_+Y-\eta Y$ and $D_-^\sharp Y=D_-Y+\bar\eta Y$. From variation of the frame and the spin connection,
\[
 \begin{split}
 Lw&=-(\theta/2+\kappa)w-\tfrac12 T x+D_+z+z^2,\\
 D_+^\sharp E&=-\kappa w-\tfrac12 T x+z^2+\eta z+xR
                    -i(D\omega^\sharp)_+Y,\\
 LR&=D_-z+\bar\eta z+D_-^\sharp E-\tfrac12\theta R-\bar x w
                    +i(D\omega^\sharp)_-Y .
 \end{split}
\]
Here $z^2$ in the spin-two equation is the complex square. In particular, putting $\mathcal U=wR-Tw/2$,
\[
 \begin{split}
 &(2D_-z-\tfrac12LT-\bar x w)w-L\mathcal U\\
 &\qquad=w[-\bar\eta z-D_-^\sharp E+\tfrac12\theta R-i(D\omega^\sharp)_-Y]
               +(wD_-z-RLw)+\tfrac12 T Lw .
 \end{split}
\]
The high term $\bar x w^2$ has canceled. In the second parenthesis the only residual derivative of $z$, up to algebraic terms, is the covariant Jacobian
\[
 (D_+^\sharp Y)(D_-^\sharp z)-(D_-^\sharp Y)(D_+^\sharp z).
\]
When paired with an angular test tensor $P$ as in SP-034, this Jacobian allows an angular integration by parts with a derivative on $P$ or the weight plus a curvature term of size $K^\sharp P Y z$. The latter can be controlled from (34.4), a lower bound on $K^\sharp$, uniform $z$ and a suitable $L^\infty$ estimate on $Y$. Indeed $\int K^\sharp=4\pi$ and (34.4) bounds $\int (K^\sharp)^+|P|^2$ by the divergence energy. In the last term $T Lw/2$ one uses the displayed equation for $Lw$ and integrates by parts using $dT$ as in SP-034.

This suggests replacing the dual source $A$ by the tensor represented by $A-3\mathcal U$ in (34.3). The residual transverse term in $\partial_u\int|W|^2$ is then cubic in $W$ via $R$, plus a bounded $T$ weight. A possible sufficient angular and radial nonconcentration hypothesis would be a bound on
\[
 \int_0^{U/2} \sup_{a\le v\le b}
      H(v)\,\|W(u,v)\|_{L^q_x}^2\,du,\qquad q>2.
\]
With suitable $Y,E$ estimates this would control products $W D^\sharp E$, $W R$ and the integrated cubic term by one angular $L^q$ factor and the lower $L^2$ energy. It would replace the two curvature coefficients in (34.1) by a mixed incoming shear condition, retaining the expansion gradient cost. The required order of the mixed norms here is stronger than the automatic generatorwise Raychaudhuri bound and should not be inferred from it. The kernel of $D_+^\sharp$ must also be handled in differentiating the choice of $Y$ along the generators. These issues remain open in this note.

