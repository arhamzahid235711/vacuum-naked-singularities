# MS-4F. A single continuation fixed before repair

Here is a particular continuation for which the application to the conformal problem can be made without smoothing any separately prescribed far profile. We use this choice in Theorem MS. UE-006 also gives a version for preassigned controlled profiles, including a longer retained regular segment. The compact older solution in a neighborhood of the spatial crossing is the same in either construction.

Fix the pre-truncation region of the reference, $k=300$, the Cauchy collar and $c_o$ of UE-002. Before choosing any filling fix
\[
 0<c_*<\min(1/100,(1-c_o)/10),\quad
 V_0=1+c_*,\quad \rho=c_*/40,\quad
 A_1=2+2c_*,\qquad A_2=2+3c_* .
\]
Decrease $c_*$ once, if necessary, so the regular neighborhood in UE-005 contains the closed affine interval $[2-4c_*,2+5c_*]$ in the natural marking. This is possible from the fixed spatial collar in the flat model, with strict margins. All smallness bounds are imposed afterwards. With $t=(\lambda-A_1)/(A_2-A_1)$ take
\[
 d(s)=\begin{cases}\exp(-1/s),&s>0,\\0,&s\le0,\end{cases}
 \qquad \chi(\lambda)=\frac{d(3/4-t)}{d(3/4-t)+d(t-1/4)} .
\]
The following prescription is a map of the actual regular cone germ. Use it first on the **unrepaired** reference and fix that entire reference once and for all. Use the same map on each true repaired cone. The latter cones are supplied only after choosing the vertices in UE-005. Use the original affine and direction labels and leave everything through $A_1$ unchanged. On $[A_1,A_2]$ put
\[
 c=q\exp\!\left(\chi\log(q^{-1}c^{\rm true})\right),\qquad
 V=\lambda-1+\chi\big(v^{\rm near}(\lambda,\xi)-\lambda+1\big).
 \tag{F}
\]
Here $v^{\rm near}$ is the incoming optical label $v^+$ on the true cone in the regular spatial collar. For the reference it is the old $V_R$, since that function is optical with the prescribed value and sign on the spatial slice. Continue $c=q$, $V=\lambda-1$ on $\lambda\ge A_2$. These two functions then agree **exactly** on the entire common tail for all repairs and the reference. Equation (MS.1) determines $\phi$ from the true value and derivative at $A_1$. We do not prescribe identical full cut metrics or transverse data on the tail.

The logarithm in (F) is symmetric and trace free relative to $q$. On this interval $c^{\rm true}-q$ and $v^{\rm near}-\lambda+1$ are $O(\varepsilon)$ in $C^{86}$ by UE-005 and the regular collar. For the reference one has the additional spare derivatives from GC-010 and GC-017e. In particular, composing with the fixed cutoff costs only a constant depending on $c_*$. The determinant stays normalized and $V_\lambda=1+O_{C^{85}}(\varepsilon)>0$. With $S=c^{-1}c'/2$ the coefficient in (MS.1) is $O(\varepsilon^2)$ in $C^{84}$ here and is zero after $A_2$. The integral formula for the solution on the transition is
\[
 \phi(\lambda)=\phi(A_1)+(\lambda-A_1)\phi'(A_1)
 -\tfrac12\int_{A_1}^\lambda(\lambda-z)\operatorname{tr}(S^2)(z)\phi(z)\,dz .
\]
Take angular derivatives first. The terms with the highest derivative on $\phi$ have the original bounded kernel. Every other term contains only lower angular derivatives of $\phi$, so iteration or Gronwall bounds the differentiated errors by the initial errors and $C\varepsilon^2$. One affine derivative removes the factor $\lambda-z$. Higher affine derivatives use (MS.1). Subtraction gives convergence at the same lower orders from UE-005. Thus $\phi-\lambda,\phi'-1=O_{C^{84}}(\varepsilon)$ on the transition, and $\phi=A(\xi)\lambda+B(\xi)$ after it, with $A-1,B=O_{C^{83}}(\varepsilon)$ and both coefficients converging in $C^{83}$. The reference has the higher orders required in UE-006. Each repaired profile is smooth, with every derivative agreeing at the two splice boundaries because $\chi$ is locally constant there. The estimates (O1) now follow exactly by the integrals of UE-005, the fixed transition and the common zero shear on the tail. Late cuts $\widetilde v=A(\xi)\lambda+B(\xi)$ give exactly $\widetilde v^2 q$ on the cuts, so that the characteristic initial hypersurface is asymptotically flat. This last clock is used solely to exhibit round cuts.

The reference obtained from (F) is a choice of controlled outgoing characteristic continuation of the matched interior and bounded-ratio exterior. Its incompleteness and maximality require MS-R1–3. They are not a consequence of retaining a singular germ inside some larger spacetime. For a preassigned reference, including one retaining a longer regular RSR collar, use UE-006 §§1–3 in place of (F) only after fixing its free data independently of the repair and verifying the stated radial bounds. In that variant smooth approximations to the fixed free data are allowed and there need not be a common exact conformal tail. In neither case is the reference defined by a repaired subsequential limit. The later argument uses a limit to **realize** the fixed marked prescription.
