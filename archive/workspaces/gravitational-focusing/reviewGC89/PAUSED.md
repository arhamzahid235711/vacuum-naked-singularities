# GC-008/009 preliminary checks, paused for new assignment

On 2026-12-27 01:38 UTC the user reassigned this review to the new multiscale argument. These preliminary checks do not constitute a finished verdict on GC-008/009. They do not alter the baseline review.

The frozen copies are identified by digest.txt. Four independent scripts and their outputs are preserved in this directory. verify_electric.py derives the mixed time-radius equation and the integrated potential using first metric perturbations in stereographic coordinates. verify_axial.py obtains the three currents from the full four-dimensional metric, tests crossed axial projections including neighboring magnetic degrees for degrees two through eight, and checks every projected coefficient. verify_radial.py checks the transformed differential identity, exact resonant homogeneous solutions and the direct scalar-shift recurrences and a separate Wronskian formula for the resonant coefficient through degree eight. verify_correction.py computes a direct time-domain solution in rational Laurent polynomials for the nonlinear Hessian, with both retained and omitted lower-moment variation tested at degree two. A correction to the lower rows reverses the sign of the projected endpoint compared with the bare variation in this test. These are mathematical checks of formulas, not checks of a spacetime existence theorem.

For GC-009 (14), write $L[T]$ for its left side, $b=1-3/n$ and $x=r-1$. A distinct computation gives
\[
Y=e^{mx}x^{m-2}r^5(r-3/n),\qquad W=e^{mx}r^7x^{m-3}.
\]
Then $L[Y]=0$ by $n(n-2)=3m$ and $W'/W$ is minus the normalized coefficient of $T'$. Consequently $H=(YT'-Y'T)/W$ satisfies $H'=(r-3/n)r^{-3}L[T]$. If $U=L_m x^{m-1}+O(x^m)$ as in GC-009, then
\[
H=-(m-2)b T_0 -\tfrac12(m-1)b L_m x^{m-2}+O(x^{m-1}).
\]
A derivative of a Laurent series has zero residue, so $(T/Y)'=HW/Y^2$ has zero $x^{-1}$ coefficient. For the first column $T_0=0$ and $L_m=0$. For the second column $T_0=-(n+m)/(2(m-1)(m-2))$ and
\[
c_\ell =\frac{n+m}{(m-1)^2}[x^{m-2}]\frac{e^{-mx}}{(1+x)^3(1+x/b)^2}.
\]
This is positive because $m$ is even and each coefficient of a given order in the product has the same strict alternating sign. It gives $c_2=88744/9$ exactly. The formal-series calculation needs only finitely many coefficients.

At the point of reassignment there was no identified serious defect. A final written logical audit and all conclusions about higher-order application remain pending. No other audit or author-supplied check script informed these tests.

