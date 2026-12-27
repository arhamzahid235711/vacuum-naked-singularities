# Independent referee 3 · Addendum for 14d72e9

**27 December 2026 UTC.** I reviewed commit 14d72e99971f52c16c6742ad04685b5928c8f5c4, tree 75559578d51c2b9cb3d230c284510a1bee487257, against f97a8982c2f4b06cec520f8b6fd9eb58e891e61d. **The revised assembly passes my earlier assessment within its original scope.** The clarification I recommended for MS-R6 is present. I found no new blocker.

## Exact artifacts

The following are SHA-256 digests from my frozen copy and my preceding report.

    9454e4dd9e2464be39d8f7b0b5185a5020aeb9d8bb6f5ad5ee5f3d588196b351  manuscripts/multiscale.pdf
    2509751fc73fa3ade5b876a9456cc38556da03e559d335b792d52bf64869d9e4  manuscripts/multiscale.tex
    98bdcd35950115d1047b1d21827cdda10e26bd579a1b65030b69938ddab7b4b2  manuscripts/ms/body.tex
    b73d6cff350895e1750fb7aa67b102caed51d6eecde5c0531e7d8d990e930c6b  research/multiscale/DEPENDENCIES.md
    899a097e839a5301f9e9d9bafaf19d8b02dcf5055f36c225300c2ad96f323626  research/multiscale/MS-theorem.md
    3e6a141f1a047a9582ed2fcb991322bd9f532080b2fae593f0cf7623fcab649c  research/multiscale/MS-R6-distinct.md
    7fa452fb1246814f8d80c91df6b7268b9d3aba51228e005cf54b2bc0dcda9b55  referee.md at f97a898 review

## What changed

Within the assembled proof, only lines 68, 5895 and 5927 of manuscripts/ms/body.tex changed. The corresponding theorem and MS-R6 sources agree. In the dependency file the R6 scope and review history changed, with the same mathematical inputs. Other repository changes include documentation, archived reviews, verification records, experiments and formalization files. They do not enter the assembled argument.

I reran the generator using the archived sources in a separate directory. The body, regular appendix and references are byte-identical to the committed files. I recompiled and compared all 191 pages of the new PDF by text extraction and rendered page digests. All match. Comparing rendered pages between the two frozen versions, only pages 7 and 182 changed. I read the revised statement and proof on those pages.

## Scope and implication

The theorem now specifies each compact neighborhood \(K\subset(0,\infty)\times\mathbb S^2\) of the **entire** graph \(\lambda=\Lambda_H(\xi)\) with measure \(d\lambda\,dA_q\). This graph is the rough cut at \(v=0\) on the marked cone, before its regular spatial crossing. The assertion compares the restrictions of the data to \(K\). It requires neither disagreement at every point nor divergence along every ray.

Indeed the compact graph lies in the interior of \(K\). There is a common \(\delta>0\) such that \(0\le\lambda-\Lambda_H(\xi)<\delta\) lies in \(K\) for every \(\xi\). With \(z=v/r_*\) the fixed-seed upper bound on the affine Jacobian gives
\[
 0\le\Lambda(z,\xi)-\Lambda_H(\xi)
    \le C\int_0^z y^{-2\kappa}\,dy
    = C z^{1-2\kappa}/(1-2\kappa).
\]
Thus a full angular band \(0<z<z_1\) lies in \(K\). The previously checked joint lower bound on that band diverges since \(6\kappa<1\). Agreement of a smooth repair with the reference on \(K\) would imply agreement on that open band, contrary to square integrability of the smooth curvature on \(K\).

Since \(\min_K\lambda>0\), (MS.6) gives strong joint \(L^1(K)\) convergence by integrating the uniform ray estimate over the direction sphere and dividing by this minimum. A bounded \(L^2(K)\) subsequence would have a weak limit agreeing with the reference on \(K\), which is impossible. This uses no boundary regularity of \(K\) and no lower bound along individual rays. The revised conclusion is downstream of the strong convergence and the reference curvature calculation. It changes no step of the existence, comparison, damping or completeness arguments.

**Limits.** This is an internal review of the assembly changes using my earlier assessment of unchanged computations and source hypotheses. I have not re-audited those proofs or independently verified the new ancillary experiments or formalization. The verdict retains the geometric prescriptions, marked characteristic topology, collared comparison classes, and distinctions concerning SR and RSR witnesses in my f97a898 report. It does not imply genericity, a spacelike instability theorem or external peer review.

*Independent referee 3, /root/focusing · 27 December 2026 UTC*
