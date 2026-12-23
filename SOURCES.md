# Sources and contributions

The reference numbers below follow the [revised paper](paper/NeumannTrace.pdf). This guide identifies the closest precedents and the scope of the present claims.

## Earlier work

| Topic | Source and scope |
|---|---|
| The original planar question and regular tilings | Pólya [6, 7]. See also the historical discussion in [Ji, Introduction](https://arxiv.org/pdf/2612.21744v2). |
| Plane waves and Riesz means | Kröger [3, 4] and [Laptev, Theorem 3.1 and Corollary 3.3](https://www.ma.imperial.ac.uk/~alaptev/Papers/dn.pdf) [5]. |
| Plane waves on a frequency sphere | [Safarov, equation (2.7)](https://arxiv.org/abs/1308.4078) [11] compares the Dirichlet and Neumann counting functions. |
| Trace bound for positive frequency measures | [Ji, Lemma 2.1 and Sections 2.2 and 3.2](https://arxiv.org/pdf/2612.21744v2) [1]. The sharp counting coefficient there has dimension and index restrictions. |
| The dimension-independent quarter bound | [Hexagon 2612.03993v1](https://hexagonmath.org/pdf/2612.03993v1) [8], submitted by Toru Tanaka. The sampling, diagonal correction and extraction of a positive subspace follow Sections 4–5. See also the [pinned Lean sources](https://github.com/tomato414941/truth-mines/tree/45fecde3c061532d244bc91db44a8f0bf54636e1/TruthMines/NeumannCount). |
| Midpoint reduction | Theorem 3.5 of [8] credits OpenAI [16], Lemma 4.4. The Euclidean step uses the parallelogram law. |
| Two-point constraints | The Shepp–Matheron inequality is reviewed by [Torquato, equation (13)](https://arxiv.org/pdf/cond-mat/0606577) [9]. Related nonlinear interpolation estimates appear in [Kałamajska and Peszek](https://arxiv.org/pdf/1104.1967) [2]. |

## What this paper establishes

The first theorem combines a weighted frequency ball with two constraints on the Fourier distribution of an indicator. The proof gives a uniform strict bound at every positive energy in dimensions at least two. The second theorem constructs domains that limit a single optimized trace quotient even if the frequency measure depends on the input.

The review found no matching result with the same quantifiers in the sources examined. It does not establish universal priority for the two statements or claim priority for the underlying plane-wave method.

## Supporting methods

References [10, 12, 13] cover the spectral, trace and compactness arguments. References [14, 15, 17] provide context for concentration, kernel norm estimates and convex-domain inequalities. The polynomial certificates use Bernstein coefficients, estimates for the Gaussian Mills ratio and Kronecker substitution [18–20]. The software references are [21–26].
