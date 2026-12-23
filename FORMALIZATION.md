# What the Lean kernel checks

**Zhang Yiming · Formal development v0.24.0 · 22 December 2026**

[count_all](formal/LowerClosed.lean) proves CountingClaim. [trace_bounds](formal/TraceClosed.lean) proves TraceClaim. The [release log](logs/release.log) checks the exact theorem types and the axioms they use.

## Theorem statements

[Target.lean](formal/Target.lean) defines both propositions. The [release test](check/Release.lean) checks their exact types.

The separate [eigenvalue corollary](check/Eigenvalue.lean) uses the same zero-based levels. The proof works directly from count_all by bounding the cardinality of the strict sublevel set if the proposed inequality fails.

The state space is complex $L^2$ for Lebesgue measure restricted to the domain. The form domain consists of functions with all coordinate weak derivatives in that space. Compact support inside the domain is required only of test functions in the distributional identity. Compactness is stated as relative compactness in $L^2$ of each bounded Sobolev ball. The zero-based level $\mu_k$ is the infimum of uniform Rayleigh bounds on subspaces of dimension greater than $k$. Counting uses the number of indices with $\mu_k<R^2$. This is the variational definition. Its identification with the spectrum of a separately constructed self-adjoint Laplacian remains a classical external step (Reed and Simon IV, Theorem XIII.2).

| Verified statement | Reason |
|---|---|
| [smooth_weak](formal/Weak.lean), [energy_state](formal/Counting.lean) | The smooth trials and their derivatives are square integrable on bounded sets. Integration by parts identifies the weak gradient. |
| [uniform_bound](formal/MinMax.lean) | The Rayleigh quotient attains a maximum on the compact coefficient sphere. Pointwise strictness gives a uniform strict bound. |
| [finite_below](formal/MinMax.lean) | The image of a bounded Sobolev ball has a finite net of radius one. Inner products with its centers separate the vectors of any low subspace. Finiteness is essential because Set.ncard returns zero on infinite sets. |
| [smooth_count](formal/Counting.lean) | Turn a positive smooth family directly into a lower bound on the variational count. |
| [small_count](formal/Threshold.lean) | Constant functions suffice when $W<5000/3617$. This check is independent of the two analytic estimates. |
| [full_trace and best_le_count](formal/TraceComparison.lean) | Restrict an arbitrary positive-trace law to the ball and renormalize. If the squared trace exceeded the variational count times the squared kernel integral, sampling would contradict the count. In particular the denominator is positive and the supremum is bounded. |

The optimized quantity uses kernel integrals at unit threshold. It takes the supremum over finite nonnegative Borel measures with finite second moment and positive trace, followed by the infimum over dimensions and admissible sets. [TraceBound](formal/TraceBound.lean) derives the pointwise strict bound for the best quotient from an averaged comparison and preserves only a weak bound at the infimum. The lower bound for this quotient does not follow from a lower bound on the count alone.

## The trial space construction

Start with [PlaneWave.open_trials](formal/OpenSet.lean). Here $d\ge2$, $E$ is a nonempty open Euclidean set of finite volume, the threshold is one, and $W=|B_1||E|/(2\pi)^d$. The density, the parameters for each dimension and the Fourier law are defined by the code. This intermediate theorem accepts two estimates. The first is now proved for every bounded open set of positive volume, including each positive dilation in the counting argument.

1. The heat moments satisfy $\frac89 L_1^2\le (1-L_0)L_2$.
2. For every $\xi$ with $\|\xi\|<2r$, the actual lens satisfies $K(\xi)<(5000/3617)\Phi(\lambda\|\xi\|^2)$.

Subject to these hypotheses, Lean produces a natural number $s>3617W/5000$ and a complex-linear map $T$ from $\mathbb C^s$ to smooth functions. The restrictions distinguish all coefficient vectors modulo equality almost everywhere on $E$. Every nonzero $z$ satisfies

$$
\int_E \left(|Tz|^2-\sum_{j=1}^d |\partial_j(Tz)|^2\right)\,dx>0.
$$

The coordinate derivatives in [PlaneWave.lean](formal/PlaneWave.lean) use the derivative along each coordinate line. The spatial measure in the output is restricted Lebesgue volume. The dimension comparison uses the floor of the real target, including at integral targets.

| Step | Entry point | What has been proved |
|---|---|---|
| Gaussian projections | [Projection](formal/Projection.lean) | The product of one-dimensional Gaussian laws gives the required law in each direction. |
| Fourier identity | [Overlap](formal/Overlap.lean), [Regularize](formal/Regularize.lean), [FourierLaw](formal/FourierLaw.lean) | Translated overlaps are continuous. Gaussian damping gives the shifted identity, with Fatou at zero proving finiteness before removing the damping. |
| Concrete heat data | [Moments](formal/Moments.lean) | All nonnegative integer heat moments exist. The second is positive because the law gives the origin zero mass. Integration gives the polynomial combination in the paper. |
| Actual weights | [Weights](formal/Weights.lean) | The radial densities of Sections 3–4 normalize to probability measures supported in the frequency ball. The lens vanishes at and beyond its diameter. |
| Dimension parameters | [OpenSet](formal/OpenSet.lean) | Positivity of the envelope outside the lens, substitution of the Gaussian projections and the moment formulas into the trial theorem. |
| Finite matrices | [FiniteTrace.minorant](formal/FiniteTrace.lean) | Spectral decomposition of a Hermitian matrix gives a quadratic lower estimate for the number of positive eigenvalues. |
| Sampling | [Sampling.continuum](formal/Sampling.lean) | Integrate the finite estimate. The diagonal contributes separately, including when samples can coincide. Pass to the limit. |
| Extract a family | [KernelTrace.extract](formal/KernelTrace.lean) | If $L>0$ and $kQ<L^2$ for a bounded measurable Hermitian kernel, some finite matrix has a positive compression with more than $k$ columns. |
| Realize the family | [PlaneWave.trial_above](formal/Trial.lean) | The kernel matrix is the actual integrated quadratic form of a finite sum of plane waves, including derivatives. |
| Return to the domain | [PlaneWave.on_set](formal/Variational.lean) | Remove probability normalization and prove smoothness, linearity and independence modulo almost-everywhere equality. |
| Identify the quotient | [Difference](formal/Difference.lean) and [Lens](formal/Lens.lean) | Factor out the Fourier power, prove the change of variables and Fubini step, then identify the normalized lens integral. |
| Average the comparison | [SP24.shared_upper](formal/Phase.lean), [SP24.gaussian_phase](formal/Gaussian.lean) and [Lower.comparison](formal/Lower.lean) | Combine the binary shift estimate and Gaussian average with the supplied heat data and strict comparison. |
| Assemble the bound | [PlaneWave.weighted_domain](formal/Domain.lean) | Derive total spectral mass from the zero shift, the second shift from the first, positivity of the trace from support, and lens integrability from the comparison. |
| Positive energies | [PlaneWave.trials_at](formal/Rescale.lean) | For $R>0$, the trial family on $R E$ pulls back to one on $E$. The integrated energy gains $R^{2-d}$ and the Weyl term gains $R^d$. Theorem heat_estimate supplies the heat inequality on $R E$. |
| Compare dimensions | [PlaneWave.count_from_coordinates](formal/Domain.lean) | A low-mode coordinate map whose nullspace has nonpositive energy bounds the dimension of every positive family. The current variational proof bypasses this conditional lemma. |

**Mathematical attribution.** Compare [Ji, Lemma 2.1](https://arxiv.org/pdf/2612.21744v2) and [Hexagon, Lemmas 4.2 and 5.1](https://hexagonmath.org/pdf/2612.03993v1). The [pinned comparison sources](https://github.com/tomato414941/truth-mines/tree/45fecde3c061532d244bc91db44a8f0bf54636e1/TruthMines/NeumannCount) include finite_sample, positive_space and neumann_quarter. The last result has a different constant and explicitly returns square integrability of the functions and partial derivatives. Our rescaled output states smoothness and positive energy. For the bounded domains of Theorem 1 one can derive separate integrability from continuity on the compact closure. On general open sets of finite volume it is preferable to carry the plane-wave expansion or explicit integrability through the construction. Neither project's variational interface by itself supplies the spectral projection.

Here $L$ is the mean of the diagonal and $Q$ is the mean square of the kernel on two independent samples. The paper uses the same normalization after dividing the frequency density by its mass. [PlaneWave.trials_of_mean](formal/Domain.lean) takes the mean inequality and the identity $WQ=L^2\int K\,dP$ to the finite sampling step.

### Shift and envelope estimates

The shift proof integrates $ab+bc\le b+ac$ on binary triples. [Envelope.charts](formal/Envelope.lean) reduces the positivity test in Section 3 to the two substitutions $x=ht/(1+t)$ and $x=h+t$. Lean expands the polynomials over the rationals. The paper gives a uniform lower bound on each coefficient for convenient hand checking. The formal argument uses only positivity.

### The heat estimate in Section 2

[HeatBound.lean](formal/HeatBound.lean) proves the inequality for arbitrary positive scales and every nonempty bounded open set. It requires neither compact embedding nor a separately supplied spectral law.

1. [HeatKernel](formal/HeatKernel.lean) applies two independent Gaussian shifts to the indicator overlap. [HeatRegularity](formal/HeatRegularity.lean) identifies the density by uniqueness of characteristic functions and proves differentiability.
2. [Spline](formal/Spline.lean) applies the one-dimensional flux identity to a quadratic arc. [Edges](formal/Edges.lean) handles endpoint values 0 and 1 and proves integrability and cancellation of the translated fluxes. See equation (9a).
3. [LocalEnergy](formal/LocalEnergy.lean) bounds the nonnegative residual. [Fourth](formal/Fourth.lean) and [GaussSquare](formal/GaussSquare.lean) evaluate the fourth moment and the lower bound for a linear projection. [ResidualLimit](formal/ResidualLimit.lean) applies Fatou on the product of space and directions. The auxiliary scalar called b in these modules is c in the paper.
4. [HeatLimits](formal/HeatLimits.lean), [Energies](formal/Energies.lean) and [MeanLimit](formal/MeanLimit.lean) identify the limits using the exact Fourier moments. The discriminant gives the coefficient $8/9$.

### Lens estimates in Sections 3 and 4

Equations (10)–(15) use the paper's coordinate $x$. The unit-ball variable in Lean is $X=x/\sqrt d$.

| Step | Checked result |
|---|---|
| [Midpoint](formal/Midpoint.lean), [ScaledLens](formal/ScaledLens.lean), [Axis](formal/Axis.lean) | Rescaling both integrals cancels the probability normalization. A reflection identifies the actual ratio with the scalar function at $y=d\|\xi/(2r)\|^2$. |
| [RadialBall](formal/RadialBall.lean), [Shell](formal/Shell.lean), [Annulus](formal/Annulus.lean) | Unit-ball second moment at most two, $r^d\ge1/2$ and $M_d\ge1/40$ in the high range. |
| [Enclosure](formal/Enclosure.lean), [LensTail](formal/LensTail.lean) | A containing ball gives $K_d(y)\le9600(y+2)^2e^{-y/2}$ for $d\ge42$ and $0\le y<d$. The strict target for $d\ge2$ and $y\ge49$ follows, including empty lenses. |
| [Alternating](formal/Alternating.lean), [BallMoments](formal/BallMoments.lean), [Truncated](formal/Truncated.lean), [TaylorSums](formal/TaylorSums.lean) | The Taylor bounds use the actual integral moments. The unit-ball moments are evaluated recursively. |
| [FiniteCover](formal/FiniteCover.lean), [CellFloor](formal/CellFloor.lean) | Nested supports and growth control give (15). Concavity and the minimum over the two exponential endpoints handle either sign of the quadratic. A cover is a tree with matching endpoints at each join. |
| [PolarSlice](formal/PolarSlice.lean), [PolarLens](formal/PolarLens.lean), [CapSection](formal/CapSection.lean) | Fubini and radial integration give a signed axial coordinate and a transverse radius. The transverse polynomial integral is eliminated exactly for every moment, including displacement zero and empty sections. |

### Removing the finite-dimensional integrals

* [ArcChange](formal/ArcChange.lean) folds the signed section onto one half of the lens, then uses $a=\cos\theta-h$ with $h=\sqrt{y/d}$. Empty sections vanish. The angular interval includes both endpoints.
* [ArcDisk](formal/ArcDisk.lean) differentiates the disk integral, retaining the boundary term. [ArcFlux](formal/ArcFlux.lean) gives the interior recurrence. [ArcBoundary](formal/ArcBoundary.lean) gives the boundary recurrence and the nonzero boundary term at order zero.
* [SineCaps](formal/SineCaps.lean) proves the two parity cases of the initial angular integral. [ArcVolume](formal/ArcVolume.lean) derives the normalization and its strict positivity at zero displacement.
* [cap_moment_value](formal/CapRecurrence.lean) identifies capMoment with momentValue for every $d\ge2$, $0\le y\le d$ and every natural order. This proves the recurrence in (13) using the sine integral expression for the initial value. The optional beta-function notation is external.
* [PositiveSum](formal/PositiveSum.lean) proves the lower normalization sum positive for $2\le d\le41$. On the unit ball $ct\le17$ and the first omitted term has order at least 76. [endpoint_exact](formal/ScalarChecks.lean) matches the scalar formula to the integral bound including its radius factor.

### Dimensions two and three

[Planar](formal/Planar.lean) and [Three](formal/Three.lean) use [Dim02](formal/Dim02.lean) and [Dim03](formal/Dim03.lean). They apply the same criterion as dimensions 4 through 19.

### The high-dimensional comparison in Section 4

Write $z=1/d$ and $u=\sqrt y$. Run [HighAudit.lean](check/HighAudit.lean) to inspect the formulas and theorem statements. The reduction for $d\ge42$ consists of the following steps.

1. [HighMass](formal/HighMass.lean) combines the radial moment identities with a [primitive for the subtracted exponential terms](formal/RadialMajorant.lean) to establish (16) for the actual normalization.
2. [BallRatio](formal/BallRatio.lean) uses a [Wallis product and monotonicity on each parity class](formal/WallisBound.lean) to bound the ball-volume ratio. [HighPolar](formal/HighPolar.lean) gives (17) by changing the transverse radius to the depth variable.
3. [HighSection](formal/HighSection.lean) combines the normalization and [logarithmic bounds](formal/LogBudget.lean) with [the density estimate](formal/Density.lean). With the positive factor $1-0.831z-2.12z^2$ on the left, [HighIntegral](formal/HighIntegral.lean) bounds the lens integral by a Gaussian integral. The constant and [quartic](formal/QuarticMoment.lean) bounds apply separately before taking their minimum.
4. [GaussTail](formal/GaussTail.lean) proves the complementary error function formula, recurrence and monotonicity for the half-line moments. [Monomial](formal/Monomial.lean) proves (20). [MomentShift](formal/MomentShift.lean) turns multiplication by the two polynomial factors into shifts of the moment indices. Thus gaussian_value identifies the full sequence of integrals with the scalar recurrence.
5. [BandReduction](formal/BandReduction.lean) specializes the continuous tests to $z=1/d$. The implication from four bands to highChecks suffices. Only the replacement of the Gaussian integrals by their exact recurrence within each band is an equivalence.

### Global certificate for the Gaussian comparison

The manuscript gives a second proof of (19) on pages 20–21. It uses each prescribed choice of $s$ on its entire band. No subdivision in $u$ is needed.

1. [TranslatedTail](formal/TranslatedTail.lean) and [TailFraction](formal/TailFraction.lean) bound a shifted moment of order 24. [RationalSeed](formal/RationalSeed.lean) uses four errors in $[0,8105503]$. All moment orders at the same argument share one error.
2. [GlobalEnvelope](formal/GlobalEnvelope.lean) gives a polynomial minorant on the whole half-line. [FactorCut](formal/FactorCut.lean) bounds the normalization from above. [SmoothChoice](formal/SmoothChoice.lean) controls the minimum by a weighted average with weight $(2u/5)^{12}$.
3. [PolarFour](formal/PolarFour.lean), [FromBlend](formal/FromBlend.lean) and [RationalBands](formal/RationalBands.lean) reduce each quartic to five rational inequalities. Multiplication by the common positive denominator preserves the sign.
4. [SquareWitness](formal/SquareWitness.lean) proves positivity of the two square decompositions and nonnegativity of the error contributions. Splitting the coefficient list at degree 80 introduces no split of the domain. [GlobalRows](formal/GlobalRows.lean) specifies the twenty identities as existence of rational witnesses whose evaluation agrees for all $u\ge0$ and all real error vectors. Only the positivity proof needs bounds on the errors.

### How Lean checks the twenty witnesses

[PackCode](formal/PackCode.lean) computes a signed polynomial as two natural numbers in base $B=2^{6144}$, with a common denominator and a bound on the total coefficient mass. [PackSound](formal/PackSound.lean) gives the semantics of these four integers. The theorem D.eq proves injectivity when the mass is less than $B$. Equality of the packed numbers forces equality of the low digits modulo $B$, then of the remaining digits by induction. The bound prevents false positives due to carries.

[PackTest](formal/PackTest.lean) takes coefficient signs after multiplication by the other denominators. It generates both square blocks by weighted sums at the proposed pivots and division. All of this is witness generation. Truncation, natural subtraction or a bad pivot could produce an invalid candidate. The checker recomputes the polynomial identity, the mass bound and the strict sign conditions for the candidate. [PackedProof.sound](formal/PackedProof.lean) proves that acceptance gives rowIdentity, including the constant term and all four independent slopes. This proof also reconciles the moment and table recursions with rationalGaussian for every nonnegative displacement.

Each row is a closed theorem by kernel reduction. [HighClosed](formal/HighClosed.lean) proves the rational parameter matches, including the four exponential cuts, combines the identities in global_done, and proves count_high and trace_high under the original domain hypotheses. The [high-dimensional audit](logs/closed-audit.log) checks the three dependency graphs.

### One global comparison per dimension from 2 to 41

[CapPolynomial](formal/CapPolynomial.lean) integrates the derivative of $\sin^m\theta(1-\cos\theta)^i$. It proves a positive series for the cap and bounds its remainder for the entire range $0\le h\le1$. [CapAffine](formal/CapAffine.lean) proves that the original scalar sum depends on this single error through two polynomial recurrences. [FiniteMajorants](formal/FiniteMajorants.lean) handles the square root by six polynomial iterations, bounds the normalization and supplies the one-sided exponential estimates.

[FiniteAnalytic](formal/FiniteAnalytic.lean) proves that finiteAlgebra d implies the original lens estimate for that dimension. The final reduction uses the already proved results at 2, 3 and all dimensions from 42 onward. The first argument of both_of_polynomials is **middleAlgebra**. For each of the 38 dimensions it asks for a nonnegative upper bound on the normalization square root, a nonnegative bound on the coefficient multiplying the error, a remainder factor less than one, and positivity of polyGap on the whole unit interval.

The [external checker](check/finite_global.py) takes $C$ to be the sum of absolute coefficients of $A$. It clears denominators, takes $h=t/(1+t)$ and checks the inverse identity over the integers. Each transformed polynomial has either positive coefficients or a single square decomposition with positive residual coefficients. The [second calculation](check/finite_cross.py) obtains the same $A,B$ by expanding $(dh)^j(\cos\theta-h)^j$. For the raw cosine powers $L_k=\int_0^{\arccos h}\cos^k\theta\sin^{m-1}\theta\,d\theta$, differentiation of $\sin^m\theta\cos^{k-1}\theta$ gives $(m+k-1)L_k=h^{k-1}S^m+(k-1)L_{k-2}$, omitting the last term at $k=1$. The volume recurrence is applied in reverse order to the Taylor coefficients.

The kernel proof independently computes the polynomials. In [Projective](formal/Projective.lean) the pair $(P,k)$ represents $(1+t)^k f(t/(1+t))=P(t)$. The [radix lemma](formal/Radix.lean) interprets positive and negative coefficient arrays as natural numbers with a common denominator. Their total coefficient mass bounds every digit before any sign comparison. [Positive](formal/Positive.lean) reconstructs the nonnegative digits by a binary split and checks the constant term. [Widen](formal/Widen.lean) proves that changing the digit width at the final products preserves the represented polynomial.

[SquareTest](formal/SquareTest.lean) proposes the two exceptional coefficients by a modular remainder. [SquareSound](formal/SquareSound.lean) proves strict positivity from the exact identity, nonnegative quotient coefficients, a positive constant term and a positive exceptional coefficient. The proposal algorithm can fail without affecting soundness. The endpoint $h=1$ uses a separate constant evaluation. [LowerClosed](formal/LowerClosed.lean) supplies all 38 instances of middleAlgebra. The [external calculations](logs/polynomial-replay.log) use different pivots and a different ceiling for the cap coefficient.

The classical identification with the operator spectrum remains separate from the variational formulation.

## The ceiling for a single quadratic trace quotient

The ceiling concerns the infimum over inputs of the optimized quotient divided by the Weyl term. It imposes no upper bound on the Neumann count. It does not exclude a different argument for coefficient one.

### Continuous estimate proved in Lean

* [TraceEnergy](formal/TraceEnergy.lean) uses the positive denominator from full_trace and the normalization in [Arbitrary](formal/Arbitrary.lean). If the actual optimized quotient exceeds $C>0$, some probability supported in the unit ball satisfies $C E_c<1$. If the infimum exceeds $C$, this applies to every admissible domain.
* [PositiveGaussian](formal/PositiveGaussian.lean) expands the weighted Gaussian into a limit of positive rank-one sums. [HalfGaussian](formal/HalfGaussian.lean) evaluates the one-sided second moment and bounds the integral of the inverse squared clipped depth. [Remainder](formal/Remainder.lean) proves (30) with denominator $16\sqrt\pi c$. [Schwarz](formal/Schwarz.lean) converts this bound into a lower bound on the signed quadratic form.
* [LimitKernel](formal/LimitKernel.lean) assembles the three actual modes (32). For every real square-integrable function on $[0,16]$, the form is bounded below by $0.33$ times its squared norm. [Action](formal/Action.lean) and [WindowDual](formal/WindowDual.lean) prove the mapping, symmetry and positivity properties required for the integral dual estimate. [HalfLineDual](formal/HalfLineDual.lean) adds the tail and proves (35) for each nonnegative test function and every $0<\gamma\le0.33$. This conclusion does not require any numerical enclosure. The finite-dimensional operator estimates used before taking the radial limit are separate.
* [DualWitness](formal/DualWitness.lean) contains all 390 integers in order and the five groups of cells, left-open and right-closed. The length, breakpoints and square integrability are proved. The independent numerical check of the dual integral uses the same data. The equality of the Lean list, the original text and the PDF was checked separately.
* [TraceCeiling](formal/TraceCeiling.lean) gives an alternative argument that combines the preceding estimates with radialTransfer and witnessBound. It uses $C=0.73258$, scales the radial function by $C$, and takes $\epsilon=10^{-6}$. This yields the strict upper bound $0.7326$ without a maximizer assumption.

### From overlaps to four Gaussian integrals

At fixed dimension write $R$ for a strict diameter bound and assume $|B(0,2R)|\le B|\Omega|$. The constant $B$ may depend on dimension. The argument uses no frequency density.

* [SignalAverage](formal/SignalAverage.lean) averages translations by the difference of two independent points. [WindowBound](formal/WindowBound.lean) integrates over the doubled ball to bound the local Fourier integral. The Lean statement uses continuous factors, which suffice by [ClipSeparation](formal/ClipSeparation.lean).
* [CovEnergy](formal/CovEnergy.lean) identifies the normalized overlap integral with clipped energy. [CovStability](formal/CovStability.lean) bounds its change by $\delta C_d B E_c$ when an integrable replacement vanishes outside the radius and differs uniformly by at most $\delta$.
* [StripeSeries](formal/StripeSeries.lean) proves summability and integrability. [GaussianPair](formal/GaussianPair.lean) proves the Fourier identity and that the first three harmonics give a lower bound. Each transformed term is nonnegative even if the original cosine signal changes sign.
* [BaseHeat](formal/BaseHeat.lean) handles the remaining Gaussian in the base term. [UniformModel](formal/UniformModel.lean) proves that for any $b,\epsilon>0$ one domain works simultaneously for all probabilities with $E_c\le2$, giving $D_b\le E_c+\epsilon$, assuming the overlap construction.
* [ModelTransfer](formal/ModelTransfer.lean) uses $\min(1,\epsilon/2)$ in both steps to derive radialTransfer. The parameters $d,b$ are fixed before selecting the domain. The measure is chosen last.

### Uniform approximation of probability measures

For fixed dimension and tolerance, [smooth_reduction](formal/DensityTransfer.lean) picks one heat time before seeing the probability. No assumption on absolute continuity is used. This argument replaces the subsequence argument for the uniform consequence in Section 6. The stronger weak-limit statement in Section 5 remains a separate paper proof.

* [NoiseWindow](formal/NoiseWindow.lean) cuts off the Gaussian continuously and contracts its center. Each point in the open ball moves by at most $2/n$. [NoiseAverage](formal/NoiseAverage.lean) proves continuity, mass one and vanishing outside the open ball after averaging.
* [NoiseOverlap](formal/NoiseOverlap.lean) bounds every pair of kernels by completing the square after integration. The loss is $(1+1/n)^d(\pi^{d/2}/M_n)^2$, tending to one at fixed $d$.
* [BlurForm](formal/BlurForm.lean) transfers this estimate to the squared norm and controls the three remaining kernels by uniform continuity on the product of closed balls. Lean uses a Lebesgue density $h$. The paper uses $g=\omega_d h$ with normalized ball measure, so the diagonal term is $\alpha\omega_d\int_B h^2$.
* [soft_of_density](formal/DensityTransfer.lean) applies the approximation with error at most one, so the new energy cutoff is four. The radial argument applies to these continuous densities. Its conclusion gives SoftRadial with the original cutoff of three.

### Section 6 in depth coordinates

The following intermediate estimate applies after cutting the three convolutions to $0\le s,t\le16$ and replacing the displacement variable in the clipped factor by the fixed $y_j$. It keeps the diagonal term on the full half-line. The theorem [halfLine_projection](formal/HalfLineProjection.lean) takes a continuous nonnegative field $f$ with $\int\|f(s,\cdot)\|_2^2\,ds\le B$ and $\int\sqrt{\rho_d}\,x=1$. For any $B,\varepsilon>0$ the same threshold in $d$ works for every such field. It proves $x\ge0$, $x\in L^2$, $|1-\langle a,x\rangle|\le\varepsilon$ and

$$
\langle Ax,x\rangle+0.30\|(I-\Pi)f\|^2_{[0,16]\times S^{d-1}}
\le \mathrm{frozenEnergy}(f)+\varepsilon.
$$

Here $x(s)=\sqrt{|S^{d-1}|}\,\Pi f(s)$ and the sphere carries ordinary area. For the paper's normalized ball density $g$, the substitution is $f(s,u)=\sqrt{\rho_d(s)/(d\omega_d)}\,g(r_su)$ on the ball, extended by zero at and beyond depth $d/2$ for large $d$. It yields $x=\sqrt{\rho_d}\,\Pi g$. [LiftDensity](formal/LiftDensity.lean) implements this substitution for the Lebesgue density $h=g/\omega_d$.

* [SpherePolar](formal/SpherePolar.lean), [SphereGamma](formal/SphereGamma.lean) and [AngularRow](formal/AngularRow.lean) compute the spherical integral. [shell_exact](formal/ShellKernel.lean) includes both square-root Jacobians. [AngularGamma](formal/AngularGamma.lean) bounds the resulting integral by a tangent and an exponential. [RadialLimit](formal/RadialLimit.lean) and [RadialNorm](formal/RadialNorm.lean) give uniform convergence and weighted operator norm convergence to the existing kernel $G_y$.
* [SphereSchur](formal/SphereSchur.lean) compares the signed angular form with its constant row integral. [AngularLoss](formal/AngularLoss.lean) controls the remainder. [GaussianPositive](formal/GaussianPositive.lean) proves positivity of the other term. [shellCoercive](formal/ShellCoercive.lean) combines all three harmonics.
* [ShellSplit](formal/ShellSplit.lean) and [ShellProjection](formal/ShellProjection.lean) cancel the two cross terms exactly. [shell_limit](formal/ProjectedLimit.lean) identifies the radial operator with the three modes of the existing limit kernel up to a uniform error. [RadialMass](formal/RadialMass.lean) proves $\sqrt{\rho_d}\to a$ in $L^2(0,\infty)$ and bounds the mass error uniformly over varying profiles. The final step uses spherical Cauchy–Schwarz on the tail.

### From the original density to the radial profile

Theorem [density_radial](formal/RadialClosed.lean) proves the unchanged [DensityRadial](formal/DensityTransfer.lean) proposition. Its stronger form density_projection works for every sufficiently large dimension and only uses the density on the open unit ball. It gives an explicit profile, with absolute mass error at most $\varepsilon$.

1. [RawEnergy](formal/RawEnergy.lean) recovers the three normalized Gaussians from the Fourier prefactors of densityModes. For $Q_d\le4$ nonnegativity gives $\omega_d\int_B h^2\le 4/(12/25)<9$.
2. [GaussTilt](formal/GaussTilt.lean) sets $a=1/\sqrt d$. For a displacement with $Y=d|p-q|^2/4$, the increase from replacing $Y$ by $y$ in the clipped factor is at most $(14+98y)(y-Y)_+$. The Gaussian with parameter $y/(1+a)$ bounds the product of the original Gaussian and $(y-Y)_+$ after multiplication by $2yae^{1/2}$. [BallSchur](formal/BallSchur.lean) and [Freeze](formal/Freeze.lean) integrate this one-sided comparison against nonnegative densities.
3. [BallPolar](formal/BallPolar.lean), [DepthJac](formal/DepthJac.lean) and [BallDepth](formal/BallDepth.lean) prove the change of variables with Jacobian $\rho_d(s)/d$ for ordinary surface area. [DepthPair](formal/DepthPair.lean) restricts the two positive variables to the shell. [LiftDensity](formal/LiftDensity.lean) proves exact mass and norm identities on the whole half-line.
4. [ShellProduct](formal/ShellProduct.lean) and [ModeTransfer](formal/ModeTransfer.lean) identify each conjugated term with the corresponding shell integral. [freeze_energy](formal/FreezeEnergy.lean) proves (28) with explicit error $C\omega_d\int_B h^2/\sqrt d$, where $C=\sum_{j=1}^3\beta_j(14+98y_j)2y_je^{1/2}$. This bound is uniform in the density.
5. Choose $d$ so that $9C/\sqrt d<\varepsilon/2$ and apply halfLine_projection at tolerance $\varepsilon/2$. The resulting density_radial supplies the radial premise of trace_of_density. The [type check](check/Proofs.lean) also assigns this proof directly to DensityRadial.

### Finite sampling and deterministic selection

The [spatial target](formal/Stripes.lean) quantifies over all real translations, with a single sequence of domains. The random proof of the overlap lemma in Section 5 fixes a relation between cube size and array size. The Lean construction uses the freedom in Stripes to choose array size after tile width and accuracy. It proves the spatial statement needed by the trace argument, without claiming that the same estimates hold at the particular array size in the paper.

Write $\alpha=12/25$, $H=\texttt{stripeCorr}$, and $K(x)=\alpha^2+\alpha H(x)$. Write $C_{UV}(x)=\int 1_U(r)1_V(r+x)\,dr$ and $C_U=C_{UU}$.

1. **Sample a single tile.** [binary_field](formal/FieldClosed.lean) proves [BinaryField](formal/FieldKernel.lean) in every dimension. A finite list of sample positions admits a finite law on binary vectors with moments $\mathbb E b_i=\alpha$ and $\mathbb E b_i b_j=K(p_j-p_i)$. This includes repeated points and diagonal pairs.
2. **Fill entire subcubes.** For $Q=(-t,t)^d$ and $\eta>0$, [partition_ae](formal/Subcubes.lean) gives a disjoint partition up to null seams. [sample_patterns](formal/FieldSamples.lean) fills a subcube precisely when its centre has bit one. The occupancy is exactly $\alpha$ almost everywhere on $Q$. If $r,r+x$ have centres $p_i,p_j$, then $|(p_j-p_i)-x|$ is bounded by twice the subcube radius. The Gaussian series for $K$ is continuous by summable domination. Uniform continuity on a closed ball containing $Q-Q$ gives a single sufficiently fine partition for every displacement. [local_of_field](formal/FieldTransfer.lean) proves that the resulting finite family $S_a$ with weights $w_a$ satisfies
   $$\left|\sum_a w_a C_{S_a}(x)-K(x)C_Q(x)\right|\le \eta |Q|.$$
3. **Select labels.** Place $N$ translates of $Q$ at distinct lattice sites. For each site offset $z$ and ordered label pair, count matching ordered pairs of sites. [PairCounts](formal/PairCounts.lean) uses one shared draw on diagonal pairs and independent weights off the diagonal. Resampling a site changes each statistic by at most two. For the $m$ possible labels there are at most $N^2m^2$ statistics. [round_labels](formal/RoundLabels.lean) controls the sum of exponential weights of both signs by conditional averaging. For every $\epsilon>0$, [all_offsets](formal/AllOffsets.lean) gives one deterministic choice with all discrepancies at most $\epsilon N$ for sufficiently large $N$.
4. **Pass to real displacements.** For each real $x$, the sum $\sum_z C_Q(x-z)$ over distinct offsets is at most $|Q|$ by disjointness. Each individual pattern overlap is bounded by the corresponding cube overlap. Thus [spatial_error](formal/TileShift.lean) bounds the total error by $m^2\epsilon N|Q|$. With $\epsilon=\eta/(m^2+1)$ this is at most $\eta|B|$, where $B$ is the union of the tiles. The [exact mean](formal/TileMean.lean) is
   $$\alpha^2 C_B(x)+N\left(\sum_a w_a C_{S_a}(x)-\alpha^2 C_Q(x)\right).$$
5. **Normalize and take limits.** At zero displacement the marginal gives $\big||D|-\alpha|B|\big|\le\eta|B|$ for the selected domain $D$. For $0<\eta\le\alpha/2$, [realize](formal/Realization.lean) bounds the normalized error by $3\eta/\alpha$ uniformly in $x$. [BoxGeometry](formal/BoxGeometry.lean) gives a common strict diameter bound and a volume ratio depending only on $d$. The normalized cube overlaps tend to one by an [inner cube estimate](formal/BoxLimits.lean). The normalized box overlaps dominate them and are at most one. [stripes_of_local](formal/StripeAssembly.lean) uses $t=k+1$ and $\eta=\alpha/(2t)$ to fill every field of Stripes.

### Binary moments in Section 5

[ArcIndicator](formal/ArcIndicator.lean) uses the circle $\mathbb R/\mathbb Z$ with normalized Haar measure and the indicator $q$ of $(0,\alpha]$. The choice of endpoints differs from the open arc only on a null set for each point, hence also for a finite sample. Its Fourier coefficient is $c_0=\alpha$ and for nonzero $n$,
$$c_n=\frac{e^{-2\pi i n\alpha}-1}{-2\pi i n}.$$
[ArcEnergy](formal/ArcEnergy.lean) proves $2|c_n|^2=\alpha\beta_n$ for $n>0$. [phase_series](formal/PhaseFourier.lean) takes the inner product of two translated indicators in $L^2$, applies the circle Fourier basis, and pairs positive and negative indices. This gives, for all real $r,s$,
$$\int q(\theta+r/(2\pi))q(\theta+s/(2\pi))\,d\theta
=\alpha^2+\alpha\sum_{n\ge1}\beta_n\cos(n(s-r)).$$
The argument uses no pointwise convergence of a Fourier series at a jump.

[StripeSlope](formal/StripeSlope.lean) integrates each cosine against the isotropic Gaussian of variance $4y_0/d^2$ per coordinate. The projection identity gives $\exp(-2y_0 n^2|p_j-p_i|^2/d^2)$. The summable weights justify the interchange of integral and series. [PhaseSample](formal/PhaseSample.lean) uses the same slope and phase at every point. [FiniteBits](formal/FiniteBits.lean) pushes this product measure to the finite set of bit vectors. The diagonal identity $K(0)=\alpha$ yields [stripe_mass](formal/FieldClosed.lean), which states $\sum_{n\ge1}\beta_n=1-\alpha$.

### Compactness on finite unions

[WeakCut](formal/WeakCut.lean) restricts a state and its weak gradient to a subset. A test function supported there also works on the original domain, and the squared norm plus Dirichlet energy cannot increase. For measurable $V,W$, recover a state on their union from its two restrictions by keeping all of $V$ and only $W\setminus V$ from the second restriction. [L2Patch](formal/L2Patch.lean) proves each such map is 1-Lipschitz in $L^2$. [CompactUnion](formal/CompactUnion.lean) places the bounded Sobolev ball inside the continuous image of the product of the two compact closures. This step uses zero extension only in $L^2$. It makes no claim about weak derivatives of zero extensions. [rellich_pieces](formal/ConvexTransfer.lean) iterates the argument over the finite cover.

### Compactness on a convex set

Fix a bounded open convex set $V$ of diameter less than $\delta$. For a complex state $u$ and a weak gradient $g$, [poincare](formal/Poincare.lean) proves the existence of a constant $z$ with
$$
\int_V |u-z|^2 \le 4\cdot 2^d\delta^2 \sum_j \|g_j\|_2^2.
$$
The constant need not be optimal. The argument works for arbitrarily thin pieces and permits empty pieces.

* [Blur](formal/Blur.lean) convolves the zero extensions with a nonnegative smooth kernel of integral one. Convolving the sum of squared gradient components gives a nonnegative density of exactly the original total energy. [Interior](formal/Interior.lean) differentiates the convolution using the weak identity only where the translated kernel has support in $V$. No derivative across the boundary is used.
* [ChordInterior](formal/ChordInterior.lean) supplies almost everywhere convergence and a common interior radius for each fixed segment. [HalfChord](formal/HalfChord.lean) integrates from each endpoint to the midpoint. [Sweep](formal/Sweep.lean) changes variables at fixed $y,t$ by $x\mapsto(1-t/2)x+(t/2)y$, with inverse Jacobian at most $2^d$. [ChordLimit](formal/ChordLimit.lean) uses Fatou's lemma on pairs and [select_constant](formal/PairFatou.lean) chooses a constant by averaging.
* [ConvexMesh](formal/ConvexMesh.lean) intersects the set with a finite grid of open cubes, ignoring a null set of seams. The squared norm and Dirichlet energy split exactly. [CellSpan](formal/CellSpan.lean) represents the approximants in the span of the cell indicators. [FiniteApprox](formal/FiniteApprox.lean) obtains finite nets of every positive radius for the full energy ball. Completeness gives [convex_rellich](formal/RellichClosed.lean) and hence the original stripe construction.

### Global polynomial trial

The last step uses the freedom to choose any real square-integrable trial in [scaled_dual](formal/HalfLineDual.lean). Write $h=\max(0.15,s)$, $p=1_{s>0.2}P$ and $u=hp$ with $P$ the degree-58 polynomial in [TrialCode](formal/TrialCode.lean). Each coefficient is the difference of its two integers divided by $10^{90}$. Let $r=h(a-Au)$, $v=1_{s\le0.2}(0.025+0.103s-0.83(h-0.15))$. Since $v\ge0$ and $pv=0$, [dual_point](formal/ScaledDual.lean) bounds the window integrand by $(ha+r)p+150(r+v)^2$.

* [Factors](formal/Factors.lean) bounds the three harmonic coefficients. [KernelTaylor](formal/KernelTaylor.lean) and [ActionError](formal/ActionError.lean) approximate $a$ by $q$ and $h(s)K(s,t)h(t)$ by $L(s,t)$ using Taylor polynomials of orders 45 and 79. The uniform errors for the scaled source and kernel are at most $10^{-7}$ and $11\cdot10^{-7}$ respectively.
* [RawMoments](formal/RawMoments.lean) integrates monomials against $p$. [PolynomialRow](formal/PolynomialRow.lean) expands translated powers. [PolynomialAction](formal/PolynomialAction.lean) sums the rows. The three KernelBatch files check coefficient identities for the three powers of the integration variable outside the Gaussian. [ConvolutionCheck](formal/ConvolutionCheck.lean) combines the identities, and [DualClosed](formal/DualClosed.lean) proves the resulting polynomial formula for $Lp$ on the whole window.
* Write $R=hq-0.48h^2p-Lp$. [MomentBridge](formal/MomentBridge.lean) proves $\int p^2\le2$, $\int(hq+R)p\le0.73244$ and $\int(R+v)^2\le10^{-7}$ using [packed polynomial integration](formal/PackedIntegral.lean). The two breakpoints come from the definitions of $h$ and $p$. All terms in the squared error are added before comparison.
* Thus $\int|p|\le6$ and $|r-R|\le10^{-5}$. [ScoreBound](formal/ScoreBound.lean) gives the window bound $0.73255$. The tail adds at most $0.00001$. [trace_by_trial](formal/ScaledDual.lean) uses the stripe construction and radial limit at tolerance $10^{-6}$ with $C=0.73258$. This proves the strict upper bound in [TraceClaim](formal/Target.lean).

The theorem `trace_of_witness` takes `witnessBound` for the separate step-function trial. Its specific integral bound remains external. The polynomial proof uses no such hypothesis.

The targets concern the variational count and kernel quotient. Identifying the corresponding operators and extending the result to arbitrary measurable sets lie outside these two targets.

## Review and reproduction

See [README.md](README.md) for setup. The [checker](formal/check.sh) appends a report command for each named theorem to a temporary copy of [Audit.lean](formal/Audit.lean). It checks that every declaration produced a report and rejects unexpected dependencies.

A passing audit certifies the statements as written. Compare the target definitions with the hypotheses of the manuscript when applying them.

### Combined dependency check

To inspect all 1,200 named theorems plus the three named probability instances in one traversal, run from the formal directory after preparing the Lake dependencies.

~~~sh
lake build Audit
lake env lean ../check/ClosedAudit.lean
lake env lean ../check/CapAudit.lean
lake env lean ../check/HighAudit.lean
lake env lean ../check/Proofs.lean
python3 ../check/joint.py > .lake/JointCheck.lean
lake env lean .lake/JointCheck.lean
python3 ../check/replay.py > .lake/ReplayCheck.lean
lake env lean -s65536 .lake/ReplayCheck.lean
~~~

The [joint report](logs/joint.log) lists the union of their axiom dependencies. The [statement log](logs/statements.log) is essential for interpreting the assumptions.

The [full kernel replay](logs/kernel-v24.log) checks 3,694 safe nonpartial declarations across all 327 modules. It starts from the Mathlib imports and adds the project declarations in dependency order. The checker compares the full type and proof of any repeated public equation theorem before reusing it. Other duplicate declarations stop the replay.
