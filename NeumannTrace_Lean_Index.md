# Lean theorem index

**Zhang Yiming** · NeumannTrace v0.24.0 · Lean and Mathlib 4.22.0

The index lists 1,200 named theorem signatures by module. Hypotheses in intermediate lemmas remain visible. The count includes auxiliary and conditional lemmas.

## Main results

| Result | Implementation |
|---|---|
| Variational counting bound | [PlaneWave.count_all](formal/LowerClosed.lean) |
| Kernel quotient bounds | [PlaneWave.trace_bounds](formal/TraceClosed.lean) |
| Eigenvalue corollary, checked separately | [PlaneWave.eigenvalue_lt](check/Eigenvalue.lean) |

See the [target definitions](formal/Target.lean), [proof guide](FORMALIZATION.md), [source notes](SOURCES.md) and [release check](check/Release.lean). The theorem index covers the active library. The corollary is a separate check.

## [Phase.lean](formal/Phase.lean)

### 1 · `SP24.shared_upper`

```lean
@SP24.shared_upper : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → ℝ},
  MeasureTheory.Integrable f μ →
    (∀ (x : X), f x = 0 ∨ f x = 1) →
      0 < ∫ (x : X), f x ∂μ →
        ∀ {τ : X → X},
          MeasureTheory.MeasurePreserving τ μ μ →
            MeasurableEmbedding τ → 2 * SP24.overlap μ f τ - SP24.overlap μ f (τ ∘ τ) ≤ 1
```

### 2 · `SP24.average_bound`

```lean
@SP24.average_bound : ∀ {X : Type u_1} [inst : MeasurableSpace X] {Z : Type u_2} [inst_1 : MeasurableSpace Z]
  (ν : MeasureTheory.Measure Z) [MeasureTheory.IsProbabilityMeasure ν] {μ : MeasureTheory.Measure X} {f : X → ℝ},
  MeasureTheory.Integrable f μ →
    (∀ (x : X), f x = 0 ∨ f x = 1) →
      0 < ∫ (x : X), f x ∂μ →
        ∀ (τ : Z → X → X),
          (∀ (z : Z), MeasureTheory.MeasurePreserving (τ z) μ μ) →
            (∀ (z : Z), MeasurableEmbedding (τ z)) →
              ∫ (z : Z), 2 * SP24.overlap μ f (τ z) - SP24.overlap μ f (τ z ∘ τ z) ∂ν ≤ 1
```

## [Gaussian.lean](formal/Gaussian.lean)

### 3 · `SP24.normal_cos`

```lean
SP24.normal_cos : ∀ (u t : ℝ),
  ∫ (x : ℝ), Real.cos (t * x) ∂ProbabilityTheory.gaussianReal 0 (u ^ 2 / 3).toNNReal =
    Real.exp (-(u ^ 2 / 3) * t ^ 2 / 2)
```

### 4 · `SP24.average_cos`

```lean
@SP24.average_cos : ∀ {Y : Type u_1} {Z : Type u_2} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  (p : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure p] (ν : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure ν] (u : Y → ℝ) (θ : Y → Z → ℝ),
  Measurable (Function.uncurry θ) →
    (∀ (y : Y), MeasureTheory.Measure.map (θ y) ν = ProbabilityTheory.gaussianReal 0 (u y ^ 2 / 3).toNNReal) →
      ∀ (t : ℝ), ∫ (y : Y), Real.exp (-(u y ^ 2 / 3) * t ^ 2 / 2) ∂p = ∫ (z : Z), ∫ (y : Y), Real.cos (t * θ y z) ∂p ∂ν
```

### 5 · `SP24.gaussian_phase`

```lean
@SP24.gaussian_phase : ∀ {Y : Type u_1} {Z : Type u_2} [inst : MeasurableSpace Y] [inst_1 : MeasurableSpace Z]
  (p : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure p] (ν : MeasureTheory.Measure Z)
  [MeasureTheory.IsProbabilityMeasure ν] (u : Y → ℝ) (θ : Y → Z → ℝ),
  Measurable (Function.uncurry θ) →
    Measurable u →
      (∀ (y : Y), MeasureTheory.Measure.map (θ y) ν = ProbabilityTheory.gaussianReal 0 (u y ^ 2 / 3).toNNReal) →
        ∀ (a b : Z → ℝ),
          (∀ (z : Z), a z = ∫ (y : Y), Real.cos (θ y z) ∂p) →
            (∀ (z : Z), b z = ∫ (y : Y), Real.cos (2 * θ y z) ∂p) →
              ∫ (y : Y), SP24.phi (u y) ∂p = ∫ (z : Z), 2 * a z - b z ∂ν
```

## [Lower.lean](formal/Lower.lean)

### 6 · `Lower.normalized_phase`

```lean
@Lower.normalized_phase : ∀ {v τ y : ℝ}, v ^ 2 = 6 * τ * y → SP24.phi v = 2 * Real.exp (-τ * y) - Real.exp (-4 * τ * y)
```

### 7 · `Lower.positive_phase`

```lean
Lower.positive_phase : ∀ (x : ℝ), 0 < SP24.phi x
```

### 8 · `Lower.heat`

```lean
Lower.heat : ∀ (a b c β : ℝ), 0 < c → 8 / 9 * b ^ 2 ≤ (1 - a) * c → a + 16 / 9 * β * b - 8 / 9 * β ^ 2 * c ≤ 1
```

### 9 · `Lower.mass_chain`

```lean
Lower.mass_chain : ∀ (x₀ x₁ x₂ x₃ x₄ a w z s : ℝ),
  0 < a →
    0 ≤ w →
      0 ≤ s →
        0 ≤ x₄ →
          a * x₀ = 1 + w * x₁ →
            (a + 2 * z) * x₁ = x₀ + w * x₂ →
              (a + 4 * z) * x₂ = 2 * x₁ + w * x₃ →
                (a + 6 * z) * x₃ = 3 * x₂ + w * x₄ →
                  ∀ (N D H : ℝ),
                    N = (a + 4 * z) * (a + 6 * z) - 3 * w →
                      D = (a + 2 * z) * N - 2 * w * (a + 6 * z) →
                        H = a * D - w * N → 0 < H → (s * D + N) / H ≤ s * x₀ + x₁
```

### 10 · `Lower.strict_average`

```lean
@Lower.strict_average : ∀ {Y : Type u_1} [inst : MeasurableSpace Y] {P₀ : MeasureTheory.Measure Y}
  [MeasureTheory.IsProbabilityMeasure P₀] {k u : Y → ℝ},
  MeasureTheory.Integrable k P₀ →
    MeasureTheory.Integrable (fun y => u y) P₀ →
      (∀ (y : Y), k y < 5000 / 3617 * u y) → ∫ (y : Y), k y ∂P₀ < 5000 / 3617 * ∫ (y : Y), u y ∂P₀
```

### 11 · `Lower.comparison`

```lean
@Lower.comparison : ∀ {Y : Type u_1} [inst : MeasurableSpace Y] (P : MeasureTheory.Measure Y)
  [MeasureTheory.IsProbabilityMeasure P] (k u ψ : Y → ℝ),
  Measurable k →
    (∀ (y : Y), 0 ≤ k y) →
      Measurable u →
        MeasureTheory.Integrable ψ P →
          ∫ (y : Y), SP24.phi (u y) ∂P ≤ 1 →
            ∫ (y : Y), ψ y ∂P ≤ 1 →
              ∀ (m : ℝ),
                0 ≤ m →
                  m ≤ 1 →
                    (∀ (y : Y), k y < 5000 / 3617 * ((1 - m) * SP24.phi (u y) + m * ψ y)) →
                      ∫ (y : Y), k y ∂P < 5000 / 3617
```

## [Heat.lean](formal/Heat.lean)

### 12 · `Heat.phi_deriv`

```lean
Heat.phi_deriv : ∀ (t : ℝ), 0 < Heat.D t → HasDerivAt Heat.phi (-2 / Heat.D t - Heat.phi t ^ 2) t
```

### 13 · `Heat.flux_deriv`

```lean
@Heat.flux_deriv : ∀ {u v w : ℝ → ℝ} {x : ℝ},
  0 < Heat.D (u x) →
    HasDerivAt u (v x) x →
      HasDerivAt v (w x) x →
        HasDerivAt (Heat.flux u v)
          (w x ^ 2 - 8 / 9 * (v x ^ 4 / Heat.D (u x)) - (w x - 2 / 3 * Heat.phi (u x) * v x ^ 2) ^ 2) x
```

### 14 · `Heat.line`

```lean
@Heat.line : ∀ {u v w : ℝ → ℝ},
  (∀ (x : ℝ), 0 < Heat.D (u x)) →
    (∀ (x : ℝ), HasDerivAt u (v x) x) →
      (∀ (x : ℝ), HasDerivAt v (w x) x) →
        Filter.Tendsto (Heat.flux u v) Filter.atBot (nhds 0) →
          Filter.Tendsto (Heat.flux u v) Filter.atTop (nhds 0) →
            MeasureTheory.Integrable (fun x => w x ^ 2) MeasureTheory.volume →
              MeasureTheory.Integrable (fun x => v x ^ 4 / Heat.D (u x)) MeasureTheory.volume →
                MeasureTheory.Integrable (fun x => (w x - 2 / 3 * Heat.phi (u x) * v x ^ 2) ^ 2) MeasureTheory.volume →
                  8 / 9 * ∫ (x : ℝ), v x ^ 4 / Heat.D (u x) ≤ ∫ (x : ℝ), w x ^ 2
```

### 15 · `Heat.moment`

```lean
@Heat.moment : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {h f : X → ℝ},
  (∀ (x : X), 0 < h x) →
    MeasureTheory.Integrable h μ →
      MeasureTheory.Integrable f μ →
        MeasureTheory.Integrable (fun x => f x ^ 2 / h x) μ →
          0 < ∫ (x : X), h x ∂μ →
            ∀ {L : ℝ},
              8 / 9 * ∫ (x : X), f x ^ 2 / h x ∂μ ≤ L → 8 / 9 * (∫ (x : X), f x ∂μ) ^ 2 ≤ (∫ (x : X), h x ∂μ) * L
```

## [Bands.lean](formal/Bands.lean)

### 16 · `Bands.F_deriv`

```lean
@Bands.F_deriv : ∀ {z q : ℝ}, 0 < z → z * q < 1 → HasDerivAt (Bands.F z) (Bands.slopeF z q) q
```

### 17 · `Bands.peak`

```lean
@Bands.peak : ∀ {z q : ℝ}, 0 < z → z * 3 < 1 → z * q < 1 → Bands.F z q ≤ Bands.F z 3
```

### 18 · `Bands.exp2`

```lean
@Bands.exp2 : ∀ {x : ℝ}, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2
```

### 19 · `Bands.expansion`

```lean
Bands.expansion : ∀ (D z : ℝ),
  have x := z * D ^ 2 / 4 + z ^ 2 * D ^ 2 * (2 * D + 9) / 12;
  1 - x + x ^ 2 / 2 =
    1 - D ^ 2 / 4 * z + (D ^ 4 / 32 - 3 * D ^ 2 / 4 - D ^ 3 / 6) * z ^ 2 + (3 * D ^ 4 / 16 + D ^ 5 / 24) * z ^ 3 +
      (9 * D ^ 4 / 32 + D ^ 5 / 8 + D ^ 6 / 72) * z ^ 4
```

### 20 · `Bands.bernstein4`

```lean
Bands.bernstein4 : ∀ (p q r s t x : ℝ),
  0 ≤ x →
    x ≤ 1 →
      p < 0 →
        p + q / 4 < 0 →
          p + q / 2 + r / 6 < 0 →
            p + 3 * q / 4 + r / 2 + s / 4 < 0 →
              p + q + r + s + t < 0 → p + q * x + r * x ^ 2 + s * x ^ 3 + t * x ^ 4 < 0
```

## [Mass.lean](formal/Mass.lean)

### 21 · `Mass.hpos`

```lean
@Mass.hpos : ∀ {z : ℝ}, 0 ≤ z → 0 < Mass.H z
```

### 22 · `Mass.left`

```lean
@Mass.left : ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 / 40 → 0 ≤ Mass.gap (23304 / 100000) z
```

### 23 · `Mass.right`

```lean
@Mass.right : ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 / 40 → 0 ≤ Mass.gap (23493 / 100000) z
```

### 24 · `Mass.bound`

```lean
@Mass.bound : ∀ {s z : ℝ},
  0 ≤ z → z ≤ 1 / 40 → 23304 / 100000 ≤ s → s ≤ 23493 / 100000 → (1 + 308 / 1000 * z) * Mass.M s ≤ Mass.estimate s z
```

## [Envelope.lean](formal/Envelope.lean)

### 25 · `Envelope.series_le`

```lean
@Envelope.series_le : ∀ {x : ℝ}, 0 ≤ x → Envelope.series x ≤ Real.exp x
```

### 26 · `Envelope.sufficient`

```lean
@Envelope.sufficient : ∀ {m b δ τ y : ℝ},
  m ≤ 1 → 0 < δ → 14 / 5 * δ ≤ 3 * τ → 0 ≤ y → 0 < Envelope.test m (b / δ) (δ * y) → 0 < Envelope.H m b δ τ y
```

### 27 · `Envelope.charts`

```lean
Envelope.charts : ∀ (f : ℝ → ℝ) (r : ℝ),
  0 < r → (∀ (t : ℝ), 0 ≤ t → 0 < f (r * t / (1 + t))) → (∀ (t : ℝ), 0 ≤ t → 0 < f (t + r)) → ∀ {x : ℝ}, 0 ≤ x → 0 < f x
```

### 28 · `Envelope.poly0`

```lean
@Envelope.poly0 : ∀ {x : ℝ}, 0 ≤ x → 0 < Envelope.test (99 / 500) (1 / 2 / (223 / 2000)) x
```

### 29 · `Envelope.row0`

```lean
@Envelope.row0 : ∀ {y τ : ℝ}, 0 ≤ y → 9 / 80 ≤ τ → 0 < Envelope.H (99 / 500) (1 / 2) (223 / 2000) τ y
```

### 30 · `Envelope.poly1`

```lean
@Envelope.poly1 : ∀ {x : ℝ}, 0 ≤ x → 0 < Envelope.test (11 / 50) (251 / 500 / (29 / 250)) x
```

### 31 · `Envelope.row1`

```lean
@Envelope.row1 : ∀ {y τ : ℝ}, 0 ≤ y → 109 / 1000 ≤ τ → 0 < Envelope.H (11 / 50) (251 / 500) (29 / 250) τ y
```

### 32 · `Envelope.poly2`

```lean
@Envelope.poly2 : ∀ {x : ℝ}, 0 ≤ x → 0 < Envelope.test (213 / 1000) (4857 / 10000 / (11 / 100)) x
```

### 33 · `Envelope.row2`

```lean
@Envelope.row2 : ∀ {y τ : ℝ}, 0 ≤ y → 2143 / 20000 ≤ τ → 0 < Envelope.H (213 / 1000) (4857 / 10000) (11 / 100) τ y
```

## [Tails.lean](formal/Tails.lean)

### 34 · `Tails.quadratic`

```lean
@Tails.quadratic : ∀ {D s x E : ℝ},
  49 ≤ x → 0 ≤ s → 2 ≤ D * 49 → 0 < E → E ≤ Real.exp (D * 49) → (x + s) ^ 2 * Real.exp (-D * x) ≤ (49 + s) ^ 2 / E
```

### 35 · `Tails.tailH`

```lean
@Tails.tailH : ∀ {m b δ τ y E : ℝ},
  0 ≤ m →
    m ≤ 1 →
      0 ≤ b →
        0 ≤ τ →
          49 ≤ y →
            2 ≤ δ * 49 →
              0 < E →
                E ≤ Real.exp (δ * 49) →
                  28 / 100 < 1 - m - 8 * m * b ^ 2 / 9 * (49 ^ 2 / E) → 28 / 100 < Envelope.H m b δ τ y
```

### 36 · `Tails.row0`

```lean
@Tails.row0 : ∀ {y τ : ℝ}, 49 ≤ y → 0 ≤ τ → 28 / 100 < Envelope.H (198 / 1000) (1 / 2) (1115 / 10000) τ y
```

### 37 · `Tails.row1`

```lean
@Tails.row1 : ∀ {y : ℝ}, 49 ≤ y → 28 / 100 < Envelope.H (22 / 100) (502 / 1000) (116 / 1000) (109 / 1000) y
```

### 38 · `Tails.row2`

```lean
@Tails.row2 : ∀ {y : ℝ}, 49 ≤ y → 28 / 100 < Envelope.H (213 / 1000) (4857 / 10000) (11 / 100) (10715 / 100000) y
```

### 39 · `Tails.high_tail`

```lean
@Tails.high_tail : ∀ {y : ℝ},
  49 ≤ y →
    9 * (y + 5) ^ 2 * Real.exp (-(1 / 2 - 10715 / 100000) * y) <
      5000 / 3617 * Envelope.H (213 / 1000) (4857 / 10000) (11 / 100) (10715 / 100000) y
```

## [Upper.lean](formal/Upper.lean)

### 40 · `Upper.decomp`

```lean
@Upper.decomp : ∀ {s t : ℝ},
  0 < s → 0 < t → ∀ (y : ℝ), Upper.K s t y = (1 + y / s) * (1 + y / t) + (s - t) ^ 2 / (4 * s * t)
```

### 41 · `Upper.atleast`

```lean
@Upper.atleast : ∀ {s t y : ℝ}, 0 < s → 0 < t → 0 ≤ y → 1 ≤ Upper.K s t y
```

### 42 · `Upper.lower_side`

```lean
@Upper.lower_side : ∀ {s c t y : ℝ}, 0 < s → s ≤ c → c ≤ t → 0 ≤ y → Upper.K c t y ≤ Upper.K s t y
```

### 43 · `Upper.cutoff`

```lean
@Upper.cutoff : ∀ {s t c y : ℝ}, 0 < s → 0 < t → 0 < c → 0 ≤ y → Upper.K (max c s) (max c t) y ≤ Upper.K s t y
```

### 44 · `Upper.hs_point`

```lean
@Upper.hs_point : ∀ {t v c : ℝ},
  0 ≤ t →
    0 ≤ v →
      0 < c →
        have S := max c (t + v);
        have T := max c t;
        (S - T) ^ 4 / (S ^ 2 * T ^ 2) ≤ v ^ 2 / T ^ 2
```

### 45 · `Upper.positive_part`

```lean
@Upper.positive_part : ∀ {γ x y : ℝ}, 0 < γ → 0 ≤ x → 2 * y * x - γ * x ^ 2 ≤ max 0 y ^ 2 / γ
```

### 46 · `Upper.integral_dual`

```lean
@Upper.integral_dual : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {γ : ℝ},
  0 < γ →
    ∀ {x u a bx bu : X → ℝ},
      (∀ᵐ (t : X) ∂μ, 0 ≤ x t) →
        MeasureTheory.Integrable (fun t => 2 * a t * x t - (bx t + γ * x t) * x t) μ →
          MeasureTheory.Integrable (fun t => bu t * u t) μ →
            MeasureTheory.Integrable (fun t => max 0 (a t - bu t) ^ 2) μ →
              MeasureTheory.Integrable (fun t => (bx t - bu t) * (x t - u t)) μ →
                MeasureTheory.Integrable (fun t => bu t * x t - bx t * u t) μ →
                  0 ≤ ∫ (t : X), (bx t - bu t) * (x t - u t) ∂μ →
                    ∫ (t : X), bu t * x t - bx t * u t ∂μ = 0 →
                      ∫ (t : X), 2 * a t * x t - (bx t + γ * x t) * x t ∂μ ≤
                        ∫ (t : X), bu t * u t ∂μ + (∫ (t : X), max 0 (a t - bu t) ^ 2 ∂μ) / γ
```

### 47 · `Upper.ray`

```lean
@Upper.ray : ∀ {m e bound : ℝ}, 0 ≤ m → 0 < e → (∀ (t : ℝ), 0 ≤ t → 2 * t * m - t ^ 2 * e ≤ bound) → m ^ 2 / e ≤ bound
```

### 48 · `Upper.angular_projection`

```lean
@Upper.angular_projection : ∀ {V : Type u_1} [inst : NormedAddCommGroup V] [inst_1 : InnerProductSpace ℝ V]
  (A : V →ₗ[ℝ] V) (x y : V),
  inner ℝ (A x) y = 0 → inner ℝ (A y) x = 0 → 0 ≤ inner ℝ (A y) y → inner ℝ (A x) x ≤ inner ℝ (A (x + y)) (x + y)
```

## [Coercive.lean](formal/Coercive.lean)

### 49 · `Coercive.weight_le`

```lean
@Coercive.weight_le : ∀ {j : ℝ}, 0 < j → Coercive.weight j ≤ 25 / (54 * j ^ 2)
```

### 50 · `Coercive.estimates`

```lean
@Coercive.estimates : ∀ {j L h : ℝ},
  0 < j →
    0 < L → L ≤ Real.exp (Coercive.Y j) → 0 ≤ h → 5 * j / 4 ≤ 4 * L * h ^ 2 → Coercive.loss j ≤ 25 / (54 * j ^ 2) * h
```

### 51 · `Coercive.three_modes`

```lean
Coercive.three_modes : 33 / 100 < 12 / 25 - (Coercive.loss 1 + Coercive.loss 2 + Coercive.loss 3)
```

## [Cells.lean](formal/Cells.lean)

### 52 · `Cells.factorial`

```lean
Cells.factorial : ∀ (n : ℕ), 6 ^ n * n.factorial ≤ (2 * n + 1).factorial
```

### 53 · `Cells.sinh_estimate`

```lean
@Cells.sinh_estimate : ∀ {x : ℝ}, 0 ≤ x → Real.sinh x ≤ x * Real.exp (x ^ 2 / 6)
```

### 54 · `Cells.sinh_ratio`

```lean
Cells.sinh_ratio : ∀ (x : ℝ), (if x = 0 then 1 else Real.sinh x / x) ≤ Real.exp (x ^ 2 / 6)
```

### 55 · `Cells.log_bounds`

```lean
@Cells.log_bounds : ∀ {x v b : ℝ},
  0 < b → b ≤ x → b ≤ x + v → -(v ^ 2 / (2 * b ^ 2)) ≤ Cells.err x v ∧ Cells.err x v ≤ 0
```

### 56 · `Cells.rectangle`

```lean
@Cells.rectangle : ∀ {v w v' w' S T y b c : ℝ},
  0 < y →
    0 < b →
      0 < c →
        b ≤ S →
          b ≤ S + v' →
            c ≤ T →
              c ≤ T + w' →
                v' ^ 2 ≤ v ^ 2 →
                  w' ^ 2 ≤ w ^ 2 →
                    have R :=
                      -((v - w) ^ 2 / (8 * y)) + 2 * Cells.err (S + T + 2 * y) (v' + w') - Cells.err S v' -
                        Cells.err T w';
                    -(1 / (4 * y) + 1 / (2 * y ^ 2)) * (v ^ 2 + w ^ 2) ≤ R ∧
                      R ≤ v' ^ 2 / (2 * b ^ 2) + w' ^ 2 / (2 * c ^ 2)
```

## [Passage.lean](formal/Passage.lean)

### 57 · `Passage.moved`

```lean
@Passage.moved : ∀ {A a h t L : ℝ},
  0 < a →
    a ≤ A →
      0 ≤ t →
        t ≤ h →
          0 ≤ L →
            ∀ (x : ℝ),
              (A + t / 2) ^ 2 * Real.exp (x + L * t) ≤ A ^ 2 * Real.exp x * (Real.exp (L * h) * (1 + h / (2 * a)) ^ 2)
```

### 58 · `Passage.cover`

```lean
@Passage.cover : ∀ {X : Type u_1} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {g f : X → ℝ} {L M E : ℝ},
  MeasureTheory.Integrable g μ →
    MeasureTheory.Integrable f μ →
      (∀ᵐ (x : X) ∂μ, g x ≤ f x * L) → 0 ≤ L → ∫ (x : X), f x ∂μ ≤ M → M * L < E → ∫ (x : X), g x ∂μ < E
```

### 59 · `Passage.fixed_dimension`

```lean
@Passage.fixed_dimension : ∀ {C m : ℝ},
  0 ≤ C →
    ∀ {e err : ℕ → ℝ},
      Filter.Tendsto err Filter.atTop (nhds 0) →
        (∀ᶠ (n : ℕ) in Filter.atTop, C * e n ≤ 1 + err n) →
          (∀ (δ : ℝ), 0 < δ → ∀ᶠ (n : ℕ) in Filter.atTop, m - δ ≤ e n) → C * m ≤ 1
```

### 60 · `Passage.dimension_limit`

```lean
@Passage.dimension_limit : ∀ {m p err : ℕ → ℝ} {C D : ℝ},
  0 ≤ C →
    0 < D →
      (∀ᶠ (d : ℕ) in Filter.atTop, C * m d ≤ 1) →
        (∀ᶠ (d : ℕ) in Filter.atTop, p d ^ 2 / D ≤ m d + err d) →
          Filter.Tendsto p Filter.atTop (nhds 1) → Filter.Tendsto err Filter.atTop (nhds 0) → C ≤ D
```

### 61 · `Passage.decimal`

```lean
@Passage.decimal : ∀ {C D : ℝ}, C ≤ D → D ≤ 7325526097580223318967 / 10 ^ 22 → C < 3663 / 5000
```

## [FiniteTrace.lean](formal/FiniteTrace.lean)

### 62 · `FiniteTrace.spectral_count`

```lean
@FiniteTrace.spectral_count : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) {N : ℕ},
  FiniteTrace.IndexBound A N → Fintype.card { i // 0 < h.eigenvalues i } ≤ N
```

### 63 · `FiniteTrace.tr_spectrum`

```lean
@FiniteTrace.tr_spectrum : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian),
  ∑ i, (A i i).re = ∑ i, h.eigenvalues i
```

### 64 · `FiniteTrace.trsq_spectrum`

```lean
@FiniteTrace.trsq_spectrum : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian),
  ∑ i, ∑ j, Complex.normSq (A i j) = ∑ i, h.eigenvalues i ^ 2
```

### 65 · `FiniteTrace.scalar`

```lean
FiniteTrace.scalar : ∀ (t u : ℝ), 0 ≤ t → 2 * t * u - t ^ 2 * u ^ 2 ≤ if 0 < u then 1 else 0
```

### 66 · `FiniteTrace.minorant`

```lean
@FiniteTrace.minorant : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ},
  A.IsHermitian →
    ∀ {N : ℕ},
      FiniteTrace.IndexBound A N →
        ∀ {t : ℝ}, 0 ≤ t → 2 * t * ∑ i, (A i i).re - t ^ 2 * ∑ i, ∑ j, Complex.normSq (A i j) ≤ ↑N
```

## [Sampling.lean](formal/Sampling.lean)

### 67 · `Sampling.append`

```lean
@Sampling.append : ∀ {X : Type u_1} (g : X → ℝ) (k : X → X → ℝ),
  (∀ (x y : X), k x y = k y x) →
    ∀ {n : ℕ} (z : Fin n → X) (u : X),
      Sampling.score g k (Fin.cons u z) = g u + k u u + 2 * ∑ i, k (z i) u + Sampling.score g k z
```

### 68 · `Sampling.average`

```lean
@Sampling.average : ∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ] {k : X → X → ℝ},
  (∀ (x y : X), k x y = k y x) →
    (∀ (x : X), MeasureTheory.Integrable (k x) μ) →
      MeasureTheory.Integrable (fun x => k x x) μ →
        MeasureTheory.Integrable (fun x => ∫ (y : X), k x y ∂μ) μ →
          ∀ (n : ℕ) {g : X → ℝ} {C : ℝ},
            MeasureTheory.Integrable g μ →
              (∀ (z : Fin n → X), Sampling.score g k z ≤ C) →
                ↑n * ∫ (x : X), g x ∂μ + ↑n * ∫ (x : X), k x x ∂μ + ↑n * (↑n - 1) * ∫ (x : X), ∫ (y : X), k x y ∂μ ∂μ ≤
                  C
```

### 69 · `Sampling.continuum`

```lean
@Sampling.continuum : ∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ] {a : X → ℝ} {k : X → X → ℝ} {C : ℝ},
  MeasureTheory.Integrable a μ →
    (∀ (x y : X), k x y = k y x) →
      (∀ (x : X), MeasureTheory.Integrable (k x) μ) →
        MeasureTheory.Integrable (fun x => k x x) μ →
          MeasureTheory.Integrable (fun x => ∫ (y : X), k x y ∂μ) μ →
            (∀ (n : ℕ) (z : Fin n → X) (s : ℝ), 0 ≤ s → 2 * s * ∑ i, a (z i) - s ^ 2 * ∑ i, ∑ j, k (z i) (z j) ≤ C) →
              ∀ (t : ℝ), 0 ≤ t → 2 * t * ∫ (x : X), a x ∂μ - t ^ 2 * ∫ (x : X), ∫ (y : X), k x y ∂μ ∂μ ≤ C
```

## [KernelTrace.lean](formal/KernelTrace.lean)

### 70 · `KernelTrace.minorant`

```lean
@KernelTrace.minorant : ∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ] {A : X → X → ℂ},
  Measurable (Function.uncurry A) →
    (∀ (x y : X), star (A y x) = A x y) →
      ∀ {L : ℝ},
        (∀ (x y : X), ‖A x y‖ ≤ L) →
          ∀ {N : ℕ},
            (∀ (r : ℕ), KernelTrace.HasTrial A r → r ≤ N) →
              ∀ {t : ℝ}, 0 ≤ t → 2 * t * KernelTrace.traceMean μ A - t ^ 2 * KernelTrace.squareMean μ A ≤ ↑N
```

### 71 · `KernelTrace.ratio`

```lean
@KernelTrace.ratio : ∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ] {A : X → X → ℂ},
  Measurable (Function.uncurry A) →
    (∀ (x y : X), star (A y x) = A x y) →
      ∀ {L : ℝ},
        (∀ (x y : X), ‖A x y‖ ≤ L) →
          ∀ {N : ℕ},
            (∀ (r : ℕ), KernelTrace.HasTrial A r → r ≤ N) →
              0 < KernelTrace.traceMean μ A →
                0 < KernelTrace.squareMean μ A ∧ KernelTrace.traceMean μ A ^ 2 ≤ ↑N * KernelTrace.squareMean μ A
```

### 72 · `KernelTrace.extract`

```lean
@KernelTrace.extract : ∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsProbabilityMeasure μ] {A : X → X → ℂ},
  Measurable (Function.uncurry A) →
    (∀ (x y : X), star (A y x) = A x y) →
      ∀ {L : ℝ},
        (∀ (x y : X), ‖A x y‖ ≤ L) →
          0 < KernelTrace.traceMean μ A →
            ∀ {k : ℕ},
              ↑k * KernelTrace.squareMean μ A < KernelTrace.traceMean μ A ^ 2 → ∃ r, k < r ∧ KernelTrace.HasTrial A r
```

## [PlaneWave.lean](formal/PlaneWave.lean)

### 73 · `PlaneWave.wave_deriv`

```lean
@PlaneWave.wave_deriv : ∀ {d : ℕ} (p x : PlaneWave.E d) (j : Fin d),
  HasDerivAt (fun t => PlaneWave.wave p (x + t • EuclideanSpace.single j 1)) (PlaneWave.partialWave p x j) 0
```

### 74 · `PlaneWave.trial_deriv`

```lean
@PlaneWave.trial_deriv : ∀ {d n : ℕ} (v : Fin n → PlaneWave.E d) (c : Fin n → ℂ) (x : PlaneWave.E d) (j : Fin d),
  PlaneWave.partialD (PlaneWave.trial v c) x j = ∑ i, c i * PlaneWave.partialWave (v i) x j
```

### 75 · `PlaneWave.density_gradient`

```lean
@PlaneWave.density_gradient : ∀ {d : ℕ} (p q x : PlaneWave.E d),
  PlaneWave.density p q x =
    (starRingEnd ℂ) (PlaneWave.wave p x) * PlaneWave.wave q x -
      ∑ j, (starRingEnd ℂ) (PlaneWave.partialWave p x j) * PlaneWave.partialWave q x j
```

### 76 · `PlaneWave.density_bound`

```lean
@PlaneWave.density_bound : ∀ {d : ℕ} (p q x : PlaneWave.E d), ‖PlaneWave.density p q x‖ ≤ 1 + ‖p‖ * ‖q‖
```

### 77 · `PlaneWave.density_integrable`

```lean
@PlaneWave.density_integrable : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure μ]
  (p q : PlaneWave.E d), MeasureTheory.Integrable (PlaneWave.density p q) μ
```

### 78 · `PlaneWave.kernel_measurable`

```lean
@PlaneWave.kernel_measurable : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure μ],
  Measurable (Function.uncurry (PlaneWave.kernel μ))
```

### 79 · `PlaneWave.kernel_symm`

```lean
@PlaneWave.kernel_symm : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) (p q : PlaneWave.E d),
  star (PlaneWave.kernel μ q p) = PlaneWave.kernel μ p q
```

### 80 · `PlaneWave.kernel_bound`

```lean
@PlaneWave.kernel_bound : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure μ]
  {p q : PlaneWave.E d}, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖PlaneWave.kernel μ p q‖ ≤ 2
```

### 81 · `PlaneWave.diagonal`

```lean
@PlaneWave.diagonal : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure μ]
  (p : PlaneWave.E d), (PlaneWave.kernel μ p p).re = 1 - ‖p‖ ^ 2
```

## [Trial.lean](formal/Trial.lean)

### 82 · `PlaneWave.amplitude`

```lean
@PlaneWave.amplitude : ∀ {n : ℕ} (c w : Fin n → ℂ),
  ↑(Complex.normSq (∑ i, c i * w i)) = ∑ i, ∑ j, star (c i) * ((starRingEnd ℂ) (w i) * w j) * c j
```

### 83 · `PlaneWave.pointwise_form`

```lean
@PlaneWave.pointwise_form : ∀ {d n : ℕ} (v : Fin n → PlaneWave.E d) (c : Fin n → ℂ) (x : PlaneWave.E d),
  ↑(Complex.normSq (PlaneWave.trial v c x) - ∑ j, Complex.normSq (PlaneWave.partialD (PlaneWave.trial v c) x j)) =
    ∑ i, ∑ l, star (c i) * PlaneWave.density (v i) (v l) x * c l
```

### 84 · `PlaneWave.energy_eq`

```lean
@PlaneWave.energy_eq : ∀ {d n : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure μ]
  (v : Fin n → PlaneWave.E d) (c : Fin n → ℂ),
  ↑(PlaneWave.energy μ (PlaneWave.trial v c)) = star c ⬝ᵥ (KernelTrace.gram (PlaneWave.kernel μ) v).mulVec c
```

### 85 · `PlaneWave.realization`

```lean
@PlaneWave.realization : ∀ {d n r : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure μ]
  {v : Fin n → PlaneWave.E d} {B : Matrix (Fin n) (Fin r) ℂ},
  (B.conjTranspose * KernelTrace.gram (PlaneWave.kernel μ) v * B).PosDef →
    ∀ (z : Fin r → ℂ), z ≠ 0 → 0 < PlaneWave.energy μ (PlaneWave.trial v (B.mulVec z))
```

### 86 · `PlaneWave.pull_measurable`

```lean
@PlaneWave.pull_measurable : ∀ {X : Type u_1} {Y : Type u_2} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y]
  (K : Y → Y → ℂ),
  Measurable (Function.uncurry K) → ∀ (p : X → Y), Measurable p → Measurable (Function.uncurry fun x y => K (p x) (p y))
```

### 87 · `PlaneWave.trial_above`

```lean
@PlaneWave.trial_above : ∀ {d : ℕ} {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure μ] (ν : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure ν]
  (p : X → PlaneWave.E d),
  Measurable p →
    (∀ (x : X), ‖p x‖ ≤ 1) →
      0 < ∫ (x : X), 1 - ‖p x‖ ^ 2 ∂ν →
        ∀ {k : ℕ},
          ↑k * ∫ (x : X), ∫ (y : X), Complex.normSq (PlaneWave.kernel μ (p x) (p y)) ∂ν ∂ν <
              (∫ (x : X), 1 - ‖p x‖ ^ 2 ∂ν) ^ 2 →
            PlaneWave.TrialAbove μ k
```

## [Variational.lean](formal/Variational.lean)

### 88 · `PlaneWave.smooth_wave`

```lean
@PlaneWave.smooth_wave : ∀ {d : ℕ} (p : PlaneWave.E d), ContDiff ℝ (↑⊤) (PlaneWave.wave p)
```

### 89 · `PlaneWave.smooth_trial`

```lean
@PlaneWave.smooth_trial : ∀ {d n : ℕ} (v : Fin n → PlaneWave.E d) (c : Fin n → ℂ), ContDiff ℝ (↑⊤) (PlaneWave.trial v c)
```

### 90 · `PlaneWave.nonzero_ae_class`

```lean
@PlaneWave.nonzero_ae_class : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) {f : PlaneWave.E d → ℂ},
  0 < PlaneWave.energy μ f → ¬f =ᵐ[μ] 0
```

### 91 · `PlaneWave.independent_ae`

```lean
@PlaneWave.independent_ae : ∀ {d r : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d))
  (T : (Fin r → ℂ) →ₗ[ℂ] PlaneWave.E d → ℂ),
  (∀ (z : Fin r → ℂ), z ≠ 0 → 0 < PlaneWave.energy μ (T z)) → ∀ {z w : Fin r → ℂ}, T z =ᵐ[μ] T w → z = w
```

### 92 · `PlaneWave.unnormalize`

```lean
@PlaneWave.unnormalize : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) {Ω : Set (PlaneWave.E d)},
  μ Ω ≠ 0 → μ Ω ≠ ⊤ → ∀ (f : PlaneWave.E d → ℂ), 0 < PlaneWave.energy μ[|Ω] f ↔ 0 < PlaneWave.energy (μ.restrict Ω) f
```

### 93 · `PlaneWave.on_set`

```lean
@PlaneWave.on_set : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) {Ω : Set (PlaneWave.E d)},
  μ Ω ≠ 0 →
    μ Ω ≠ ⊤ →
      ∀ {k : ℕ},
        PlaneWave.TrialAbove μ[|Ω] k →
          ∃ s T,
            k < s ∧
              (∀ (z : Fin s → ℂ), ContDiff ℝ (↑⊤) (T z)) ∧
                (∀ (z : Fin s → ℂ), z ≠ 0 → 0 < PlaneWave.energy (μ.restrict Ω) (T z)) ∧
                  ∀ (z w : Fin s → ℂ), T z =ᵐ[μ.restrict Ω] T w → z = w
```

### 94 · `PlaneWave.dimension_bound`

```lean
@PlaneWave.dimension_bound : ∀ {d r N : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  (T : (Fin r → ℂ) →ₗ[ℂ] PlaneWave.E d → ℂ),
  (∀ (z : Fin r → ℂ), z ≠ 0 → 0 < PlaneWave.energy μ (T z)) →
    ∀ (P : (Fin r → ℂ) →ₗ[ℂ] Fin N → ℂ), (∀ (z : Fin r → ℂ), P z = 0 → PlaneWave.energy μ (T z) ≤ 0) → r ≤ N
```

## [Difference.lean](formal/Difference.lean)

### 95 · `PlaneWave.phase_difference`

```lean
@PlaneWave.phase_difference : ∀ {d : ℕ} (p q x : PlaneWave.E d),
  (starRingEnd ℂ) (PlaneWave.wave p x) * PlaneWave.wave q x = (starRingEnd ℂ) (PlaneWave.wave (p - q) x)
```

### 96 · `PlaneWave.factor`

```lean
@PlaneWave.factor : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d)) (p q : PlaneWave.E d),
  Complex.normSq (PlaneWave.kernel σ p q) = (1 - inner ℝ p q) ^ 2 * PlaneWave.power σ (p - q)
```

### 97 · `PlaneWave.measurable_section`

```lean
@PlaneWave.measurable_section : ∀ {X : Type u_1} [inst : MeasurableSpace X] (K : X → X → ℂ),
  Measurable (Function.uncurry K) → ∀ (y : X), Measurable fun x => Complex.normSq (K x y)
```

### 98 · `PlaneWave.power_measurable`

```lean
@PlaneWave.power_measurable : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure σ],
  Measurable (PlaneWave.power σ)
```

### 99 · `PlaneWave.difference_integral`

```lean
@PlaneWave.difference_integral : ∀ {d : ℕ} (w : PlaneWave.E d → NNReal),
  Measurable w →
    ∀ [MeasureTheory.IsFiniteMeasure (PlaneWave.weighted w)] (g : PlaneWave.E d → PlaneWave.E d → ℝ),
      MeasureTheory.Integrable (Function.uncurry g) ((PlaneWave.weighted w).prod (PlaneWave.weighted w)) →
        ∫ (p : PlaneWave.E d), ∫ (q : PlaneWave.E d), g p q ∂PlaneWave.weighted w ∂PlaneWave.weighted w =
          ∫ (ξ : PlaneWave.E d) (p : PlaneWave.E d), ↑(w p) * ↑(w (p - ξ)) * g p (p - ξ)
```

## [Lens.lean](formal/Lens.lean)

### 100 · `PlaneWave.cut_measurable`

```lean
@PlaneWave.cut_measurable : ∀ {d : ℕ}, Measurable PlaneWave.cut
```

### 101 · `PlaneWave.cut_norm`

```lean
@PlaneWave.cut_norm : ∀ {d : ℕ} (p : PlaneWave.E d), ‖PlaneWave.cut p‖ ≤ 1
```

### 102 · `PlaneWave.sq_integrable`

```lean
@PlaneWave.sq_integrable : ∀ {X : Type u_1} [inst : MeasurableSpace X] (μ : MeasureTheory.Measure X)
  [MeasureTheory.IsFiniteMeasure μ] (A : X → X → ℂ),
  Measurable (Function.uncurry A) →
    (∀ (x y : X), ‖A x y‖ ≤ 2) →
      MeasureTheory.Integrable (Function.uncurry fun p q => Complex.normSq (A p q)) (μ.prod μ)
```

### 103 · `PlaneWave.lens_integral`

```lean
@PlaneWave.lens_integral : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ]
  (w : PlaneWave.E d → NNReal),
  Measurable w →
    ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
      (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ ≤ 1) →
        ∫ (p : PlaneWave.E d),
            ∫ (q : PlaneWave.E d),
              Complex.normSq
                (PlaneWave.kernel σ (PlaneWave.cut p) (PlaneWave.cut q)) ∂PlaneWave.weighted w ∂PlaneWave.weighted w =
          ∫ (ξ : PlaneWave.E d), PlaneWave.power σ ξ * PlaneWave.lens w ξ
```

### 104 · `PlaneWave.change_of_variables`

```lean
@PlaneWave.change_of_variables : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure σ] (w : PlaneWave.E d → NNReal),
  Measurable w →
    ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
      (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ ≤ 1) →
        0 < PlaneWave.traceWeight w →
          ∀ (ω C : ℝ),
            0 ≤ C →
              ω * C *
                  ∫ (p : PlaneWave.E d),
                    ∫ (q : PlaneWave.E d),
                      Complex.normSq
                        (PlaneWave.kernel σ (PlaneWave.cut p)
                          (PlaneWave.cut q)) ∂PlaneWave.weighted w ∂PlaneWave.weighted w =
                PlaneWave.traceWeight w ^ 2 * ∫ (ξ : PlaneWave.E d), PlaneWave.lensRatio w ω ξ ∂PlaneWave.fourierLaw σ C
```

## [Domain.lean](formal/Domain.lean)

### 105 · `PlaneWave.count_from_coordinates`

```lean
@PlaneWave.count_from_coordinates : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) {N : ℕ},
  (∃ s, 3617 / 5000 * PlaneWave.weyl Ω < ↑s ∧ PlaneWave.PositiveSpace Ω s) →
    (∀ (s : ℕ) (T : (Fin s → ℂ) →ₗ[ℂ] PlaneWave.E d → ℂ),
        (∀ (z : Fin s → ℂ), ContDiff ℝ (↑⊤) (T z)) →
          ∃ P, ∀ (z : Fin s → ℂ), P z = 0 → PlaneWave.energy (MeasureTheory.volume.restrict Ω) (T z) ≤ 0) →
      3617 / 5000 * PlaneWave.weyl Ω < ↑N
```

### 106 · `PlaneWave.traceWeight_pos`

```lean
@PlaneWave.traceWeight_pos : ∀ {d : ℕ} (w : PlaneWave.E d → NNReal),
  Measurable w →
    ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
      (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ < 1) → 0 < PlaneWave.traceWeight w
```

### 107 · `PlaneWave.spectrum_probability`

```lean
@PlaneWave.spectrum_probability : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasurableSet Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        (∀ (z : PlaneWave.E d),
            SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z) =
              ∫ (ξ : PlaneWave.E d), Real.cos (PlaneWave.angle ξ z) ∂PlaneWave.law Ω) →
          MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)
```

### 108 · `PlaneWave.second_shift`

```lean
@PlaneWave.second_shift : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  (∀ (z : PlaneWave.E d),
      SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z) =
        ∫ (ξ : PlaneWave.E d), Real.cos (PlaneWave.angle ξ z) ∂PlaneWave.law Ω) →
    ∀ (z : PlaneWave.E d),
      SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z ∘ PlaneWave.shift z) =
        ∫ (ξ : PlaneWave.E d), Real.cos (2 * PlaneWave.angle ξ z) ∂PlaneWave.law Ω
```

### 109 · `PlaneWave.lens_measurable`

```lean
@PlaneWave.lens_measurable : ∀ {d : ℕ} (w : PlaneWave.E d → NNReal),
  Measurable w → ∀ (unitVol : ℝ), Measurable (PlaneWave.lensRatio w unitVol)
```

### 110 · `PlaneWave.trials_of_mean`

```lean
@PlaneWave.trials_of_mean : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure (PlaneWave.spatial Ω)] (w : PlaneWave.E d → NNReal),
  Measurable w →
    ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
      (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ < 1) →
        ∫ (ξ : PlaneWave.E d), PlaneWave.lensRatio w (PlaneWave.ballVol d) ξ ∂PlaneWave.law Ω < 5000 / 3617 →
          ∀ {k : ℕ}, ↑k ≤ 3617 / 5000 * PlaneWave.weyl Ω → PlaneWave.TrialAbove (PlaneWave.spatial Ω) k
```

### 111 · `PlaneWave.weighted_average`

```lean
@PlaneWave.weighted_average : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasurableSet Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        ∀ (w : PlaneWave.E d → NNReal),
          Measurable w →
            ∀ (ν : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure ν]
              (u : PlaneWave.E d → ℝ),
              Measurable u →
                (∀ (ξ : PlaneWave.E d),
                    MeasureTheory.Measure.map (PlaneWave.angle ξ) ν =
                      ProbabilityTheory.gaussianReal 0 (u ξ ^ 2 / 3).toNNReal) →
                  (∀ (z : PlaneWave.E d),
                      SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z) =
                        ∫ (ξ : PlaneWave.E d), Real.cos (PlaneWave.angle ξ z) ∂PlaneWave.law Ω) →
                    ∀ (ψ : PlaneWave.E d → ℝ),
                      MeasureTheory.Integrable ψ (PlaneWave.law Ω) →
                        ∀ (μ₀ β : ℝ),
                          0 ≤ μ₀ →
                            μ₀ ≤ 1 →
                              ∀ (a b c : ℝ),
                                0 < c →
                                  8 / 9 * b ^ 2 ≤ (1 - a) * c →
                                    ∫ (ξ : PlaneWave.E d), ψ ξ ∂PlaneWave.law Ω =
                                        a + 16 / 9 * β * b - 8 / 9 * β ^ 2 * c →
                                      (∀ (ξ : PlaneWave.E d),
                                          PlaneWave.lensRatio w (PlaneWave.ballVol d) ξ <
                                            5000 / 3617 * ((1 - μ₀) * SP24.phi (u ξ) + μ₀ * ψ ξ)) →
                                        ∫ (ξ : PlaneWave.E d),
                                            PlaneWave.lensRatio w (PlaneWave.ballVol d) ξ ∂PlaneWave.law Ω <
                                          5000 / 3617
```

### 112 · `PlaneWave.positive_of_average`

```lean
@PlaneWave.positive_of_average : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasureTheory.volume Ω ≠ 0 →
    MeasureTheory.volume Ω ≠ ⊤ →
      ∀ (w : PlaneWave.E d → NNReal),
        Measurable w →
          ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
            (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ < 1) →
              ∫ (ξ : PlaneWave.E d), PlaneWave.lensRatio w (PlaneWave.ballVol d) ξ ∂PlaneWave.law Ω < 5000 / 3617 →
                ∃ s, 3617 / 5000 * PlaneWave.weyl Ω < ↑s ∧ PlaneWave.PositiveSpace Ω s
```

### 113 · `PlaneWave.weighted_domain`

```lean
@PlaneWave.weighted_domain : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasurableSet Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        ∀ (w : PlaneWave.E d → NNReal),
          Measurable w →
            ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
              (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ < 1) →
                ∀ (ν : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure ν]
                  (u : PlaneWave.E d → ℝ),
                  Measurable u →
                    (∀ (ξ : PlaneWave.E d),
                        MeasureTheory.Measure.map (PlaneWave.angle ξ) ν =
                          ProbabilityTheory.gaussianReal 0 (u ξ ^ 2 / 3).toNNReal) →
                      (∀ (z : PlaneWave.E d),
                          SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z) =
                            ∫ (ξ : PlaneWave.E d), Real.cos (PlaneWave.angle ξ z) ∂PlaneWave.law Ω) →
                        ∀ (ψ : PlaneWave.E d → ℝ),
                          MeasureTheory.Integrable ψ (PlaneWave.law Ω) →
                            ∀ (μ₀ β : ℝ),
                              0 ≤ μ₀ →
                                μ₀ ≤ 1 →
                                  ∀ (a b c : ℝ),
                                    0 < c →
                                      8 / 9 * b ^ 2 ≤ (1 - a) * c →
                                        ∫ (ξ : PlaneWave.E d), ψ ξ ∂PlaneWave.law Ω =
                                            a + 16 / 9 * β * b - 8 / 9 * β ^ 2 * c →
                                          (∀ (ξ : PlaneWave.E d),
                                              PlaneWave.lensRatio w (PlaneWave.ballVol d) ξ <
                                                5000 / 3617 * ((1 - μ₀) * SP24.phi (u ξ) + μ₀ * ψ ξ)) →
                                            ∃ s, 3617 / 5000 * PlaneWave.weyl Ω < ↑s ∧ PlaneWave.PositiveSpace Ω s
```

## [Projection.lean](formal/Projection.lean)

### 114 · `PlaneWave.isotropic_projection`

```lean
@PlaneWave.isotropic_projection : ∀ {d : ℕ} (v : NNReal) (ξ : PlaneWave.E d),
  MeasureTheory.Measure.map (PlaneWave.angle ξ) (PlaneWave.isotropic d v) =
    ProbabilityTheory.gaussianReal 0 (↑v * ‖ξ‖ ^ 2).toNNReal
```

## [Overlap.lean](formal/Overlap.lean)

### 115 · `PlaneWave.translated_limit`

```lean
@PlaneWave.translated_limit : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ ⊤ →
      ∀ (z : PlaneWave.E d) (v : ℕ → PlaneWave.E d),
        Filter.Tendsto v Filter.atTop (nhds 0) →
          Filter.Tendsto (fun n => SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift (z + v n)))
            Filter.atTop (nhds (SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z)))
```

## [Regularize.lean](formal/Regularize.lean)

### 116 · `PlaneWave.damp_int`

```lean
@PlaneWave.damp_int : ∀ {d : ℕ} {a : ℝ}, 0 < a → MeasureTheory.Integrable (PlaneWave.damp a) MeasureTheory.volume
```

### 117 · `PlaneWave.damp_cos`

```lean
@PlaneWave.damp_cos : ∀ {d : ℕ} {a : ℝ},
  0 < a →
    ∀ (w : PlaneWave.E d),
      ∫ (ξ : PlaneWave.E d), PlaneWave.damp a ξ * Real.cos (inner ℝ ξ w) =
        (Real.pi / a) ^ (↑d / 2) * Real.exp (-‖w‖ ^ 2 / (4 * a))
```

### 118 · `PlaneWave.power_cos`

```lean
@PlaneWave.power_cos : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ]
  (ξ z : PlaneWave.E d),
  PlaneWave.power σ ξ * Real.cos (inner ℝ ξ z) =
    ∫ (p : PlaneWave.E d × PlaneWave.E d), Real.cos (inner ℝ ξ (z + p.1 - p.2)) ∂σ.prod σ
```

### 119 · `PlaneWave.damp_pair`

```lean
@PlaneWave.damp_pair : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ]
  {a : ℝ},
  0 < a →
    ∀ (z : PlaneWave.E d),
      ∫ (ξ : PlaneWave.E d), PlaneWave.damp a ξ * (PlaneWave.power σ ξ * Real.cos (inner ℝ ξ z)) =
        (Real.pi / a) ^ (↑d / 2) *
          ∫ (x : PlaneWave.E d), ∫ (y : PlaneWave.E d), Real.exp (-‖z + x - y‖ ^ 2 / (4 * a)) ∂σ ∂σ
```

### 120 · `PlaneWave.rescale_constant`

```lean
PlaneWave.rescale_constant : ∀ (d : ℕ) {t : ℝ},
  0 < t → (Real.pi / (t ^ 2 / 4)) ^ (↑d / 2) * Real.pi ^ (↑d / 2) * t ^ d = (2 * Real.pi) ^ d
```

### 121 · `PlaneWave.translate_damp`

```lean
@PlaneWave.translate_damp : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasurableSet Ω →
    ∀ {t : ℝ},
      0 < t →
        ∀ (x : PlaneWave.E d),
          ∫ (y : PlaneWave.E d), Real.exp (-‖x - y‖ ^ 2 / (4 * (t ^ 2 / 4))) ∂PlaneWave.spatial Ω =
            (MeasureTheory.volume.real Ω)⁻¹ * t ^ d *
              ∫ (v : PlaneWave.E d), PlaneWave.damp 1 v * Ω.indicator 1 (x + t • v)
```

### 122 · `PlaneWave.overlap_integral`

```lean
@PlaneWave.overlap_integral : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasurableSet Ω →
    ∀ (z : PlaneWave.E d),
      SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z) =
        ∫ (x : PlaneWave.E d), Ω.indicator 1 (x + z) ∂PlaneWave.spatial Ω
```

### 123 · `PlaneWave.regularized`

```lean
@PlaneWave.regularized : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  MeasurableSet Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        ∀ {t : ℝ},
          0 < t →
            ∀ (z : PlaneWave.E d),
              ∫ (ξ : PlaneWave.E d), PlaneWave.damp (t ^ 2 / 4) ξ * Real.cos (inner ℝ ξ z) ∂PlaneWave.law Ω =
                (Real.pi ^ (↑d / 2))⁻¹ *
                  ∫ (v : PlaneWave.E d),
                    PlaneWave.damp 1 v * SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift (z + t • v))
```

## [FourierLaw.lean](formal/FourierLaw.lean)

### 124 · `PlaneWave.cutoff_limit`

```lean
@PlaneWave.cutoff_limit : ∀ {d : ℕ} (ξ : PlaneWave.E d),
  Filter.Tendsto (fun n => PlaneWave.cutoff n ξ) Filter.atTop (nhds 1)
```

### 125 · `PlaneWave.smoothed_limit`

```lean
@PlaneWave.smoothed_limit : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        ∀ (z : PlaneWave.E d),
          Filter.Tendsto
            (fun n => ∫ (ξ : PlaneWave.E d), PlaneWave.cutoff n ξ * Real.cos (inner ℝ ξ z) ∂PlaneWave.law Ω)
            Filter.atTop (nhds (SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z)))
```

### 126 · `PlaneWave.spectral_finite`

```lean
@PlaneWave.spectral_finite : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  IsOpen Ω → MeasureTheory.volume Ω ≠ 0 → MeasureTheory.volume Ω ≠ ⊤ → MeasureTheory.IsFiniteMeasure (PlaneWave.law Ω)
```

### 127 · `PlaneWave.fourier_overlap`

```lean
@PlaneWave.fourier_overlap : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        ∀ (z : PlaneWave.E d),
          SP24.overlap MeasureTheory.volume (Ω.indicator 1) (PlaneWave.shift z) =
            ∫ (ξ : PlaneWave.E d), Real.cos (PlaneWave.angle ξ z) ∂PlaneWave.law Ω
```

## [Weights.lean](formal/Weights.lean)

### 128 · `PlaneWave.radius_range`

```lean
PlaneWave.radius_range : ∀ (d : ℕ), 0 < PlaneWave.radius d ∧ PlaneWave.radius d ≤ 1
```

### 129 · `PlaneWave.profile_pos`

```lean
PlaneWave.profile_pos : ∀ (d : ℕ) {t : ℝ}, 0 < t → 0 < PlaneWave.profile d t
```

### 130 · `PlaneWave.raw_data`

```lean
PlaneWave.raw_data : ∀ (d : ℕ) [NeZero d],
  Measurable PlaneWave.raw ∧
    MeasureTheory.Integrable PlaneWave.raw MeasureTheory.volume ∧
      (∀ (p : PlaneWave.E d), 0 ≤ PlaneWave.raw p) ∧ 0 < ∫ (p : PlaneWave.E d), PlaneWave.raw p
```

### 131 · `PlaneWave.weight_measurable`

```lean
PlaneWave.weight_measurable : ∀ (d : ℕ) [NeZero d], Measurable PlaneWave.weight
```

### 132 · `PlaneWave.weight_support`

```lean
@PlaneWave.weight_support : ∀ {d : ℕ} (p : PlaneWave.E d), PlaneWave.weight p ≠ 0 → ‖p‖ < PlaneWave.radius d
```

### 133 · `PlaneWave.empty_lens`

```lean
@PlaneWave.empty_lens : ∀ {d : ℕ} (ξ : PlaneWave.E d),
  2 * PlaneWave.radius d ≤ ‖ξ‖ → PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ = 0
```

## [Moments.lean](formal/Moments.lean)

### 134 · `PlaneWave.term_integrable`

```lean
@PlaneWave.term_integrable : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)]
  {lam a : ℝ}, 0 < lam → 0 < a → ∀ (j : ℕ), MeasureTheory.Integrable (PlaneWave.term lam a j) (PlaneWave.law Ω)
```

### 135 · `PlaneWave.second_pos`

```lean
@PlaneWave.second_pos : ∀ {d : ℕ} [NeZero d] (Ω : Set (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)] {lam a : ℝ}, 0 < lam → 0 < a → 0 < PlaneWave.moment Ω lam a 2
```

### 136 · `PlaneWave.heat_integral`

```lean
@PlaneWave.heat_integral : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)]
  {lam a : ℝ},
  0 < lam →
    0 < a →
      ∀ (b : ℝ),
        MeasureTheory.Integrable (PlaneWave.heatTest lam a b) (PlaneWave.law Ω) ∧
          ∫ (ξ : PlaneWave.E d), PlaneWave.heatTest lam a b ξ ∂PlaneWave.law Ω =
            PlaneWave.moment Ω lam a 0 + 16 / 9 * b * PlaneWave.moment Ω lam a 1 -
              8 / 9 * b ^ 2 * PlaneWave.moment Ω lam a 2
```

### 137 · `PlaneWave.envelope_eq`

```lean
@PlaneWave.envelope_eq : ∀ {d : ℕ} {lam τ : ℝ},
  0 < lam →
    0 < τ →
      ∀ (m b δ : ℝ) (ξ : PlaneWave.E d),
        Real.exp (-τ * PlaneWave.radial lam ξ) * Envelope.H m b δ τ (PlaneWave.radial lam ξ) =
          (1 - m) * SP24.phi √(6 * τ * PlaneWave.radial lam ξ) + m * PlaneWave.heatTest lam (τ + δ) b ξ
```

## [OpenSet.lean](formal/OpenSet.lean)

### 138 · `PlaneWave.scale_pos`

```lean
PlaneWave.scale_pos : ∀ (d : ℕ) [NeZero d], 0 < PlaneWave.frequencyScale d
```

### 139 · `PlaneWave.envelope_pos`

```lean
@PlaneWave.envelope_pos : ∀ {d : ℕ} [NeZero d] (ξ : PlaneWave.E d), 0 < PlaneWave.envelope ξ
```

### 140 · `PlaneWave.open_average`

```lean
@PlaneWave.open_average : ∀ {d : ℕ},
  2 ≤ d →
    ∀ (Ω : Set (PlaneWave.E d)),
      IsOpen Ω →
        Ω.Nonempty →
          MeasureTheory.volume Ω ≠ ⊤ →
            8 / 9 * PlaneWave.heatMoment Ω 1 ^ 2 ≤ (1 - PlaneWave.heatMoment Ω 0) * PlaneWave.heatMoment Ω 2 →
              (∀ (ξ : PlaneWave.E d),
                  ‖ξ‖ < 2 * PlaneWave.radius d →
                    PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ < 5000 / 3617 * PlaneWave.envelope ξ) →
                ∫ (ξ : PlaneWave.E d), PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ ∂PlaneWave.law Ω <
                  5000 / 3617
```

### 141 · `PlaneWave.open_trials`

```lean
@PlaneWave.open_trials : ∀ {d : ℕ},
  2 ≤ d →
    ∀ (Ω : Set (PlaneWave.E d)),
      IsOpen Ω →
        Ω.Nonempty →
          MeasureTheory.volume Ω ≠ ⊤ →
            8 / 9 * PlaneWave.heatMoment Ω 1 ^ 2 ≤ (1 - PlaneWave.heatMoment Ω 0) * PlaneWave.heatMoment Ω 2 →
              (∀ (ξ : PlaneWave.E d),
                  ‖ξ‖ < 2 * PlaneWave.radius d →
                    PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ < 5000 / 3617 * PlaneWave.envelope ξ) →
                ∃ s, 3617 / 5000 * PlaneWave.weyl Ω < ↑s ∧ PlaneWave.PositiveSpace Ω s
```

## [Arbitrary.lean](formal/Arbitrary.lean)

### 142 · `PlaneWave.part_integrable`

```lean
@PlaneWave.part_integrable : ∀ {d : ℕ} (η : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure η],
  MeasureTheory.Integrable PlaneWave.positivePart η
```

### 143 · `PlaneWave.trim_probability`

```lean
@PlaneWave.trim_probability : ∀ {d : ℕ} (η : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsFiniteMeasure η],
  0 < PlaneWave.positiveTrace η → MeasureTheory.IsProbabilityMeasure (PlaneWave.trimmed η)
```

### 144 · `PlaneWave.trim_support`

```lean
@PlaneWave.trim_support : ∀ {d : ℕ} (η : MeasureTheory.Measure (PlaneWave.E d)),
  ∀ᵐ (p : PlaneWave.E d) ∂PlaneWave.trimmed η, ‖p‖ < 1
```

### 145 · `PlaneWave.clip_point`

```lean
@PlaneWave.clip_point : ∀ {d : ℕ} [NeZero d] (p q : PlaneWave.E d),
  PlaneWave.positivePart p * PlaneWave.positivePart q * PlaneWave.clipped p q ≤ (1 - inner ℝ p q) ^ 2
```

### 146 · `PlaneWave.square_integrable`

```lean
@PlaneWave.square_integrable : ∀ {d : ℕ} (σ η : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure σ] [MeasureTheory.IsFiniteMeasure η],
  MeasureTheory.Integrable (fun p => ‖p‖ ^ 2) η →
    MeasureTheory.Integrable (fun z => Complex.normSq (PlaneWave.kernel σ z.1 z.2)) (η.prod η)
```

### 147 · `PlaneWave.trim_energy`

```lean
@PlaneWave.trim_energy : ∀ {d : ℕ} [NeZero d] (σ η : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure σ] [MeasureTheory.IsFiniteMeasure η],
  MeasureTheory.Integrable (fun p => ‖p‖ ^ 2) η →
    0 < ∫ (p : PlaneWave.E d), PlaneWave.deficit p ∂η →
      MeasureTheory.IsProbabilityMeasure (PlaneWave.trimmed η) ∧
        ∫ (z : PlaneWave.E d × PlaneWave.E d),
            PlaneWave.clipped z.1 z.2 *
              PlaneWave.power σ (z.1 - z.2) ∂(PlaneWave.trimmed η).prod (PlaneWave.trimmed η) ≤
          (∫ (z : PlaneWave.E d × PlaneWave.E d), Complex.normSq (PlaneWave.kernel σ z.1 z.2) ∂η.prod η) /
            (∫ (p : PlaneWave.E d), PlaneWave.deficit p ∂η) ^ 2
```

## [Rescale.lean](formal/Rescale.lean)

### 148 · `PlaneWave.dilate_partial`

```lean
@PlaneWave.dilate_partial : ∀ {d : ℕ} {f : PlaneWave.E d → ℂ},
  ContDiff ℝ (↑⊤) f →
    ∀ (R : ℝ) (x : PlaneWave.E d) (j : Fin d),
      PlaneWave.partialD (fun y => f (R • y)) x j = R • PlaneWave.partialD f (R • x) j
```

### 149 · `PlaneWave.dilate_energy`

```lean
@PlaneWave.dilate_energy : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) {R : ℝ},
  0 < R →
    ∀ {f : PlaneWave.E d → ℂ},
      ContDiff ℝ (↑⊤) f →
        (PlaneWave.energyAt Ω R fun x => f (R • x)) =
          R ^ 2 * ((R ^ d)⁻¹ * PlaneWave.energy (MeasureTheory.volume.restrict (R • Ω)) f)
```

### 150 · `PlaneWave.trials_at`

```lean
@PlaneWave.trials_at : ∀ {d : ℕ},
  2 ≤ d →
    ∀ (Ω : Set (PlaneWave.E d)),
      IsOpen Ω →
        Ω.Nonempty →
          MeasureTheory.volume Ω ≠ ⊤ →
            ∀ (R : ℝ),
              0 < R →
                8 / 9 * PlaneWave.heatMoment (R • Ω) 1 ^ 2 ≤
                    (1 - PlaneWave.heatMoment (R • Ω) 0) * PlaneWave.heatMoment (R • Ω) 2 →
                  (∀ (ξ : PlaneWave.E d),
                      ‖ξ‖ < 2 * PlaneWave.radius d →
                        PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ <
                          5000 / 3617 * PlaneWave.envelope ξ) →
                    ∃ n T,
                      3617 / 5000 * (PlaneWave.weyl Ω * R ^ d) < ↑n ∧
                        (∀ (z : Fin n → ℂ), ContDiff ℝ (↑⊤) (T z)) ∧
                          ∀ (z : Fin n → ℂ), z ≠ 0 → 0 < PlaneWave.energyAt Ω R (T z)
```

## [MinMax.lean](formal/MinMax.lean)

### 151 · `PlaneWave.dirichlet_scale`

```lean
@PlaneWave.dirichlet_scale : ∀ {d n : ℕ} {Ω : Set (PlaneWave.E d)}
  (G : Fin d → PlaneWave.Coeff n →ₗ[ℂ] ↥(PlaneWave.State Ω)) (c : ℂ) (z : PlaneWave.Coeff n),
  (PlaneWave.dirichlet fun j => (G j) (c • z)) = ‖c‖ ^ 2 * PlaneWave.dirichlet fun j => (G j) z
```

### 152 · `PlaneWave.uniform_bound`

```lean
@PlaneWave.uniform_bound : ∀ {d n : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  0 < n →
    ∀ (T : PlaneWave.Coeff n →ₗ[ℂ] ↥(PlaneWave.State Ω)) (G : Fin d → PlaneWave.Coeff n →ₗ[ℂ] ↥(PlaneWave.State Ω)),
      (∀ (z : PlaneWave.Coeff n), PlaneWave.WeakGradient Ω (T z) fun j => (G j) z) →
        (∀ (z : PlaneWave.Coeff n), z ≠ 0 → (PlaneWave.dirichlet fun j => (G j) z) < R ^ 2 * ‖T z‖ ^ 2) →
          ∃ b < R ^ 2, PlaneWave.RayleighBound Ω n b
```

### 153 · `PlaneWave.below_iff`

```lean
@PlaneWave.below_iff : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  0 < R → ∀ (k : ℕ), k ∈ PlaneWave.below Ω R ↔ ∃ n b, k < n ∧ PlaneWave.RayleighBound Ω n b ∧ b < R ^ 2
```

### 154 · `PlaneWave.finite_below`

```lean
@PlaneWave.finite_below : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.CompactH1 Ω → 0 < R → (PlaneWave.below Ω R).Finite
```

### 155 · `PlaneWave.count_bound`

```lean
@PlaneWave.count_bound : ∀ {d n : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.CompactH1 Ω → 0 < R → ∀ {b : ℝ}, b < R ^ 2 → PlaneWave.RayleighBound Ω n b → n ≤ PlaneWave.neumannCount Ω R
```

## [Weak.lean](formal/Weak.lean)

### 156 · `PlaneWave.partial_eq`

```lean
@PlaneWave.partial_eq : ∀ {d : ℕ} {f : PlaneWave.E d → ℂ},
  ContDiff ℝ (↑⊤) f →
    ∀ (x : PlaneWave.E d) (j : Fin d), PlaneWave.partialD f x j = (fderiv ℝ f x) (EuclideanSpace.single j 1)
```

### 157 · `PlaneWave.partial_cont`

```lean
@PlaneWave.partial_cont : ∀ {d : ℕ} {f : PlaneWave.E d → ℂ},
  ContDiff ℝ (↑⊤) f → ∀ (j : Fin d), Continuous fun x => PlaneWave.partialD f x j
```

### 158 · `PlaneWave.bounded_sq`

```lean
@PlaneWave.bounded_sq : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {f : PlaneWave.E d → ℂ},
  Bornology.IsBounded Ω → Continuous f → MeasureTheory.IntegrableOn (fun x => ‖f x‖ ^ 2) Ω MeasureTheory.volume
```

### 159 · `PlaneWave.bounded_L2`

```lean
@PlaneWave.bounded_L2 : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {f : PlaneWave.E d → ℂ},
  Bornology.IsBounded Ω → Continuous f → MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict Ω)
```

### 160 · `PlaneWave.smooth_weak`

```lean
@PlaneWave.smooth_weak : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {f : PlaneWave.E d → ℂ},
  ContDiff ℝ (↑⊤) f →
    ∀ (u : ↥(PlaneWave.State Ω)) (g : Fin d → ↥(PlaneWave.State Ω)),
      ↑↑u =ᵐ[MeasureTheory.volume.restrict Ω] f →
        (∀ (j : Fin d), ↑↑(g j) =ᵐ[MeasureTheory.volume.restrict Ω] fun x => PlaneWave.partialD f x j) →
          PlaneWave.WeakGradient Ω u g
```

### 161 · `PlaneWave.state_norm`

```lean
@PlaneWave.state_norm : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {f : PlaneWave.E d → ℂ} (u : ↥(PlaneWave.State Ω)),
  ↑↑u =ᵐ[MeasureTheory.volume.restrict Ω] f → ‖u‖ ^ 2 = ∫ (x : PlaneWave.E d) in Ω, ‖f x‖ ^ 2
```

## [Counting.lean](formal/Counting.lean)

### 162 · `PlaneWave.energy_state`

```lean
@PlaneWave.energy_state : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  Bornology.IsBounded Ω →
    ∀ (R : ℝ) {f : PlaneWave.E d → ℂ},
      ContDiff ℝ (↑⊤) f →
        ∀ (u : ↥(PlaneWave.State Ω)) (g : Fin d → ↥(PlaneWave.State Ω)),
          ↑↑u =ᵐ[MeasureTheory.volume.restrict Ω] f →
            (∀ (j : Fin d), ↑↑(g j) =ᵐ[MeasureTheory.volume.restrict Ω] fun x => PlaneWave.partialD f x j) →
              PlaneWave.energyAt Ω R f = R ^ 2 * ‖u‖ ^ 2 - PlaneWave.dirichlet g
```

### 163 · `PlaneWave.smooth_count`

```lean
@PlaneWave.smooth_count : ∀ {d n : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω →
    0 < R →
      0 < n →
        ∀ (T : PlaneWave.Coeff n →ₗ[ℂ] PlaneWave.E d → ℂ),
          (∀ (z : PlaneWave.Coeff n), ContDiff ℝ (↑⊤) (T z)) →
            (∀ (z : PlaneWave.Coeff n), z ≠ 0 → 0 < PlaneWave.energyAt Ω R (T z)) → n ≤ PlaneWave.neumannCount Ω R
```

### 164 · `PlaneWave.count_of_estimates`

```lean
@PlaneWave.count_of_estimates : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  2 ≤ d →
    PlaneWave.Admissible Ω →
      0 < R →
        PlaneWave.HeatEstimate (R • Ω) →
          PlaneWave.LensEstimate d → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ d) < ↑(PlaneWave.neumannCount Ω R)
```

### 165 · `PlaneWave.counting_reduction`

```lean
PlaneWave.counting_reduction : (∀ (d : ℕ),
    2 ≤ d → ∀ (Ω : Set (PlaneWave.E d)), PlaneWave.Admissible Ω → ∀ (R : ℝ), 0 < R → PlaneWave.HeatEstimate (R • Ω)) →
  (∀ (d : ℕ), 2 ≤ d → PlaneWave.LensEstimate d) → PlaneWave.CountingClaim
```

## [TraceBound.lean](formal/TraceBound.lean)

### 166 · `PlaneWave.ratio_arithmetic`

```lean
@PlaneWave.ratio_arithmetic : ∀ {a b : ℝ},
  0 < a → b < a ^ 2 * (5000 / 3617) → 3617 / 5000 < ENNReal.ofReal (a ^ 2) / ENNReal.ofReal b
```

### 167 · `PlaneWave.best_of_average`

```lean
@PlaneWave.best_of_average : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure (PlaneWave.spatial Ω)] (w : PlaneWave.E d → NNReal),
  Measurable w →
    ∀ [MeasureTheory.IsProbabilityMeasure (PlaneWave.weighted w)],
      (∀ (p : PlaneWave.E d), w p ≠ 0 → ‖p‖ < 1) →
        ∫ (ξ : PlaneWave.E d), PlaneWave.lensRatio w (PlaneWave.ballVol d) ξ ∂PlaneWave.law Ω < 5000 / 3617 →
          3617 / 5000 < PlaneWave.bestRatio Ω
```

### 168 · `PlaneWave.trace_lower_of_average`

```lean
PlaneWave.trace_lower_of_average : (∀ (d : ℕ),
    2 ≤ d →
      ∀ (Ω : Set (PlaneWave.E d)),
        PlaneWave.Admissible Ω →
          ∫ (ξ : PlaneWave.E d), PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ ∂PlaneWave.law Ω <
            5000 / 3617) →
  3617 / 5000 ≤ PlaneWave.traceConstant
```

## [TraceComparison.lean](formal/TraceComparison.lean)

### 169 · `PlaneWave.trial_count`

```lean
@PlaneWave.trial_count : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω → ∀ (k : ℕ), PlaneWave.TrialAbove (PlaneWave.spatial Ω) k → k < PlaneWave.neumannCount Ω 1
```

### 170 · `PlaneWave.ball_trace`

```lean
@PlaneWave.ball_trace : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω →
    ∀ (ν : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure ν],
      (∀ᵐ (p : PlaneWave.E d) ∂ν, ‖p‖ < 1) →
        0 < ∫ (p : PlaneWave.E d), PlaneWave.deficit p ∂ν →
          (∫ (p : PlaneWave.E d), PlaneWave.deficit p ∂ν) ^ 2 ≤ ↑(PlaneWave.neumannCount Ω 1) * PlaneWave.squareMass Ω ν
```

### 171 · `PlaneWave.full_trace`

```lean
@PlaneWave.full_trace : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω →
    ∀ (η : MeasureTheory.Measure (PlaneWave.E d)),
      PlaneWave.traceLaw η →
        (∫ (p : PlaneWave.E d), PlaneWave.deficit p ∂η) ^ 2 ≤ ↑(PlaneWave.neumannCount Ω 1) * PlaneWave.squareMass Ω η
```

### 172 · `PlaneWave.weyl_pos`

```lean
@PlaneWave.weyl_pos : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)}, PlaneWave.Admissible Ω → 0 < PlaneWave.weyl Ω
```

### 173 · `PlaneWave.best_le_count`

```lean
@PlaneWave.best_le_count : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω → PlaneWave.bestRatio Ω ≤ ENNReal.ofReal (↑(PlaneWave.neumannCount Ω 1) / PlaneWave.weyl Ω)
```

### 174 · `PlaneWave.trace_lower_of_estimates`

```lean
PlaneWave.trace_lower_of_estimates : (∀ (d : ℕ),
    2 ≤ d → ∀ (Ω : Set (PlaneWave.E d)), PlaneWave.Admissible Ω → PlaneWave.HeatEstimate Ω) →
  (∀ (d : ℕ), 2 ≤ d → PlaneWave.LensEstimate d) → 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [Threshold.lean](formal/Threshold.lean)

### 175 · `PlaneWave.level_mono`

```lean
@PlaneWave.level_mono : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)), Monotone (PlaneWave.neumannLevel Ω)
```

### 176 · `PlaneWave.zero_below`

```lean
@PlaneWave.zero_below : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω → 0 < R → 0 ∈ PlaneWave.below Ω R
```

### 177 · `PlaneWave.small_count`

```lean
@PlaneWave.small_count : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω →
    0 < R →
      PlaneWave.weyl Ω * R ^ d < 5000 / 3617 → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ d) < ↑(PlaneWave.neumannCount Ω R)
```

## [Smooth.lean](formal/Smooth.lean)

### 178 · `PlaneWave.indicator_profile`

```lean
@PlaneWave.indicator_profile : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  MeasurableSet Ω → MeasureTheory.volume Ω ≠ ⊤ → PlaneWave.Profile (Ω.indicator 1)
```

### 179 · `PlaneWave.blur_mass`

```lean
@PlaneWave.blur_mass : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ} (p : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure p],
  PlaneWave.Profile f →
    PlaneWave.Profile (PlaneWave.blur p f) ∧ ∫ (x : PlaneWave.E d), PlaneWave.blur p f x = ∫ (x : PlaneWave.E d), f x
```

### 180 · `PlaneWave.corr_reverse`

```lean
@PlaneWave.corr_reverse : ∀ {d : ℕ} (f g : PlaneWave.E d → ℝ) (h : PlaneWave.E d),
  PlaneWave.corr f g h = PlaneWave.corr g f (-h)
```

### 181 · `PlaneWave.corr_blur`

```lean
@PlaneWave.corr_blur : ∀ {d : ℕ} {f g : PlaneWave.E d → ℝ} (p : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure p],
  PlaneWave.Profile f →
    PlaneWave.Profile g →
      ∀ (h : PlaneWave.E d),
        PlaneWave.corr f (PlaneWave.blur p g) h = ∫ (z : PlaneWave.E d), PlaneWave.corr f g (h + z) ∂p
```

### 182 · `PlaneWave.corr_pair`

```lean
@PlaneWave.corr_pair : ∀ {d : ℕ} {f g : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    PlaneWave.Profile g →
      ∀ (v w : PlaneWave.E d),
        MeasureTheory.Integrable (fun x => f (x + v) * g (x + w)) MeasureTheory.volume ∧
          ∫ (x : PlaneWave.E d), f (x + v) * g (x + w) = PlaneWave.corr f g (w - v)
```

## [Steps.lean](formal/Steps.lean)

### 183 · `PlaneWave.step_pair`

```lean
@PlaneWave.step_pair : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (v w : PlaneWave.E d),
      MeasureTheory.Integrable (fun x => (f (x + w) - f (x + v)) ^ 2) MeasureTheory.volume ∧
        ∫ (x : PlaneWave.E d), (f (x + w) - f (x + v)) ^ 2 = 2 * (PlaneWave.corr f f 0 - PlaneWave.corr f f (w - v))
```

### 184 · `PlaneWave.step_first`

```lean
@PlaneWave.step_first : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (h : PlaneWave.E d), PlaneWave.firstEnergy f h = 2 * (PlaneWave.corr f f 0 - PlaneWave.corr f f h)
```

### 185 · `PlaneWave.step_second`

```lean
@PlaneWave.step_second : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (h : PlaneWave.E d), PlaneWave.secondEnergy f h = 4 * PlaneWave.firstEnergy f h - PlaneWave.firstEnergy f (2 • h)
```

### 186 · `PlaneWave.corr_integrable`

```lean
@PlaneWave.corr_integrable : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure μ] (t : ℝ),
      MeasureTheory.Integrable (fun z => PlaneWave.corr f f (t • z)) μ
```

## [HeatKernel.lean](formal/HeatKernel.lean)

### 187 · `PlaneWave.normal_translate`

```lean
PlaneWave.normal_translate : ∀ (v : NNReal) (b t : ℝ),
  ∫ (x : ℝ), Real.cos (b + t * x) ∂ProbabilityTheory.gaussianReal 0 v = Real.cos b * Real.exp (-↑v * t ^ 2 / 2)
```

### 188 · `PlaneWave.damped_average`

```lean
@PlaneWave.damped_average : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)]
  {lam a s : ℝ},
  0 < lam →
    0 ≤ a →
      0 ≤ s →
        ∀ (h : PlaneWave.E d) (t : ℝ),
          ∫ (z : PlaneWave.E d), PlaneWave.dampedCorr Ω lam a (h + t • z) ∂PlaneWave.noise d lam s =
            PlaneWave.dampedCorr Ω lam (a + s * t ^ 2 / 2) h
```

### 189 · `PlaneWave.heat_corr`

```lean
@PlaneWave.heat_corr : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        ∀ {lam a : ℝ},
          0 < lam →
            0 < a →
              ∀ (h : PlaneWave.E d),
                PlaneWave.corr (PlaneWave.heatProfile Ω lam a) (PlaneWave.heatProfile Ω lam a) h =
                  PlaneWave.dampedCorr Ω lam a h
```

## [HeatLimits.lean](formal/HeatLimits.lean)

### 190 · `PlaneWave.diff_exp_limit`

```lean
PlaneWave.diff_exp_limit : ∀ (y : ℝ),
  Filter.Tendsto (fun s => PlaneWave.diffExp s y) (nhdsWithin 0 (Set.Ioi 0)) (nhds y)
```

### 191 · `PlaneWave.diff_sq_limit`

```lean
PlaneWave.diff_sq_limit : ∀ (y : ℝ),
  Filter.Tendsto (fun s => PlaneWave.diffSq s y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (y ^ 2))
```

### 192 · `PlaneWave.diff_bounds`

```lean
@PlaneWave.diff_bounds : ∀ {s y : ℝ},
  0 < s → 0 ≤ y → PlaneWave.diffExp s y ∈ Set.Icc 0 y ∧ PlaneWave.diffSq s y ∈ Set.Icc 0 (y ^ 2)
```

### 193 · `PlaneWave.moment_limit`

```lean
@PlaneWave.moment_limit : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)]
  {lam a : ℝ},
  0 < lam →
    0 < a →
      ∀ (j : ℕ) (F : ℝ → ℝ → ℝ),
        (∀ (s : ℝ), Measurable (F s)) →
          (∀ (s y : ℝ), 0 < s → 0 ≤ y → F s y ∈ Set.Icc 0 (y ^ j)) →
            (∀ (y : ℝ), Filter.Tendsto (fun s => F s y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (y ^ j))) →
              Filter.Tendsto
                (fun s =>
                  ∫ (ξ : PlaneWave.E d),
                    F s (PlaneWave.radial lam ξ) * Real.exp (-a * PlaneWave.radial lam ξ) ∂PlaneWave.law Ω)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (PlaneWave.moment Ω lam a j))
```

### 194 · `PlaneWave.loss_limit`

```lean
@PlaneWave.loss_limit : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)]
  {lam a : ℝ},
  0 < lam →
    0 < a →
      Filter.Tendsto (fun s => (PlaneWave.moment Ω lam a 0 - PlaneWave.moment Ω lam (a + s) 0) / s)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (PlaneWave.moment Ω lam a 1))
```

### 195 · `PlaneWave.curvature_limit`

```lean
@PlaneWave.curvature_limit : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure (PlaneWave.law Ω)]
  {lam a : ℝ},
  0 < lam →
    0 < a →
      Filter.Tendsto
        (fun s =>
          (6 * PlaneWave.moment Ω lam a 0 - 8 * PlaneWave.moment Ω lam (a + s) 0 +
              2 * PlaneWave.moment Ω lam (a + 4 * s) 0) /
            (12 * s ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (PlaneWave.moment Ω lam a 2))
```

## [Energies.lean](formal/Energies.lean)

### 196 · `PlaneWave.corr_zero`

```lean
@PlaneWave.corr_zero : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)) (lam a : ℝ),
  PlaneWave.dampedCorr Ω lam a 0 = MeasureTheory.volume.real Ω * PlaneWave.moment Ω lam a 0
```

### 197 · `PlaneWave.heat_deficit`

```lean
@PlaneWave.heat_deficit : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {lam a : ℝ},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        0 < lam →
          0 < a →
            ∫ (x : PlaneWave.E d), Heat.D (PlaneWave.heatProfile Ω lam a x) =
              MeasureTheory.volume.real Ω * (1 - PlaneWave.moment Ω lam a 0)
```

### 198 · `PlaneWave.avg_shift`

```lean
@PlaneWave.avg_shift : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {lam a : ℝ},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        0 < lam →
          0 < a →
            ∀ {s : ℝ},
              0 < s →
                ∀ (t : ℝ),
                  have g := PlaneWave.heatProfile Ω lam a;
                  MeasureTheory.Integrable (fun z => PlaneWave.firstEnergy g (t • z)) (PlaneWave.noise d lam (2 * s)) ∧
                    ∫ (z : PlaneWave.E d), PlaneWave.firstEnergy g (t • z) ∂PlaneWave.noise d lam (2 * s) =
                      2 * MeasureTheory.volume.real Ω *
                        (PlaneWave.moment Ω lam a 0 - PlaneWave.moment Ω lam (a + s * t ^ 2) 0)
```

### 199 · `PlaneWave.first_limit`

```lean
@PlaneWave.first_limit : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {lam a : ℝ},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        0 < lam →
          0 < a →
            Filter.Tendsto
              (fun s => PlaneWave.energyMean PlaneWave.firstEnergy (PlaneWave.heatProfile Ω lam a) lam s / (2 * s))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (MeasureTheory.volume.real Ω * PlaneWave.moment Ω lam a 1))
```

### 200 · `PlaneWave.second_limit`

```lean
@PlaneWave.second_limit : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {lam a : ℝ},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        0 < lam →
          0 < a →
            Filter.Tendsto
              (fun s =>
                PlaneWave.energyMean PlaneWave.secondEnergy (PlaneWave.heatProfile Ω lam a) lam s / (12 * s ^ 2))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (MeasureTheory.volume.real Ω * PlaneWave.moment Ω lam a 2))
```

## [Spline.lean](formal/Spline.lean)

### 201 · `PlaneWave.arc_pos`

```lean
@PlaneWave.arc_pos : ∀ {l u r t : ℝ},
  l ∈ Set.Ioo 0 1 → u ∈ Set.Ioo 0 1 → r ∈ Set.Ioo 0 1 → t ∈ Set.Icc 0 1 → 0 < Heat.D (PlaneWave.arc l u r t)
```

### 202 · `PlaneWave.entropy_tangent`

```lean
@PlaneWave.entropy_tangent : ∀ {x : ℝ},
  0 < Heat.D x →
    ∀ (v w m B : ℝ), 0 ≤ B → 2 * B * (2 * w * v - w ^ 2) - B ^ 2 * (m ^ 2 + (1 - 2 * m) * x) ≤ v ^ 4 / Heat.D x
```

### 203 · `PlaneWave.spline_dual`

```lean
@PlaneWave.spline_dual : ∀ {l u r : ℝ},
  l ∈ Set.Ioo 0 1 →
    u ∈ Set.Ioo 0 1 →
      r ∈ Set.Ioo 0 1 →
        ∀ {B : ℝ},
          0 ≤ B →
            8 / 9 * (2 * B * ((r - l) / 2) ^ 2 - B ^ 2 * Heat.D (PlaneWave.center l u r)) + PlaneWave.edge u r -
                PlaneWave.edge l u ≤
              (r + l - 2 * u) ^ 2
```

### 204 · `PlaneWave.spline_entropy`

```lean
@PlaneWave.spline_entropy : ∀ {l u r : ℝ},
  l ∈ Set.Ioo 0 1 →
    u ∈ Set.Ioo 0 1 →
      r ∈ Set.Ioo 0 1 → PlaneWave.cost l u r ≤ (r + l - 2 * u) ^ 2 - PlaneWave.edge u r + PlaneWave.edge l u
```

## [Edges.lean](formal/Edges.lean)

### 205 · `PlaneWave.inward_limit`

```lean
PlaneWave.inward_limit : ∀ (x : ℝ), Filter.Tendsto (PlaneWave.inward x) (nhdsWithin 0 (Set.Ioi 0)) (nhds x)
```

### 206 · `PlaneWave.edge_limit`

```lean
@PlaneWave.edge_limit : ∀ {x y : ℝ},
  x ∈ Set.Icc 0 1 →
    y ∈ Set.Icc 0 1 →
      Filter.Tendsto (fun t => PlaneWave.edge (PlaneWave.inward x t) (PlaneWave.inward y t)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (PlaneWave.edge x y))
```

### 207 · `PlaneWave.spline_closed`

```lean
@PlaneWave.spline_closed : ∀ {l u r : ℝ},
  l ∈ Set.Icc 0 1 →
    u ∈ Set.Icc 0 1 →
      r ∈ Set.Icc 0 1 → PlaneWave.cost l u r ≤ (r + l - 2 * u) ^ 2 - PlaneWave.edge u r + PlaneWave.edge l u
```

### 208 · `PlaneWave.edge_bound`

```lean
@PlaneWave.edge_bound : ∀ {x y : ℝ}, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → ‖PlaneWave.edge x y‖ ≤ 2 * (x + y)
```

### 209 · `PlaneWave.spline_bound`

```lean
@PlaneWave.spline_bound : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (h : PlaneWave.E d),
      MeasureTheory.Integrable (fun x => PlaneWave.cost (f (x - h)) (f x) (f (x + h))) MeasureTheory.volume ∧
        PlaneWave.entropyEnergy f h ≤ PlaneWave.secondEnergy f h
```

## [LocalEnergy.lean](formal/LocalEnergy.lean)

### 210 · `PlaneWave.residual_pos`

```lean
@PlaneWave.residual_pos : ∀ {l u r : ℝ},
  l ∈ Set.Icc 0 1 → u ∈ Set.Icc 0 1 → r ∈ Set.Icc 0 1 → ∀ (b t : ℝ), 0 ≤ PlaneWave.residual b t l u r
```

### 211 · `PlaneWave.deficit_integrable`

```lean
@PlaneWave.deficit_integrable : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f → MeasureTheory.Integrable (fun x => Heat.D (f x)) MeasureTheory.volume
```

### 212 · `PlaneWave.spread_integral`

```lean
@PlaneWave.spread_integral : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (h : PlaneWave.E d),
      MeasureTheory.Integrable (fun x => PlaneWave.spread (f (x - h)) (f x) (f (x + h))) MeasureTheory.volume ∧
        ∫ (x : PlaneWave.E d), PlaneWave.spread (f (x - h)) (f x) (f (x + h)) =
          PlaneWave.deficitMass f + PlaneWave.firstEnergy f h / 3
```

### 213 · `PlaneWave.local_upper`

```lean
@PlaneWave.local_upper : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    ∀ (b t : ℝ) (h : PlaneWave.E d),
      have F := fun x => PlaneWave.residual b t (f (x - h)) (f x) (f (x + h));
      MeasureTheory.Integrable F MeasureTheory.volume ∧ ∫ (x : PlaneWave.E d), F x ≤ PlaneWave.integrated f b t h
```

## [Fourth.lean](formal/Fourth.lean)

### 214 · `PlaneWave.normal_fourth`

```lean
PlaneWave.normal_fourth : ∀ (v : NNReal), ∫ (x : ℝ), x ^ 4 ∂ProbabilityTheory.gaussianReal 0 v = 3 * ↑v ^ 2
```

## [GaussSquare.lean](formal/GaussSquare.lean)

### 215 · `PlaneWave.square_min`

```lean
PlaneWave.square_min : ∀ (v : NNReal) (b : ℝ) {D : ℝ},
  0 < D →
    ENNReal.ofReal (6 * b ^ 2 * D) ≤
      ∫⁻ (x : ℝ), ENNReal.ofReal (PlaneWave.squareTest b D x) ∂ProbabilityTheory.gaussianReal 0 v
```

### 216 · `PlaneWave.square_direction`

```lean
@PlaneWave.square_direction : ∀ {d : ℕ} (ξ : PlaneWave.E d) (lam b : ℝ) {D : ℝ},
  0 < D →
    ENNReal.ofReal (6 * b ^ 2 * D) ≤
      ∫⁻ (z : PlaneWave.E d), ENNReal.ofReal (PlaneWave.squareTest b D (PlaneWave.angle ξ z)) ∂PlaneWave.noise d lam 1
```

## [HeatRegularity.lean](formal/HeatRegularity.lean)

### 217 · `PlaneWave.noise_density`

```lean
@PlaneWave.noise_density : ∀ {d : ℕ} {lam a : ℝ},
  0 < lam →
    0 < a →
      have k := 1 / (2 * (a * lam));
      have c := ((Real.pi / k) ^ (↑d / 2))⁻¹;
      PlaneWave.noise d lam a = MeasureTheory.volume.withDensity fun x => ENNReal.ofReal (c * PlaneWave.damp k x)
```

### 218 · `PlaneWave.heat_differentiable`

```lean
@PlaneWave.heat_differentiable : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  MeasurableSet Ω →
    Bornology.IsBounded Ω → ∀ {lam a : ℝ}, 0 < lam → 0 < a → Differentiable ℝ (PlaneWave.heatProfile Ω lam a)
```

## [ResidualLimit.lean](formal/ResidualLimit.lean)

### 219 · `PlaneWave.sample_meas`

```lean
@PlaneWave.sample_meas : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f → ∀ (b : ℝ) (n : ℕ), Measurable (PlaneWave.sample f b n)
```

### 220 · `PlaneWave.centered_limit`

```lean
@PlaneWave.centered_limit : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  Differentiable ℝ f →
    ∀ (x z : PlaneWave.E d),
      Filter.Tendsto
        (fun n => (f (x + PlaneWave.width n • z) - f (x - PlaneWave.width n • z)) / (2 * PlaneWave.width n))
        Filter.atTop (nhds ((fderiv ℝ f x) z))
```

### 221 · `PlaneWave.sample_limit`

```lean
@PlaneWave.sample_limit : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  Differentiable ℝ f →
    ∀ (b : ℝ) (x z : PlaneWave.E d),
      0 < Heat.D (f x) →
        Filter.Tendsto (fun n => PlaneWave.sample f b n (x, z)) Filter.atTop
          (nhds (ENNReal.ofReal (PlaneWave.squareTest b (Heat.D (f x)) ((fderiv ℝ f x) z))))
```

### 222 · `PlaneWave.sample_lower`

```lean
@PlaneWave.sample_lower : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  Differentiable ℝ f →
    ∀ (lam b : ℝ) (x : PlaneWave.E d),
      ENNReal.ofReal (6 * b ^ 2 * Heat.D (f x)) ≤
        ∫⁻ (z : PlaneWave.E d),
          Filter.liminf (fun n => PlaneWave.sample f b n (x, z)) Filter.atTop ∂PlaneWave.noise d lam 1
```

### 223 · `PlaneWave.integrated_pos`

```lean
@PlaneWave.integrated_pos : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f → ∀ (b t : ℝ) (h : PlaneWave.E d), 0 ≤ PlaneWave.integrated f b t h
```

### 224 · `PlaneWave.residual_fatou`

```lean
@PlaneWave.residual_fatou : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  PlaneWave.Profile f →
    Differentiable ℝ f →
      ∀ (lam b L : ℝ),
        (∀ (t : ℝ), MeasureTheory.Integrable (fun z => PlaneWave.integrated f b t (t • z)) (PlaneWave.noise d lam 1)) →
          Filter.Tendsto
              (fun n =>
                ∫ (z : PlaneWave.E d),
                  PlaneWave.integrated f b (PlaneWave.width n) (PlaneWave.width n • z) ∂PlaneWave.noise d lam 1)
              Filter.atTop (nhds L) →
            6 * b ^ 2 * PlaneWave.deficitMass f ≤ L
```

## [MeanLimit.lean](formal/MeanLimit.lean)

### 225 · `PlaneWave.integrated_mean`

```lean
@PlaneWave.integrated_mean : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {lam a : ℝ},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        0 < lam →
          0 < a →
            ∀ (b t : ℝ),
              have f := PlaneWave.heatProfile Ω lam a;
              have s := t ^ 2 / 2;
              have V := MeasureTheory.volume.real Ω;
              MeasureTheory.Integrable (fun z => PlaneWave.integrated f b t (t • z)) (PlaneWave.noise d lam 1) ∧
                ∫ (z : PlaneWave.E d), PlaneWave.integrated f b t (t • z) ∂PlaneWave.noise d lam 1 =
                  9 / 8 / t ^ 4 *
                        (4 * (2 * V * (PlaneWave.moment Ω lam a 0 - PlaneWave.moment Ω lam (a + s) 0)) -
                          2 * V * (PlaneWave.moment Ω lam a 0 - PlaneWave.moment Ω lam (a + 4 * s) 0)) -
                      6 * b / (4 * t ^ 2) *
                        (2 * V * (PlaneWave.moment Ω lam a 0 - PlaneWave.moment Ω lam (a + 4 * s) 0)) +
                    9 * b ^ 2 *
                      (V * (1 - PlaneWave.moment Ω lam a 0) +
                        2 * V * (PlaneWave.moment Ω lam a 0 - PlaneWave.moment Ω lam (a + s) 0) / 3)
```

### 226 · `PlaneWave.mean_limit`

```lean
@PlaneWave.mean_limit : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {lam a : ℝ},
  IsOpen Ω →
    MeasureTheory.volume Ω ≠ 0 →
      MeasureTheory.volume Ω ≠ ⊤ →
        0 < lam →
          0 < a →
            ∀ (b : ℝ),
              have V := MeasureTheory.volume.real Ω;
              Filter.Tendsto
                (fun n =>
                  ∫ (z : PlaneWave.E d),
                    PlaneWave.integrated (PlaneWave.heatProfile Ω lam a) b (PlaneWave.width n)
                      (PlaneWave.width n • z) ∂PlaneWave.noise d lam 1)
                Filter.atTop
                (nhds
                  (27 / 8 * V * PlaneWave.moment Ω lam a 2 - 6 * b * V * PlaneWave.moment Ω lam a 1 +
                    9 * b ^ 2 * (V * (1 - PlaneWave.moment Ω lam a 0))))
```

## [HeatBound.lean](formal/HeatBound.lean)

### 227 · `PlaneWave.heat_moment_bound`

```lean
@PlaneWave.heat_moment_bound : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  IsOpen Ω →
    Ω.Nonempty →
      Bornology.IsBounded Ω →
        ∀ {lam a : ℝ},
          0 < lam →
            0 < a →
              8 / 9 * PlaneWave.moment Ω lam a 1 ^ 2 ≤ (1 - PlaneWave.moment Ω lam a 0) * PlaneWave.moment Ω lam a 2
```

### 228 · `PlaneWave.heat_estimate`

```lean
@PlaneWave.heat_estimate : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  2 ≤ d → IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → PlaneWave.HeatEstimate Ω
```

### 229 · `PlaneWave.count_of_lens`

```lean
@PlaneWave.count_of_lens : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  2 ≤ d →
    PlaneWave.Admissible Ω →
      ∀ {R : ℝ},
        0 < R → PlaneWave.LensEstimate d → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ d) < ↑(PlaneWave.neumannCount Ω R)
```

### 230 · `PlaneWave.counting_of_lenses`

```lean
PlaneWave.counting_of_lenses : (∀ (d : ℕ), 2 ≤ d → PlaneWave.LensEstimate d) → PlaneWave.CountingClaim
```

### 231 · `PlaneWave.trace_lower_of_lenses`

```lean
PlaneWave.trace_lower_of_lenses : (∀ (d : ℕ), 2 ≤ d → PlaneWave.LensEstimate d) → 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [Midpoint.lean](formal/Midpoint.lean)

### 232 · `PlaneWave.dim_pos`

```lean
PlaneWave.dim_pos : ∀ (d : ℕ) [NeZero d], 0 < ↑d
```

### 233 · `PlaneWave.level_pos`

```lean
@PlaneWave.level_pos : ∀ {d : ℕ} [NeZero d] (x : PlaneWave.E d), 0 < PlaneWave.level x ↔ ‖x‖ < 1
```

### 234 · `PlaneWave.unit_weight_raw`

```lean
@PlaneWave.unit_weight_raw : ∀ {d : ℕ} [NeZero d] (x : PlaneWave.E d),
  PlaneWave.raw (PlaneWave.radius d • x) = PlaneWave.unitWeight x
```

### 235 · `PlaneWave.radius_sq`

```lean
PlaneWave.radius_sq : ∀ (d : ℕ) [NeZero d], PlaneWave.radius d ^ 2 * (1 + 2 * PlaneWave.offset d / ↑d) = 1
```

### 236 · `PlaneWave.deficit_unit`

```lean
@PlaneWave.deficit_unit : ∀ {d : ℕ} [NeZero d] (x : PlaneWave.E d),
  1 - ‖PlaneWave.radius d • x‖ ^ 2 = PlaneWave.jac d * (PlaneWave.offset d + PlaneWave.level x)
```

### 237 · `PlaneWave.midpoint_factor`

```lean
@PlaneWave.midpoint_factor : ∀ {d : ℕ} [NeZero d] (h x : PlaneWave.E d),
  1 - inner ℝ (PlaneWave.radius d • (x + h)) (PlaneWave.radius d • (x - h)) =
    PlaneWave.jac d * (PlaneWave.offset d + PlaneWave.midY h + PlaneWave.midDepth h x)
```

### 238 · `PlaneWave.shift_scale`

```lean
@PlaneWave.shift_scale : ∀ {d : ℕ} (ξ : PlaneWave.E d), (2 * PlaneWave.radius d) • PlaneWave.halfShift ξ = ξ
```

### 239 · `PlaneWave.shift_y`

```lean
@PlaneWave.shift_y : ∀ {d : ℕ} (ξ : PlaneWave.E d),
  PlaneWave.midY (PlaneWave.halfShift ξ) = PlaneWave.radial (PlaneWave.frequencyScale d) ξ
```

### 240 · `PlaneWave.shift_inside`

```lean
@PlaneWave.shift_inside : ∀ {d : ℕ} [NeZero d] (ξ : PlaneWave.E d),
  ‖ξ‖ < 2 * PlaneWave.radius d → PlaneWave.midY (PlaneWave.halfShift ξ) < ↑d
```

### 241 · `PlaneWave.levels`

```lean
@PlaneWave.levels : ∀ {d : ℕ} (h x : PlaneWave.E d),
  PlaneWave.level (x + h) = PlaneWave.midDepth h x - ↑d * inner ℝ h x ∧
    PlaneWave.level (x - h) = PlaneWave.midDepth h x + ↑d * inner ℝ h x
```

## [ScaledLens.lean](formal/ScaledLens.lean)

### 242 · `PlaneWave.dilation`

```lean
@PlaneWave.dilation : ∀ {d : ℕ} (f : PlaneWave.E d → ℝ) {r : ℝ},
  0 < r → ∀ (b : PlaneWave.E d), ∫ (p : PlaneWave.E d), f p = r ^ d * ∫ (x : PlaneWave.E d), f (r • x + b)
```

### 243 · `PlaneWave.weight_scale`

```lean
@PlaneWave.weight_scale : ∀ {d : ℕ} [NeZero d] (x : PlaneWave.E d),
  ↑(PlaneWave.weight (PlaneWave.radius d • x)) = PlaneWave.unitWeight x / ∫ (p : PlaneWave.E d), PlaneWave.raw p
```

### 244 · `PlaneWave.trace_scale`

```lean
PlaneWave.trace_scale : ∀ (d : ℕ) [NeZero d],
  PlaneWave.traceWeight PlaneWave.weight =
    PlaneWave.radius d ^ d * ((PlaneWave.jac d / ∫ (p : PlaneWave.E d), PlaneWave.raw p) * PlaneWave.unitMass d)
```

### 245 · `PlaneWave.lens_scale`

```lean
@PlaneWave.lens_scale : ∀ {d : ℕ} [NeZero d] (h : PlaneWave.E d),
  PlaneWave.lens PlaneWave.weight ((2 * PlaneWave.radius d) • h) =
    PlaneWave.radius d ^ d * ((PlaneWave.jac d / ∫ (p : PlaneWave.E d), PlaneWave.raw p) ^ 2 * PlaneWave.midIntegral h)
```

### 246 · `PlaneWave.ratio_scale`

```lean
@PlaneWave.ratio_scale : ∀ {d : ℕ} [NeZero d] (ξ : PlaneWave.E d),
  PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ = PlaneWave.scaledRatio (PlaneWave.halfShift ξ)
```

### 247 · `PlaneWave.ratio_isometry`

```lean
@PlaneWave.ratio_isometry : ∀ {d : ℕ} (h : PlaneWave.E d) (U : PlaneWave.E d ≃ₗᵢ[ℝ] PlaneWave.E d),
  PlaneWave.scaledRatio (U h) = PlaneWave.scaledRatio h
```

## [RadialBall.lean](formal/RadialBall.lean)

### 248 · `PlaneWave.ball_positive`

```lean
PlaneWave.ball_positive : ∀ (d : ℕ) [NeZero d], 0 < PlaneWave.ballVol d
```

### 249 · `PlaneWave.ball_volume`

```lean
@PlaneWave.ball_volume : ∀ {d : ℕ} [NeZero d] {R : ℝ},
  0 ≤ R → MeasureTheory.volume.real (Metric.ball 0 R) = R ^ d * PlaneWave.ballVol d
```

### 250 · `PlaneWave.radial_ball`

```lean
PlaneWave.radial_ball : ∀ (d : ℕ) [NeZero d] (F : ℝ → ℝ) {R : ℝ},
  0 ≤ R →
    ∫ (x : PlaneWave.E d) in Metric.ball 0 R, F ‖x‖ = ↑d * PlaneWave.ballVol d * ∫ (t : ℝ) in 0..R, t ^ (d - 1) * F t
```

### 251 · `PlaneWave.ball_power`

```lean
PlaneWave.ball_power : ∀ (d : ℕ) [NeZero d] (k : ℕ),
  ∫ (x : PlaneWave.E d) in Metric.ball 0 1, ‖x‖ ^ k = ↑d * PlaneWave.ballVol d / (↑d + ↑k)
```

### 252 · `PlaneWave.second_shell`

```lean
PlaneWave.second_shell : ∀ (d : ℕ) [NeZero d],
  ∫ (x : PlaneWave.E d) in Metric.ball 0 1, PlaneWave.level x ^ 2 ≤ 2 * PlaneWave.ballVol d
```

### 253 · `PlaneWave.mass_integral`

```lean
PlaneWave.mass_integral : ∀ (d : ℕ) [NeZero d],
  PlaneWave.unitMass d =
    ↑d * PlaneWave.ballVol d *
      ∫ (t : ℝ) in 0..1,
        t ^ (d - 1) * ((PlaneWave.offset d + ↑d / 2 * (1 - t ^ 2)) * PlaneWave.profile d (↑d / 2 * (1 - t ^ 2)))
```

## [Shell.lean](formal/Shell.lean)

### 254 · `PlaneWave.high_offset`

```lean
@PlaneWave.high_offset : ∀ {d : ℕ}, 42 ≤ d → 23 / 100 ≤ PlaneWave.offset d ∧ PlaneWave.offset d ≤ 1 / 4
```

### 255 · `PlaneWave.radius_lower`

```lean
@PlaneWave.radius_lower : ∀ {d : ℕ}, 42 ≤ d → 1 / 2 ≤ PlaneWave.radius d ^ d
```

### 256 · `PlaneWave.window_nonneg`

```lean
PlaneWave.window_nonneg : ∀ (d : ℕ) (t : ℝ), 0 ≤ PlaneWave.window d t
```

### 257 · `PlaneWave.window_bound`

```lean
@PlaneWave.window_bound : ∀ {d : ℕ}, 42 ≤ d → ∀ (t : ℝ), PlaneWave.window d t ≤ 11 / 10
```

### 258 · `PlaneWave.shell_point`

```lean
@PlaneWave.shell_point : ∀ {d : ℕ},
  42 ≤ d → ∀ {t : ℝ}, 1 / 8 ≤ t → t ≤ 1 → 3 / 40 ≤ (PlaneWave.offset d + t) * PlaneWave.window d t
```

### 259 · `PlaneWave.unit_mass_integrable`

```lean
PlaneWave.unit_mass_integrable : ∀ (d : ℕ) [NeZero d],
  MeasureTheory.Integrable (fun x => (PlaneWave.offset d + PlaneWave.level x) * PlaneWave.unitWeight x)
    MeasureTheory.volume
```

## [Annulus.lean](formal/Annulus.lean)

### 260 · `PlaneWave.shell_radii`

```lean
@PlaneWave.shell_radii : ∀ {d : ℕ},
  42 ≤ d →
    have a := 1 / ↑d;
    (1 - a) ^ d ≤ 2 / 5 ∧ 3 / 4 ≤ (1 - a / 4) ^ d
```

### 261 · `PlaneWave.shell_mass`

```lean
@PlaneWave.shell_mass : ∀ {d : ℕ}, 42 ≤ d → PlaneWave.ballVol d / 40 ≤ PlaneWave.unitMass d
```

## [Axis.lean](formal/Axis.lean)

### 262 · `PlaneWave.axis_length`

```lean
PlaneWave.axis_length : ∀ (d : ℕ) [inst : NeZero d] {y : ℝ}, 0 ≤ y → PlaneWave.midY (PlaneWave.axis d y) = y
```

### 263 · `PlaneWave.rank_one`

```lean
@PlaneWave.rank_one : ∀ {d : ℕ} [inst : NeZero d] (h : PlaneWave.E d),
  PlaneWave.scaledRatio h = PlaneWave.scalarLens d (PlaneWave.midY h)
```

### 264 · `PlaneWave.lens_radial`

```lean
@PlaneWave.lens_radial : ∀ {d : ℕ} [inst : NeZero d] (ξ : PlaneWave.E d),
  PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ =
    PlaneWave.scalarLens d (PlaneWave.radial (PlaneWave.frequencyScale d) ξ)
```

### 265 · `PlaneWave.axis_kernel`

```lean
@PlaneWave.axis_kernel : ∀ {d : ℕ} [inst : NeZero d] {y : ℝ},
  0 ≤ y →
    ∀ (x : PlaneWave.E d),
      PlaneWave.midKernel (PlaneWave.axis d y) x =
        (PlaneWave.offset d + y + PlaneWave.sliceDepth y x) ^ 2 *
            PlaneWave.window d (PlaneWave.sliceDepth y x - PlaneWave.tilt y x) *
          PlaneWave.window d (PlaneWave.sliceDepth y x + PlaneWave.tilt y x)
```

### 266 · `PlaneWave.in_lens_mono`

```lean
@PlaneWave.in_lens_mono : ∀ {d : ℕ} [inst : NeZero d] {y v : ℝ},
  y ≤ v → ∀ (x : PlaneWave.E d), PlaneWave.inLens v x → PlaneWave.inLens y x
```

### 267 · `PlaneWave.mid_integrable`

```lean
@PlaneWave.mid_integrable : ∀ {d : ℕ} [NeZero d] (h : PlaneWave.E d),
  MeasureTheory.Integrable (PlaneWave.midKernel h) MeasureTheory.volume
```

## [Enclosure.lean](formal/Enclosure.lean)

### 268 · `PlaneWave.mid_nonneg`

```lean
@PlaneWave.mid_nonneg : ∀ {d : ℕ} (h x : PlaneWave.E d), 0 ≤ PlaneWave.midKernel h x
```

### 269 · `PlaneWave.mid_active`

```lean
@PlaneWave.mid_active : ∀ {d : ℕ} {h x : PlaneWave.E d},
  PlaneWave.midKernel h x ≠ 0 → 0 < PlaneWave.level (x + h) ∧ 0 < PlaneWave.level (x - h) ∧ 0 < PlaneWave.midDepth h x
```

### 270 · `PlaneWave.inner_radius`

```lean
@PlaneWave.inner_radius : ∀ {d : ℕ} (h : PlaneWave.E d),
  PlaneWave.midY h < ↑d →
    0 < PlaneWave.innerRadius h ∧
      PlaneWave.innerRadius h ^ 2 = 1 - PlaneWave.midY h / ↑d ∧
        PlaneWave.innerRadius h ^ 2 ≤ 1 ∧ PlaneWave.innerRadius h ^ d ≤ Real.exp (-PlaneWave.midY h / 2)
```

### 271 · `PlaneWave.kernel_majorant`

```lean
@PlaneWave.kernel_majorant : ∀ {d : ℕ},
  42 ≤ d →
    ∀ {h : PlaneWave.E d},
      PlaneWave.midY h < ↑d →
        ∀ (x : PlaneWave.E d), PlaneWave.midKernel h (PlaneWave.innerRadius h • x) ≤ PlaneWave.majorant h x
```

### 272 · `PlaneWave.majorant_integral`

```lean
@PlaneWave.majorant_integral : ∀ {d : ℕ} [NeZero d] (h : PlaneWave.E d),
  MeasureTheory.Integrable (PlaneWave.majorant h) MeasureTheory.volume ∧
    ∫ (x : PlaneWave.E d), PlaneWave.majorant h x ≤ 3 * (PlaneWave.midY h + 2) ^ 2 * PlaneWave.ballVol d
```

### 273 · `PlaneWave.mid_bound`

```lean
@PlaneWave.mid_bound : ∀ {d : ℕ},
  42 ≤ d →
    ∀ {h : PlaneWave.E d},
      PlaneWave.midY h < ↑d →
        PlaneWave.midIntegral h ≤
          3 * (PlaneWave.midY h + 2) ^ 2 * PlaneWave.ballVol d * Real.exp (-PlaneWave.midY h / 2)
```

## [LensTail.lean](formal/LensTail.lean)

### 274 · `PlaneWave.scaled_bound`

```lean
@PlaneWave.scaled_bound : ∀ {d : ℕ},
  42 ≤ d →
    ∀ {h : PlaneWave.E d},
      PlaneWave.midY h < ↑d →
        PlaneWave.scaledRatio h ≤ 9600 * (PlaneWave.midY h + 2) ^ 2 * Real.exp (-PlaneWave.midY h / 2)
```

### 275 · `PlaneWave.exponential_tail`

```lean
@PlaneWave.exponential_tail : ∀ {y : ℝ},
  49 ≤ y →
    9600 * (y + 2) ^ 2 * Real.exp (-y / 2) <
      5000 / 3617 *
        (Real.exp (-(10715 / 100000) * y) * Envelope.H (213 / 1000) (4857 / 10000) (11 / 100) (10715 / 100000) y)
```

### 276 · `PlaneWave.scaled_tail`

```lean
@PlaneWave.scaled_tail : ∀ {d : ℕ} {h : PlaneWave.E d},
  49 ≤ PlaneWave.midY h → PlaneWave.midY h < ↑d → PlaneWave.scaledRatio h < PlaneWave.comparison d (PlaneWave.midY h)
```

### 277 · `PlaneWave.lens_tail`

```lean
@PlaneWave.lens_tail : ∀ {d : ℕ},
  2 ≤ d →
    ∀ (ξ : PlaneWave.E d),
      49 ≤ PlaneWave.radial (PlaneWave.frequencyScale d) ξ →
        PlaneWave.lensRatio PlaneWave.weight (PlaneWave.ballVol d) ξ < 5000 / 3617 * PlaneWave.envelope ξ
```

## [Alternating.lean](formal/Alternating.lean)

### 278 · `PlaneWave.trunc_zero`

```lean
PlaneWave.trunc_zero : ∀ (n : ℕ), PlaneWave.truncExp n 0 = 1
```

### 279 · `PlaneWave.trunc_deriv`

```lean
PlaneWave.trunc_deriv : ∀ (n : ℕ) (x : ℝ),
  HasDerivAt (fun t => Real.exp t * PlaneWave.truncExp n t) (Real.exp x * ((-x) ^ n / ↑n.factorial)) x
```

### 280 · `PlaneWave.trunc_even`

```lean
PlaneWave.trunc_even : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → Real.exp (-x) ≤ PlaneWave.truncExp (2 * n) x
```

### 281 · `PlaneWave.trunc_odd`

```lean
PlaneWave.trunc_odd : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → PlaneWave.truncExp (2 * n + 1) x ≤ Real.exp (-x)
```

## [BallMoments.lean](formal/BallMoments.lean)

### 282 · `PlaneWave.level_recurrence`

```lean
PlaneWave.level_recurrence : ∀ (d : ℕ) [NeZero d] (j : ℕ),
  (↑d + 2 * (↑j + 1)) * ∫ (t : ℝ) in 0..1, PlaneWave.levelPower d (j + 1) t =
    ↑d * (↑j + 1) * ∫ (t : ℝ) in 0..1, PlaneWave.levelPower d j t
```

### 283 · `PlaneWave.ball_moment`

```lean
PlaneWave.ball_moment : ∀ (d : ℕ) [NeZero d] (j : ℕ),
  ∫ (x : PlaneWave.E d) in Metric.ball 0 1, PlaneWave.level x ^ j = PlaneWave.ballVol d * PlaneWave.unitMoment d j
```

## [FiniteCover.lean](formal/FiniteCover.lean)

### 284 · `PlaneWave.cap_meas`

```lean
PlaneWave.cap_meas : ∀ (d : ℕ) [inst : NeZero d] (y : ℝ), MeasurableSet (PlaneWave.cap d y)
```

### 285 · `PlaneWave.finite_shape`

```lean
@PlaneWave.finite_shape : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y : ℝ},
      0 ≤ y →
        ∀ (x : PlaneWave.E d),
          PlaneWave.midKernel (PlaneWave.axis d y) x =
            (PlaneWave.cap d y).indicator
              (fun z =>
                (PlaneWave.offset d + y + PlaneWave.sliceDepth y z) ^ 2 *
                  Real.exp (-2 * PlaneWave.decay d * PlaneWave.sliceDepth y z))
              x
```

### 286 · `PlaneWave.growth_nonneg`

```lean
PlaneWave.growth_nonneg : ∀ (d : ℕ) (y h : ℝ), 0 ≤ PlaneWave.growth d y h
```

### 287 · `PlaneWave.growth_point`

```lean
@PlaneWave.growth_point : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y v h : ℝ},
      0 ≤ y →
        y ≤ v →
          v ≤ y + h →
            ∀ (x : PlaneWave.E d),
              PlaneWave.midKernel (PlaneWave.axis d v) x ≤
                PlaneWave.growth d y h * PlaneWave.midKernel (PlaneWave.axis d y) x
```

### 288 · `PlaneWave.growth_integral`

```lean
@PlaneWave.growth_integral : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y v h : ℝ},
      0 ≤ y → y ≤ v → v ≤ y + h → PlaneWave.scalarLens d v ≤ PlaneWave.growth d y h * PlaneWave.scalarLens d y
```

### 289 · `PlaneWave.finite_cover`

```lean
@PlaneWave.finite_cover : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y v h : ℝ},
      0 ≤ y →
        y ≤ v →
          v ≤ y + h →
            Real.exp (PlaneWave.tau d * v) * PlaneWave.scalarLens d v ≤
              Real.exp (PlaneWave.tau d * y) * PlaneWave.scalarLens d y *
                  Real.exp ((PlaneWave.tau d + PlaneWave.decay d) * h) *
                (1 + h / (2 * (PlaneWave.offset d + y))) ^ 2
```

## [Truncated.lean](formal/Truncated.lean)

### 290 · `PlaneWave.on_bounded`

```lean
@PlaneWave.on_bounded : ∀ {d : ℕ} {S : Set (PlaneWave.E d)},
  Bornology.IsBounded S → ∀ {f : PlaneWave.E d → ℝ}, Continuous f → MeasureTheory.IntegrableOn f S MeasureTheory.volume
```

### 291 · `PlaneWave.trunc_continuous`

```lean
PlaneWave.trunc_continuous : ∀ (n : ℕ), Continuous (PlaneWave.truncExp n)
```

### 292 · `PlaneWave.poly_integral_sum`

```lean
@PlaneWave.poly_integral_sum : ∀ {d : ℕ} {S : Set (PlaneWave.E d)},
  Bornology.IsBounded S →
    ∀ {T P : PlaneWave.E d → ℝ},
      Continuous T →
        Continuous P →
          ∀ (c : ℝ) (n : ℕ),
            PlaneWave.polyIntegral S T P c n =
              ∑ j ∈ Finset.range (n + 1), PlaneWave.coeffExp c j * ∫ (x : PlaneWave.E d) in S, P x * T x ^ j
```

### 293 · `PlaneWave.cap_bounded`

```lean
PlaneWave.cap_bounded : ∀ (d : ℕ) [inst : NeZero d] {y : ℝ}, 0 ≤ y → Bornology.IsBounded (PlaneWave.cap d y)
```

### 294 · `PlaneWave.mass_truncated`

```lean
@PlaneWave.mass_truncated : ∀ {d : ℕ} [NeZero d],
  d ≤ 41 →
    ∀ (n : ℕ),
      PlaneWave.polyIntegral (Metric.ball 0 1) PlaneWave.level (fun x => PlaneWave.offset d + PlaneWave.level x)
          (PlaneWave.decay d) (2 * n + 1) ≤
        PlaneWave.unitMass d
```

### 295 · `PlaneWave.lens_truncated`

```lean
@PlaneWave.lens_truncated : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y : ℝ},
      0 ≤ y →
        ∀ (n : ℕ),
          PlaneWave.midIntegral (PlaneWave.axis d y) ≤
            PlaneWave.polyIntegral (PlaneWave.cap d y) (PlaneWave.sliceDepth y)
              (fun x => (PlaneWave.offset d + y + PlaneWave.sliceDepth y x) ^ 2) (2 * PlaneWave.decay d) (2 * n)
```

## [TaylorSums.lean](formal/TaylorSums.lean)

### 296 · `PlaneWave.lower_sum_exact`

```lean
PlaneWave.lower_sum_exact : ∀ (d : ℕ) [NeZero d] (n : ℕ),
  PlaneWave.ballVol d * PlaneWave.lowerSum d n =
    PlaneWave.polyIntegral (Metric.ball 0 1) PlaneWave.level (fun x => PlaneWave.offset d + PlaneWave.level x)
      (PlaneWave.decay d) (2 * n + 1)
```

### 297 · `PlaneWave.lower_sum_bound`

```lean
@PlaneWave.lower_sum_bound : ∀ {d : ℕ} [NeZero d],
  d ≤ 41 → ∀ (n : ℕ), PlaneWave.ballVol d * PlaneWave.lowerSum d n ≤ PlaneWave.unitMass d
```

### 298 · `PlaneWave.cap_expand`

```lean
@PlaneWave.cap_expand : ∀ {d : ℕ} [inst : NeZero d] {y : ℝ},
  0 ≤ y →
    ∀ (j : ℕ),
      ∫ (x : PlaneWave.E d) in PlaneWave.cap d y,
          (PlaneWave.offset d + y + PlaneWave.sliceDepth y x) ^ 2 * PlaneWave.sliceDepth y x ^ j =
        PlaneWave.ballVol d *
          ((PlaneWave.offset d + y) ^ 2 * PlaneWave.capMoment d y j +
              2 * (PlaneWave.offset d + y) * PlaneWave.capMoment d y (j + 1) +
            PlaneWave.capMoment d y (j + 2))
```

### 299 · `PlaneWave.upper_sum_bound`

```lean
@PlaneWave.upper_sum_bound : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y : ℝ},
      0 ≤ y → ∀ (n : ℕ), PlaneWave.midIntegral (PlaneWave.axis d y) ≤ PlaneWave.ballVol d * PlaneWave.upperSum d y n
```

### 300 · `PlaneWave.finite_endpoint`

```lean
@PlaneWave.finite_endpoint : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    ∀ {y : ℝ},
      0 ≤ y →
        ∀ {n : ℕ},
          0 < PlaneWave.lowerSum d n →
            ∀ (m : ℕ),
              PlaneWave.scalarLens d y ≤
                PlaneWave.upperSum d y m / (PlaneWave.radius d ^ d * PlaneWave.lowerSum d n ^ 2)
```

## [CellFloor.lean](formal/CellFloor.lean)

### 301 · `PlaneWave.bump_min`

```lean
PlaneWave.bump_min : ∀ (b : ℝ) {l r x : ℝ},
  l ≤ x → x ≤ r → min (PlaneWave.bump b l) (PlaneWave.bump b r) ≤ PlaneWave.bump b x
```

### 302 · `PlaneWave.floor_valid`

```lean
PlaneWave.floor_valid : ∀ (d : ℕ) {l r x : ℝ},
  l ≤ x →
    x ≤ r →
      PlaneWave.floorH d l r ≤ Envelope.H (PlaneWave.mix d) (PlaneWave.beta d) (PlaneWave.delta d) (PlaneWave.tau d) x
```

### 303 · `PlaneWave.cover_elim`

```lean
@PlaneWave.cover_elim : ∀ {test : ℝ → ℝ → Prop} {l r x : ℝ},
  PlaneWave.Covered test l r → l ≤ x → x ≤ r → ∃ v w, v ≤ x ∧ x ≤ w ∧ test v w
```

## [LensReduction.lean](formal/LensReduction.lean)

### 304 · `PlaneWave.finite_cell`

```lean
@PlaneWave.finite_cell : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    0 < PlaneWave.lowerSum d (d + 35) →
      ∀ {l r v : ℝ}, l ≤ v → v ≤ r → PlaneWave.finiteTest d l r → PlaneWave.scalarLens d v < PlaneWave.comparison d v
```

### 305 · `PlaneWave.finite_scalar`

```lean
@PlaneWave.finite_scalar : ∀ {d : ℕ} [inst : NeZero d],
  d ≤ 41 →
    PlaneWave.finiteCertificate d → ∀ {y : ℝ}, 0 ≤ y → y ≤ ↑d → PlaneWave.scalarLens d y < PlaneWave.comparison d y
```

### 306 · `PlaneWave.lens_of_checks`

```lean
@PlaneWave.lens_of_checks : ∀ {d : ℕ} [inst : NeZero d],
  2 ≤ d → (d ≤ 41 → PlaneWave.finiteCertificate d) → (42 ≤ d → PlaneWave.highComparison d) → PlaneWave.LensEstimate d
```

### 307 · `PlaneWave.lower_bounds_of_checks`

```lean
PlaneWave.lower_bounds_of_checks : PlaneWave.finiteChecks →
  PlaneWave.highChecks → PlaneWave.CountingClaim ∧ 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [PolarSlice.lean](formal/PolarSlice.lean)

### 308 · `PlaneWave.split_volume`

```lean
PlaneWave.split_volume : ∀ (m : ℕ),
  MeasureTheory.MeasurePreserving (⇑(PlaneWave.splitAxis m)) MeasureTheory.volume MeasureTheory.volume
```

### 309 · `PlaneWave.split_sq`

```lean
@PlaneWave.split_sq : ∀ {m : ℕ} (x : PlaneWave.E (m + 1)), ‖x‖ ^ 2 = x 0 ^ 2 + ‖((PlaneWave.splitAxis m) x).2‖ ^ 2
```

### 310 · `PlaneWave.polar_slice`

```lean
@PlaneWave.polar_slice : ∀ {m : ℕ} [NeZero m] {f : PlaneWave.E (m + 1) → ℝ},
  MeasureTheory.Integrable f MeasureTheory.volume →
    ∀ (F : ℝ → ℝ → ℝ),
      (∀ (x : PlaneWave.E (m + 1)), f x = F (x 0) (‖x‖ ^ 2)) →
        ∫ (x : PlaneWave.E (m + 1)), f x = PlaneWave.axialIntegral m F
```

## [PolarLens.lean](formal/PolarLens.lean)

### 311 · `PlaneWave.polar_lens`

```lean
PlaneWave.polar_lens : ∀ (m : ℕ) [NeZero m] {y : ℝ},
  0 ≤ y →
    PlaneWave.scalarLens (m + 1) y =
      PlaneWave.ballVol (m + 1) * PlaneWave.axialIntegral m (PlaneWave.axialKernel (m + 1) y) /
        (PlaneWave.radius (m + 1) ^ (m + 1) * PlaneWave.unitMass (m + 1) ^ 2)
```

### 312 · `PlaneWave.polar_cap`

```lean
PlaneWave.polar_cap : ∀ (m : ℕ) [NeZero m] {y : ℝ},
  0 ≤ y →
    ∀ (j : ℕ),
      PlaneWave.capMoment (m + 1) y j =
        PlaneWave.axialIntegral m (PlaneWave.axialPower (m + 1) y j) / PlaneWave.ballVol (m + 1)
```

### 313 · `PlaneWave.cap_at_zero`

```lean
PlaneWave.cap_at_zero : ∀ (m : ℕ) [inst : NeZero m] (j : ℕ), PlaneWave.capMoment m 0 j = PlaneWave.unitMoment m j
```

## [CapSection.lean](formal/CapSection.lean)

### 314 · `PlaneWave.section_moment`

```lean
@PlaneWave.section_moment : ∀ {m : ℕ} [NeZero m] (A C R : ℝ) (j : ℕ),
  ∫ (t : ℝ) in 0..R, t ^ (m - 1) * (A - C * t ^ 2) ^ j = R ^ m * PlaneWave.sectionPoly m A (A - C * R ^ 2) j
```

### 315 · `PlaneWave.cap_section`

```lean
@PlaneWave.cap_section : ∀ {m : ℕ} [NeZero m] {A B C : ℝ},
  0 < C →
    ∀ (j : ℕ),
      (∫ (t : ℝ) in Set.Ioi 0, t ^ (m - 1) * if B < A - C * t ^ 2 then (A - C * t ^ 2) ^ j else 0) =
        PlaneWave.capSection m A B C j
```

### 316 · `PlaneWave.cap_one_dimensional`

```lean
PlaneWave.cap_one_dimensional : ∀ (m : ℕ) [NeZero m] {y : ℝ},
  0 ≤ y →
    ∀ (j : ℕ),
      PlaneWave.capMoment (m + 1) y j =
        (∫ (a : ℝ),
            ↑m * PlaneWave.ballVol m *
              PlaneWave.capSection m (PlaneWave.axialDepth (m + 1) y (a ^ 2)) |PlaneWave.axialTilt (m + 1) y a|
                (↑(m + 1) / 2) j) /
          PlaneWave.ballVol (m + 1)
```

## [ArcDisk.lean](formal/ArcDisk.lean)

### 317 · `PlaneWave.arc_gap`

```lean
PlaneWave.arc_gap : ∀ (d h t : ℝ), 2 * PlaneWave.arcA d h t - 2 * PlaneWave.arcB d h t = d * Real.sin t ^ 2
```

### 318 · `PlaneWave.disk_identity`

```lean
@PlaneWave.disk_identity : ∀ {m : ℕ} [NeZero m] (d h t : ℝ) (j : ℕ),
  (↑m + 2 * ↑j) * PlaneWave.disk m d h j t =
    Real.sin t ^ m * PlaneWave.arcB d h t ^ j + 2 * ↑j * PlaneWave.arcA d h t * PlaneWave.disk m d h (j - 1) t
```

### 319 · `PlaneWave.disk_deriv`

```lean
@PlaneWave.disk_deriv : ∀ {m : ℕ} [NeZero m] (d h t : ℝ) (j : ℕ),
  HasDerivAt (PlaneWave.disk m d h j)
    (Real.cos t * Real.sin t ^ (m - 1) * PlaneWave.arcB d h t ^ j +
      ↑j * d * (Real.cos t - h) * Real.sin t * PlaneWave.disk m d h (j - 1) t)
    t
```

### 320 · `PlaneWave.disk_continuous`

```lean
@PlaneWave.disk_continuous : ∀ {m : ℕ} [NeZero m] (d h : ℝ) (j : ℕ), Continuous (PlaneWave.disk m d h j)
```

## [ArcBoundary.lean](formal/ArcBoundary.lean)

### 321 · `PlaneWave.arc_edge_continuous`

```lean
PlaneWave.arc_edge_continuous : ∀ (m : ℕ) (d h : ℝ) (j : ℕ), Continuous (PlaneWave.arcEdge m d h j)
```

### 322 · `PlaneWave.arc_edge_deriv`

```lean
@PlaneWave.arc_edge_deriv : ∀ {m : ℕ} [NeZero m] (d h t : ℝ) (j : ℕ),
  HasDerivAt (fun x => d * h * Real.sin x ^ m * (d * h * (Real.cos x - h)) ^ j)
    ((↑m + ↑j) * PlaneWave.arcEdge m d h (j + 1) t + (↑m + 2 * ↑j) * (d * h ^ 2) * PlaneWave.arcEdge m d h j t -
      ↑j * (d * h ^ 2) * (d - d * h ^ 2) * PlaneWave.arcEdge m d h (j - 1) t)
    t
```

### 323 · `PlaneWave.arc_edge_balance`

```lean
@PlaneWave.arc_edge_balance : ∀ {m : ℕ} [NeZero m] (d : ℝ) {h : ℝ},
  0 ≤ h →
    h ≤ 1 →
      ∀ (j : ℕ),
        (↑m + ↑j) * PlaneWave.rawV m d h (j + 1) + (↑m + 2 * ↑j) * (d * h ^ 2) * PlaneWave.rawV m d h j -
            ↑j * (d * h ^ 2) * (d - d * h ^ 2) * PlaneWave.rawV m d h (j - 1) =
          d * h * Real.sin (Real.arccos h) ^ m * 0 ^ j
```

### 324 · `PlaneWave.arc_edge_first`

```lean
@PlaneWave.arc_edge_first : ∀ {m : ℕ} [NeZero m] (d : ℝ) {h : ℝ},
  0 ≤ h →
    h ≤ 1 → PlaneWave.rawV m d h 1 = d * h * Real.sin (Real.arccos h) ^ m / ↑m - d * h ^ 2 * PlaneWave.rawV m d h 0
```

### 325 · `PlaneWave.arc_edge_step`

```lean
@PlaneWave.arc_edge_step : ∀ {m : ℕ} [NeZero m] (d : ℝ) {h : ℝ},
  0 ≤ h →
    h ≤ 1 →
      ∀ (j : ℕ),
        PlaneWave.rawV m d h (j + 2) =
          d * h ^ 2 *
              ((↑j + 1) * (d - d * h ^ 2) * PlaneWave.rawV m d h j -
                (↑m + 2 * (↑j + 1)) * PlaneWave.rawV m d h (j + 1)) /
            (↑m + (↑j + 1))
```

## [ArcFlux.lean](formal/ArcFlux.lean)

### 326 · `PlaneWave.arc_slice_continuous`

```lean
@PlaneWave.arc_slice_continuous : ∀ {m : ℕ} [NeZero m] (d h : ℝ) (j : ℕ), Continuous (PlaneWave.arcSlice m d h j)
```

### 327 · `PlaneWave.arc_flux`

```lean
@PlaneWave.arc_flux : ∀ {m : ℕ} [NeZero m] {d : ℝ},
  d = ↑m + 1 →
    ∀ (h t : ℝ) (j : ℕ),
      HasDerivAt (fun x => d * (Real.cos x - h) * PlaneWave.disk m d h j x)
        ((d - d * h ^ 2) * PlaneWave.arcEdge m d h j t - PlaneWave.arcEdge m d h (j + 1) t +
            ↑j * (d - d * h ^ 2) * PlaneWave.arcSlice m d h (j - 1) t -
          (d + 2 * ↑j) * PlaneWave.arcSlice m d h j t)
        t
```

### 328 · `PlaneWave.arc_balance`

```lean
@PlaneWave.arc_balance : ∀ {m : ℕ} [NeZero m] {d h : ℝ},
  d = ↑m + 1 →
    0 ≤ h →
      h ≤ 1 →
        ∀ (j : ℕ),
          (d + 2 * ↑j) * PlaneWave.rawI m d h j =
            (d - d * h ^ 2) * (PlaneWave.rawV m d h j + ↑j * PlaneWave.rawI m d h (j - 1)) -
              PlaneWave.rawV m d h (j + 1)
```

## [SineCaps.lean](formal/SineCaps.lean)

### 329 · `PlaneWave.sine_cap_integral`

```lean
@PlaneWave.sine_cap_integral : ∀ {h : ℝ},
  0 ≤ h → h ≤ 1 → ∀ (n : ℕ), ∫ (t : ℝ) in 0..Real.arccos h, Real.sin t ^ n = PlaneWave.sineCap h n
```

### 330 · `PlaneWave.arc_edge_zero`

```lean
PlaneWave.arc_edge_zero : ∀ (m : ℕ) (d : ℝ) {h : ℝ},
  0 ≤ h → h ≤ 1 → PlaneWave.rawV m d h 0 = PlaneWave.sineCap h (m - 1)
```

## [ArcChange.lean](formal/ArcChange.lean)

### 331 · `PlaneWave.even_compact`

```lean
@PlaneWave.even_compact : ∀ {f : ℝ → ℝ},
  Continuous f →
    (∀ (a : ℝ), f (-a) = f a) →
      ∀ {L : ℝ}, 0 ≤ L → (∀ (a : ℝ), L ≤ |a| → f a = 0) → ∫ (a : ℝ), f a = 2 * ∫ (a : ℝ) in 0..L, f a
```

### 332 · `PlaneWave.arc_line_continuous`

```lean
PlaneWave.arc_line_continuous : ∀ (m : ℕ) (d h : ℝ) (j : ℕ), Continuous (PlaneWave.arcLine m d h j)
```

### 333 · `PlaneWave.arc_line_zero`

```lean
@PlaneWave.arc_line_zero : ∀ {m : ℕ} [NeZero m] {d h a : ℝ},
  0 < d → 0 ≤ h → 1 - h ≤ |a| → ∀ (j : ℕ), PlaneWave.arcLine m d h j a = 0
```

### 334 · `PlaneWave.arc_line_disk`

```lean
@PlaneWave.arc_line_disk : ∀ {d h t : ℝ},
  0 < d →
    0 ≤ h →
      h ≤ 1 →
        t ∈ Set.Icc 0 (Real.arccos h) →
          ∀ (m j : ℕ), PlaneWave.arcLine m d h j (Real.cos t - h) = PlaneWave.disk m d h j t
```

### 335 · `PlaneWave.arc_change`

```lean
@PlaneWave.arc_change : ∀ {m : ℕ} [NeZero m] {d h : ℝ},
  0 < d →
    0 ≤ h →
      h ≤ 1 →
        ∀ (j : ℕ),
          ∫ (a : ℝ), PlaneWave.arcLine m d h j a =
            2 * ∫ (t : ℝ) in 0..Real.arccos h, Real.sin t * PlaneWave.disk m d h j t
```

## [ArcVolume.lean](formal/ArcVolume.lean)

### 336 · `PlaneWave.cap_volume`

```lean
@PlaneWave.cap_volume : ∀ {m : ℕ} [NeZero m] {d h : ℝ},
  d = ↑(m + 1) →
    0 ≤ h →
      h ≤ 1 →
        ∀ (j : ℕ),
          d * PlaneWave.ballVol (m + 1) * PlaneWave.capMoment (m + 1) (d * h ^ 2) j =
            2 * ↑m * PlaneWave.ballVol m * PlaneWave.rawI m d h j
```

### 337 · `PlaneWave.full_cap_volume`

```lean
PlaneWave.full_cap_volume : ∀ (m : ℕ) [NeZero m],
  ↑(m + 1) * PlaneWave.ballVol (m + 1) = 2 * ↑m * PlaneWave.ballVol m * PlaneWave.sineCap 0 (m - 1)
```

### 338 · `PlaneWave.full_cap_positive`

```lean
PlaneWave.full_cap_positive : ∀ (m : ℕ) [NeZero m], 0 < PlaneWave.sineCap 0 (m - 1)
```

### 339 · `PlaneWave.cap_as_arc`

```lean
@PlaneWave.cap_as_arc : ∀ {m : ℕ} [NeZero m] {d h : ℝ},
  d = ↑(m + 1) →
    0 ≤ h →
      h ≤ 1 →
        ∀ (j : ℕ), PlaneWave.capMoment (m + 1) (d * h ^ 2) j = PlaneWave.rawI m d h j / PlaneWave.sineCap 0 (m - 1)
```

## [CapRecurrence.lean](formal/CapRecurrence.lean)

### 340 · `PlaneWave.boundary_formula`

```lean
@PlaneWave.boundary_formula : ∀ {m : ℕ} [NeZero m] {y : ℝ},
  0 ≤ y →
    y ≤ ↑(m + 1) →
      ∀ (j : ℕ),
        PlaneWave.boundaryValue (m + 1) y j =
          PlaneWave.rawV m (↑(m + 1)) (√(y / ↑(m + 1))) j / PlaneWave.sineCap 0 (m - 1)
```

### 341 · `PlaneWave.cap_recurrence`

```lean
@PlaneWave.cap_recurrence : ∀ {m : ℕ} [NeZero m] {y : ℝ},
  0 ≤ y → y ≤ ↑(m + 1) → ∀ (j : ℕ), PlaneWave.capMoment (m + 1) y j = PlaneWave.momentValue (m + 1) y j
```

### 342 · `PlaneWave.cap_moment_value`

```lean
@PlaneWave.cap_moment_value : ∀ {y : ℝ} {d : ℕ} [inst : NeZero d],
  2 ≤ d → 0 ≤ y → y ≤ ↑d → ∀ (j : ℕ), PlaneWave.capMoment d y j = PlaneWave.momentValue d y j
```

## [PositiveSum.lean](formal/PositiveSum.lean)

### 343 · `PlaneWave.factorial_tail`

```lean
PlaneWave.factorial_tail : ∀ (k : ℕ), 76 ≤ k → 17 ^ k / ↑k.factorial < 1 / 2 ^ 34
```

### 344 · `PlaneWave.trunc_positive`

```lean
@PlaneWave.trunc_positive : ∀ {x : ℝ}, 0 ≤ x → x ≤ 17 → ∀ (n : ℕ), 37 ≤ n → 0 < PlaneWave.truncExp (2 * n + 1) x
```

### 345 · `PlaneWave.lower_positive`

```lean
@PlaneWave.lower_positive : ∀ {d : ℕ} [NeZero d], 2 ≤ d → d ≤ 41 → 0 < PlaneWave.lowerSum d (d + 35)
```

## [ScalarChecks.lean](formal/ScalarChecks.lean)

### 346 · `PlaneWave.endpoint_exact`

```lean
@PlaneWave.endpoint_exact : ∀ {d : ℕ} [inst : NeZero d],
  2 ≤ d →
    ∀ {y : ℝ},
      0 ≤ y →
        y ≤ ↑d →
          Real.exp (PlaneWave.tau d * y) *
              (PlaneWave.upperSum d y (d + 27) / (PlaneWave.radius d ^ d * PlaneWave.lowerSum d (d + 35) ^ 2)) =
            PlaneWave.endpointValue d y
```

### 347 · `PlaneWave.scalar_certificate`

```lean
@PlaneWave.scalar_certificate : ∀ {d : ℕ} [inst : NeZero d],
  2 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d → PlaneWave.finiteCertificate d
```

### 348 · `PlaneWave.lower_bounds_of_scalar_checks`

```lean
PlaneWave.lower_bounds_of_scalar_checks : PlaneWave.scalarChecks →
  PlaneWave.highChecks → PlaneWave.CountingClaim ∧ 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [CapPolynomial.lean](formal/CapPolynomial.lean)

### 349 · `PlaneWave.cap_primitive`

```lean
PlaneWave.cap_primitive : ∀ (n i : ℕ) (t : ℝ),
  HasDerivAt (fun x => Real.sin x ^ (n + 1) * (1 - Real.cos x) ^ i)
    ((↑n + 1 + 2 * ↑i) * (Real.sin t ^ n * (1 - Real.cos t) ^ i) -
      (↑n + 1 + ↑i) * (Real.sin t ^ n * (1 - Real.cos t) ^ (i + 1)))
    t
```

### 350 · `PlaneWave.cap_residual_step`

```lean
PlaneWave.cap_residual_step : ∀ (n i : ℕ) {h : ℝ},
  0 ≤ h →
    h ≤ 1 →
      (↑n + 1 + 2 * ↑i) * PlaneWave.capResidual n i h - (↑n + 1 + ↑i) * PlaneWave.capResidual n (i + 1) h =
        √(1 - h ^ 2) ^ (n + 1) * (1 - h) ^ i
```

### 351 · `PlaneWave.cap_expansion`

```lean
PlaneWave.cap_expansion : ∀ (n N : ℕ) {h : ℝ},
  0 ≤ h →
    h ≤ 1 →
      PlaneWave.sineCap h n =
        √(1 - h ^ 2) ^ (n + 1) * PlaneWave.capPoly n N h + PlaneWave.capFactor n N * PlaneWave.capResidual n N h
```

### 352 · `PlaneWave.cap_remainder_bounds`

```lean
PlaneWave.cap_remainder_bounds : ∀ (n N : ℕ) {h : ℝ},
  0 ≤ h → h ≤ 1 → 0 ≤ PlaneWave.capResidual n N h ∧ PlaneWave.capResidual n N h ≤ PlaneWave.sineCap h n
```

### 353 · `PlaneWave.cap_factor_nonneg`

```lean
PlaneWave.cap_factor_nonneg : ∀ (n k : ℕ), 0 ≤ PlaneWave.capFactor n k
```

### 354 · `PlaneWave.cap_poly_le`

```lean
PlaneWave.cap_poly_le : ∀ (n N : ℕ) {h : ℝ}, 0 ≤ h → h ≤ 1 → PlaneWave.capPoly n N h ≤ PlaneWave.capPoly n N 0
```

### 355 · `PlaneWave.cap_polynomial_bound`

```lean
PlaneWave.cap_polynomial_bound : ∀ (n N : ℕ) {h : ℝ},
  0 ≤ h →
    h ≤ 1 →
      PlaneWave.capFactor n N < 1 →
        ∃ e,
          0 ≤ e ∧
            e ≤ PlaneWave.capPoly n N 0 * PlaneWave.capFactor n N / (1 - PlaneWave.capFactor n N) ∧
              PlaneWave.sineCap h n = √(1 - h ^ 2) ^ (n + 1) * (PlaneWave.capPoly n N h + e)
```

## [CapAffine.lean](formal/CapAffine.lean)

### 356 · `PlaneWave.cap_linearity`

```lean
@PlaneWave.cap_linearity : ∀ {d : ℕ} {h p : ℝ},
  2 ≤ d →
    0 ≤ h →
      PlaneWave.sineCap h (d - 2) = √(1 - h ^ 2) ^ (d - 1) * p →
        ∀ (j : ℕ),
          PlaneWave.boundaryValue d (↑d * h ^ 2) j =
            PlaneWave.capScale d h * (PlaneWave.capLine d h true j * p + PlaneWave.capLine d h false j)
```

### 357 · `PlaneWave.volume_linearity`

```lean
@PlaneWave.volume_linearity : ∀ {d : ℕ} {h p : ℝ},
  2 ≤ d →
    0 ≤ h →
      PlaneWave.sineCap h (d - 2) = √(1 - h ^ 2) ^ (d - 1) * p →
        ∀ (j : ℕ),
          PlaneWave.momentValue d (↑d * h ^ 2) j =
            PlaneWave.capScale d h * (PlaneWave.volLine d h true j * p + PlaneWave.volLine d h false j)
```

### 358 · `PlaneWave.scalar_linearity`

```lean
@PlaneWave.scalar_linearity : ∀ {d : ℕ} {h p : ℝ},
  2 ≤ d →
    0 ≤ h →
      PlaneWave.sineCap h (d - 2) = √(1 - h ^ 2) ^ (d - 1) * p →
        PlaneWave.scalarSum d (↑d * h ^ 2) =
          PlaneWave.capScale d h * (PlaneWave.lensLine d h true * p + PlaneWave.lensLine d h false)
```

### 359 · `PlaneWave.scalar_approx`

```lean
@PlaneWave.scalar_approx : ∀ {d : ℕ} {h : ℝ},
  2 ≤ d →
    0 ≤ h →
      h ≤ 1 →
        ∀ (N : ℕ),
          PlaneWave.capFactor (d - 2) N < 1 →
            ∃ e,
              0 ≤ e ∧
                e ≤
                    PlaneWave.capPoly (d - 2) N 0 * PlaneWave.capFactor (d - 2) N /
                      (1 - PlaneWave.capFactor (d - 2) N) ∧
                  PlaneWave.scalarSum d (↑d * h ^ 2) =
                    PlaneWave.capScale d h *
                      (PlaneWave.lensLine d h true * (PlaneWave.capPoly (d - 2) N h + e) + PlaneWave.lensLine d h false)
```

## [FiniteMajorants.lean](formal/FiniteMajorants.lean)

### 360 · `PlaneWave.sqrt_top`

```lean
@PlaneWave.sqrt_top : ∀ {h : ℝ},
  0 ≤ h → h ≤ 1 → ∀ (n : ℕ), √(1 - h ^ 2) ≤ PlaneWave.sqrtTop h n ∧ PlaneWave.sqrtTop h n ≤ 1
```

### 361 · `PlaneWave.sin_top`

```lean
@PlaneWave.sin_top : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 → ∀ (m : ℕ), √(1 - h ^ 2) ^ m ≤ PlaneWave.sinTop m h
```

### 362 · `PlaneWave.wallis_floor`

```lean
PlaneWave.wallis_floor : ∀ (n : ℕ), 0 < PlaneWave.wallisFloor n ∧ PlaneWave.wallisFloor n ≤ PlaneWave.sineCap 0 n
```

### 363 · `PlaneWave.finite_floor`

```lean
PlaneWave.finite_floor : ∀ (d : ℕ) {y : ℝ}, 0 ≤ y → PlaneWave.finiteFloor d y ≤ PlaneWave.comparison d y
```

## [FiniteAnalytic.lean](formal/FiniteAnalytic.lean)

### 364 · `PlaneWave.scaled_scalar_bound`

```lean
@PlaneWave.scaled_scalar_bound : ∀ {d : ℕ} [inst : NeZero d],
  2 ≤ d →
    d ≤ 41 →
      ∀ {y : ℝ},
        0 ≤ y →
          y ≤ ↑d →
            0 ≤ PlaneWave.scalarSum d y ∧
              PlaneWave.scalarLens d y ≤
                √((1 + 2 * PlaneWave.offset d / ↑d) ^ d) / PlaneWave.lowerSum d (d + 35) ^ 2 * PlaneWave.scalarSum d y
```

### 365 · `PlaneWave.scale_bounds`

```lean
@PlaneWave.scale_bounds : ∀ {d : ℕ} {h : ℝ},
  0 ≤ h →
    h < 1 →
      0 < PlaneWave.capScale d h ∧ PlaneWave.capScale d h ≤ PlaneWave.sinTop (d - 1) h / PlaneWave.wallisFloor (d - 2)
```

### 366 · `PlaneWave.finite_polynomial_scalar`

```lean
@PlaneWave.finite_polynomial_scalar : ∀ {d : ℕ} [inst : NeZero d],
  2 ≤ d →
    d ≤ 41 →
      PlaneWave.finiteAlgebra d →
        ∀ {h : ℝ}, 0 ≤ h → h < 1 → PlaneWave.scalarLens d (↑d * h ^ 2) < PlaneWave.comparison d (↑d * h ^ 2)
```

### 367 · `PlaneWave.lens_middle`

```lean
@PlaneWave.lens_middle : ∀ {d : ℕ} [NeZero d], 2 ≤ d → d ≤ 41 → PlaneWave.finiteAlgebra d → PlaneWave.LensEstimate d
```

## [Radix.lean](formal/Radix.lean)

### 368 · `PlaneWave.Projective.D.num`

```lean
@PlaneWave.Projective.D.num : ∀ {B : ℕ} (u : ℝ) (k : ℕ), PlaneWave.Projective.D B u k k ↑k
```

### 369 · `PlaneWave.Projective.D.add`

```lean
@PlaneWave.Projective.D.add : ∀ {B : ℕ} {u a b : ℝ} {p q m n : ℕ},
  PlaneWave.Projective.D B u p m a →
    PlaneWave.Projective.D B u q n b → PlaneWave.Projective.D B u (p + q) (m + n) (a + b)
```

### 370 · `PlaneWave.Projective.D.scale`

```lean
@PlaneWave.Projective.D.scale : ∀ {B : ℕ} {u a : ℝ} {p m : ℕ},
  PlaneWave.Projective.D B u p m a → ∀ (r : ℕ), PlaneWave.Projective.D B u (p * r) (m * r) (a * ↑r)
```

### 371 · `PlaneWave.Projective.D.mul`

```lean
@PlaneWave.Projective.D.mul : ∀ {B : ℕ} {u a b : ℝ} {p q m n : ℕ},
  PlaneWave.Projective.D B u p m a →
    PlaneWave.Projective.D B u q n b → PlaneWave.Projective.D B u (p * q) (m * n) (a * b)
```

### 372 · `PlaneWave.Projective.D.eq`

```lean
@PlaneWave.Projective.D.eq : ∀ {B : ℕ} {u a b : ℝ} {p q m n : ℕ},
  PlaneWave.Projective.D B u p m a → PlaneWave.Projective.D B u q n b → m < B → n < B → p = q → a = b
```

### 373 · `PlaneWave.Projective.hc`

```lean
@PlaneWave.Projective.hc : ∀ {B : ℕ} (u : ℝ) (k : ℕ), PlaneWave.Projective.Holds B u (PlaneWave.Packed.c k) ↑k
```

### 374 · `PlaneWave.Projective.hf`

```lean
@PlaneWave.Projective.hf : ∀ {B : ℕ} (u : ℝ) (k l : ℕ),
  0 < l → PlaneWave.Projective.Holds B u (PlaneWave.Packed.frac k l) (↑k / ↑l)
```

### 375 · `PlaneWave.Projective.Holds.negate`

```lean
@PlaneWave.Projective.Holds.negate : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a → PlaneWave.Projective.Holds B u (PlaneWave.Packed.neg v) (-a)
```

### 376 · `PlaneWave.Projective.Holds.add`

```lean
@PlaneWave.Projective.Holds.add : ∀ {B : ℕ} {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a →
    PlaneWave.Projective.Holds B u w b → PlaneWave.Projective.Holds B u (v +: w) (a + b)
```

### 377 · `PlaneWave.Projective.Holds.sub`

```lean
@PlaneWave.Projective.Holds.sub : ∀ {B : ℕ} {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a →
    PlaneWave.Projective.Holds B u w b →
      PlaneWave.Projective.Holds B u ((fun a b => a +: PlaneWave.Packed.neg b) v w) (a - b)
```

### 378 · `PlaneWave.Projective.Holds.mul`

```lean
@PlaneWave.Projective.Holds.mul : ∀ {B : ℕ} {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a →
    PlaneWave.Projective.Holds B u w b → PlaneWave.Projective.Holds B u (v *: w) (a * b)
```

### 379 · `PlaneWave.Projective.Holds.pow`

```lean
@PlaneWave.Projective.Holds.pow : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a → ∀ (k : ℕ), PlaneWave.Projective.Holds B u (PlaneWave.Packed.power v k) (a ^ k)
```

### 380 · `PlaneWave.Projective.D.at_base`

```lean
@PlaneWave.Projective.D.at_base : ∀ {B : ℕ} {a : ℝ} {p m : ℕ}, PlaneWave.Projective.D B (↑B) p m a → a = ↑p
```

### 381 · `PlaneWave.Projective.Holds.at_base`

```lean
@PlaneWave.Projective.Holds.at_base : ∀ {B : ℕ} {a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B (↑B) v a → a * ↑v.d = ↑v.p - ↑v.n
```

### 382 · `PlaneWave.Projective.inverse`

```lean
@PlaneWave.Projective.inverse : ∀ {B : ℕ} {a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B (↑B) v a →
    0 < a → ∀ (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.invP v) a⁻¹
```

### 383 · `PlaneWave.Projective.below_sound`

```lean
@PlaneWave.Projective.below_sound : ∀ {B : ℕ} {a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B (↑B) v a →
    PlaneWave.Projective.Holds B (↑B) w b → PlaneWave.Projective.below v w = true → a ≤ b
```

### 384 · `PlaneWave.Projective.small_sound`

```lean
@PlaneWave.Projective.small_sound : ∀ {B : ℕ} {a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B (↑B) v a → PlaneWave.Projective.small v = true → a < 1
```

### 385 · `PlaneWave.Projective.D.pow`

```lean
@PlaneWave.Projective.D.pow : ∀ {B : ℕ} {u a : ℝ} {p m : ℕ},
  PlaneWave.Projective.D B u p m a → ∀ (k : ℕ), PlaneWave.Projective.D B u (p ^ k) (m ^ k) (a ^ k)
```

### 386 · `PlaneWave.Projective.lift_ok`

```lean
PlaneWave.Projective.lift_ok : ∀ (B n : ℕ) (u : ℝ),
  PlaneWave.Projective.Holds B u (PlaneWave.Projective.liftBy B n) ((1 + u) ^ n)
```

### 387 · `PlaneWave.Projective.coord_ok`

```lean
PlaneWave.Projective.coord_ok : ∀ (B : ℕ) {u : ℝ},
  0 ≤ u → PlaneWave.Projective.Eval B u (PlaneWave.Projective.coord B) (u / (1 + u))
```

### 388 · `PlaneWave.Projective.Holds.fix`

```lean
@PlaneWave.Projective.Holds.fix : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a → PlaneWave.Projective.Eval B u (PlaneWave.Projective.fixed v) a
```

### 389 · `PlaneWave.Projective.Eval.add`

```lean
@PlaneWave.Projective.Eval.add : ∀ {B : ℕ} {u a b : ℝ} {f g : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f a →
    PlaneWave.Projective.Eval B u g b → PlaneWave.Projective.Eval B u (PlaneWave.Projective.addF B f g) (a + b)
```

### 390 · `PlaneWave.Projective.Eval.sub`

```lean
@PlaneWave.Projective.Eval.sub : ∀ {B : ℕ} {u a b : ℝ} {f g : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f a →
    PlaneWave.Projective.Eval B u g b → PlaneWave.Projective.Eval B u (PlaneWave.Projective.subF B f g) (a - b)
```

### 391 · `PlaneWave.Projective.Eval.mul`

```lean
@PlaneWave.Projective.Eval.mul : ∀ {B : ℕ} {u a b : ℝ} {f g : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f a → PlaneWave.Projective.Eval B u g b → PlaneWave.Projective.Eval B u (f *. g) (a * b)
```

### 392 · `PlaneWave.Projective.Eval.pow`

```lean
@PlaneWave.Projective.Eval.pow : ∀ {B : ℕ} {u a : ℝ} {f : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f a → ∀ (n : ℕ), PlaneWave.Projective.Eval B u (PlaneWave.Projective.powF f n) (a ^ n)
```

### 393 · `PlaneWave.Projective.sumF_ok`

```lean
@PlaneWave.Projective.sumF_ok : ∀ {B : ℕ} {u : ℝ} {z : ℕ → PlaneWave.Projective.F} {t : ℕ → ℝ},
  (∀ (i : ℕ), PlaneWave.Projective.Eval B u (z i) (t i)) →
    ∀ (n : ℕ), PlaneWave.Projective.Eval B u (PlaneWave.Projective.totalF B z n) (∑ i ∈ Finset.range n, t i)
```

### 394 · `PlaneWave.Projective.sumP_ok`

```lean
@PlaneWave.Projective.sumP_ok : ∀ {B : ℕ} {u : ℝ} {z : ℕ → PlaneWave.Packed.P} {t : ℕ → ℝ},
  (∀ (i : ℕ), PlaneWave.Projective.Holds B u (z i) (t i)) →
    ∀ (n : ℕ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.totalP z n) (∑ i ∈ Finset.range n, t i)
```

## [Constants.lean](formal/Constants.lean)

### 395 · `PlaneWave.Projective.one`

```lean
PlaneWave.Projective.one : ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Packed.c 1) 1
```

### 396 · `PlaneWave.Projective.zero`

```lean
PlaneWave.Projective.zero : ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Packed.c 0) 0
```

### 397 · `PlaneWave.Projective.two`

```lean
PlaneWave.Projective.two : ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Packed.c 2) 2
```

### 398 · `PlaneWave.Projective.divide`

```lean
@PlaneWave.Projective.divide : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a →
    ∀ (n : ℕ), 0 < n → PlaneWave.Projective.Holds B u (v *: PlaneWave.Packed.frac 1 n) (a / ↑n)
```

### 399 · `PlaneWave.Projective.off_ok`

```lean
@PlaneWave.Projective.off_ok : ∀ {d : ℕ},
  2 ≤ d → d ≤ 41 → ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.off d) (PlaneWave.offset d)
```

### 400 · `PlaneWave.Projective.dec_ok`

```lean
@PlaneWave.Projective.dec_ok : ∀ {d : ℕ},
  2 ≤ d → ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.dec d) (PlaneWave.decay d)
```

### 401 · `PlaneWave.Projective.ta_ok`

```lean
@PlaneWave.Projective.ta_ok : ∀ {d : ℕ},
  2 ≤ d → d ≤ 41 → ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.ta d) (PlaneWave.tau d)
```

### 402 · `PlaneWave.Projective.mi_ok`

```lean
@PlaneWave.Projective.mi_ok : ∀ {d : ℕ},
  d ≤ 41 → ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.mi d) (PlaneWave.mix d)
```

### 403 · `PlaneWave.Projective.be_ok`

```lean
@PlaneWave.Projective.be_ok : ∀ {d : ℕ},
  d ≤ 41 → ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.be d) (PlaneWave.beta d)
```

### 404 · `PlaneWave.Projective.de_ok`

```lean
@PlaneWave.Projective.de_ok : ∀ {d : ℕ},
  d ≤ 41 → ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.de d) (PlaneWave.delta d)
```

### 405 · `PlaneWave.Projective.fac_eq`

```lean
PlaneWave.Projective.fac_eq : ∀ (j : ℕ), PlaneWave.Packed.fac j = j.factorial
```

### 406 · `PlaneWave.Projective.coeff_ok`

```lean
@PlaneWave.Projective.coeff_ok : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Projective.Holds B u v a →
    ∀ (j : ℕ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.coeff v j) (PlaneWave.coeffExp a j)
```

### 407 · `PlaneWave.Projective.unit_ok`

```lean
@PlaneWave.Projective.unit_ok : ∀ {d : ℕ},
  2 ≤ d →
    ∀ (B : ℕ) (u : ℝ) (j : ℕ),
      PlaneWave.Projective.Holds B u (PlaneWave.Projective.unitM d j) (PlaneWave.unitMoment d j)
```

### 408 · `PlaneWave.Projective.mass_ok`

```lean
@PlaneWave.Projective.mass_ok : ∀ {d : ℕ},
  2 ≤ d →
    d ≤ 41 →
      ∀ (B : ℕ) (u : ℝ), PlaneWave.Projective.Holds B u (PlaneWave.Projective.mass d) (PlaneWave.lowerSum d (d + 35))
```

### 409 · `PlaneWave.Projective.wall_ok`

```lean
PlaneWave.Projective.wall_ok : ∀ (B : ℕ) (u : ℝ) (n : ℕ),
  PlaneWave.Projective.Holds B u (PlaneWave.Projective.wall n) (PlaneWave.wallisFloor n)
```

### 410 · `PlaneWave.Projective.factor_ok`

```lean
PlaneWave.Projective.factor_ok : ∀ (B : ℕ) (u : ℝ) (n j : ℕ),
  PlaneWave.Projective.Holds B u (PlaneWave.Projective.factor n j) (PlaneWave.capFactor n j)
```

### 411 · `PlaneWave.Projective.tip_ok`

```lean
PlaneWave.Projective.tip_ok : ∀ (B : ℕ) (u : ℝ) (n j : ℕ),
  PlaneWave.Projective.Holds B u (PlaneWave.Projective.tip n j) (PlaneWave.capFactor n j / (↑n + 1 + 2 * ↑j))
```

### 412 · `PlaneWave.Projective.tail_ok`

```lean
PlaneWave.Projective.tail_ok : ∀ (B : ℕ) (u : ℝ) (d : ℕ),
  PlaneWave.Projective.Holds B u (PlaneWave.Projective.tailF d) (PlaneWave.capFactor (d - 2) (PlaneWave.capLength d))
```

### 413 · `PlaneWave.Projective.loss_ok`

```lean
@PlaneWave.Projective.loss_ok : ∀ {d : ℕ} (B : ℕ) (u : ℝ),
  PlaneWave.capFactor (d - 2) (PlaneWave.capLength d) < 1 →
    PlaneWave.Projective.Holds B u (PlaneWave.Projective.loss d) (PlaneWave.capLoss d)
```

### 414 · `PlaneWave.Projective.radius_ok`

```lean
@PlaneWave.Projective.radius_ok : ∀ {d : ℕ},
  2 ≤ d →
    d ≤ 41 →
      ∀ (B : ℕ) (u : ℝ),
        PlaneWave.Projective.Holds B u (PlaneWave.Projective.radiusSq d) ((1 + 2 * PlaneWave.offset d / ↑d) ^ d)
```

## [MomentsF.lean](formal/MomentsF.lean)

### 415 · `PlaneWave.Projective.y_ok`

```lean
@PlaneWave.Projective.y_ok : ∀ {B : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f h →
    ∀ (d : ℕ), PlaneWave.Projective.Eval B u (PlaneWave.Projective.yF d f) (↑d * h ^ 2)
```

### 416 · `PlaneWave.Projective.divF`

```lean
@PlaneWave.Projective.divF : ∀ {B : ℕ} {u : ℝ} {z : PlaneWave.Projective.F} {a : ℝ},
  PlaneWave.Projective.Eval B u z a →
    ∀ (n : ℕ),
      0 < n → PlaneWave.Projective.Eval B u (z *. PlaneWave.Projective.fixed (PlaneWave.Packed.frac 1 n)) (a / ↑n)
```

### 417 · `PlaneWave.Projective.edge_ok`

```lean
@PlaneWave.Projective.edge_ok : ∀ {B d : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  2 ≤ d →
    PlaneWave.Projective.Eval B u f h →
      ∀ (a : Bool) (j : ℕ),
        PlaneWave.Projective.Eval B u (PlaneWave.Projective.edge B d f a j) (PlaneWave.capLine d h a j)
```

### 418 · `PlaneWave.Projective.vol_ok`

```lean
@PlaneWave.Projective.vol_ok : ∀ {B d : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  2 ≤ d →
    PlaneWave.Projective.Eval B u f h →
      ∀ (a : Bool) (j : ℕ),
        PlaneWave.Projective.Eval B u (PlaneWave.Projective.vol B d f a j) (PlaneWave.volLine d h a j)
```

### 419 · `PlaneWave.Projective.line_ok`

```lean
@PlaneWave.Projective.line_ok : ∀ {B d : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  2 ≤ d →
    d ≤ 41 →
      PlaneWave.Projective.Eval B u f h →
        ∀ (a : Bool), PlaneWave.Projective.Eval B u (PlaneWave.Projective.line B d f a) (PlaneWave.lensLine d h a)
```

### 420 · `PlaneWave.Projective.cap_ok`

```lean
@PlaneWave.Projective.cap_ok : ∀ {B : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f h →
    ∀ (d : ℕ),
      PlaneWave.Projective.Eval B u (PlaneWave.Projective.capF B d f)
        (PlaneWave.capPoly (d - 2) (PlaneWave.capLength d) h)
```

### 421 · `PlaneWave.Projective.rt_ok`

```lean
@PlaneWave.Projective.rt_ok : ∀ {B : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f h →
    ∀ (n : ℕ), PlaneWave.Projective.Eval B u (PlaneWave.Projective.rt B f n) (PlaneWave.sqrtTop h n)
```

### 422 · `PlaneWave.Projective.sine_ok`

```lean
@PlaneWave.Projective.sine_ok : ∀ {B : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  PlaneWave.Projective.Eval B u f h →
    ∀ (m : ℕ), PlaneWave.Projective.Eval B u (PlaneWave.Projective.sine B m f) (PlaneWave.sinTop m h)
```

### 423 · `PlaneWave.Projective.trunc_ok`

```lean
@PlaneWave.Projective.trunc_ok : ∀ {B : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F} (n : ℕ),
  PlaneWave.Projective.Eval B u f h →
    PlaneWave.Projective.Eval B u (PlaneWave.Projective.trunc B n f) (PlaneWave.truncExp n h)
```

### 424 · `PlaneWave.Projective.floor_ok`

```lean
@PlaneWave.Projective.floor_ok : ∀ {B d : ℕ} {u h : ℝ} {f : PlaneWave.Projective.F},
  2 ≤ d →
    d ≤ 41 →
      PlaneWave.Projective.Eval B u f h →
        PlaneWave.Projective.Eval B u (PlaneWave.Projective.floorF B d f) (PlaneWave.finiteFloor d h)
```

## [Positive.lean](formal/Positive.lean)

### 425 · `PlaneWave.Projective.weight_ok`

```lean
@PlaneWave.Projective.weight_ok : ∀ {u : ℝ},
  0 ≤ u → ∀ (B k z : ℕ), ∃ a, 0 ≤ a ∧ PlaneWave.Projective.D B u z (PlaneWave.Projective.weight B k z) a
```

### 426 · `PlaneWave.Projective.positive_ok`

```lean
@PlaneWave.Projective.positive_ok : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P},
  0 ≤ u → PlaneWave.Projective.Holds B u v a → ∀ (k : ℕ), PlaneWave.Projective.positive B k v = true → 0 < a
```

### 427 · `PlaneWave.Projective.eval_pos`

```lean
@PlaneWave.Projective.eval_pos : ∀ {B : ℕ} {u a : ℝ} {g : PlaneWave.Projective.F},
  0 ≤ u → PlaneWave.Projective.Eval B u g a → ∀ (k : ℕ), PlaneWave.Projective.positive B k g.v = true → 0 < a
```

## [ProjectiveSound.lean](formal/ProjectiveSound.lean)

### 428 · `PlaneWave.Projective.gap_ok`

```lean
@PlaneWave.Projective.gap_ok : ∀ {d B : ℕ} {i : PlaneWave.Projective.Input},
  2 ≤ d →
    d ≤ 41 →
      0 < i.bot →
        PlaneWave.capFactor (d - 2) (PlaneWave.capLength d) < 1 →
          ∀ {f : PlaneWave.Projective.F} {u h : ℝ},
            PlaneWave.Projective.Eval B u f h →
              PlaneWave.Projective.Eval B u (PlaneWave.Projective.gap B d i.root i.ceiling f)
                (PlaneWave.polyGap d (PlaneWave.Projective.rootValue i) (PlaneWave.Projective.ceilingValue i) h)
```

### 429 · `PlaneWave.Projective.at_ok`

```lean
@PlaneWave.Projective.at_ok : ∀ {d : ℕ} {i : PlaneWave.Projective.Input},
  2 ≤ d →
    d ≤ 41 →
      0 < i.bot →
        PlaneWave.capFactor (d - 2) (PlaneWave.capLength d) < 1 →
          ∀ {f : PlaneWave.Projective.F} {u h : ℝ},
            0 ≤ u →
              PlaneWave.Projective.Eval i.radix u f h →
                PlaneWave.Projective.checkAt i d f = true →
                  PlaneWave.lensLine d h true ≤ PlaneWave.Projective.ceilingValue i ∧
                    0 < PlaneWave.polyGap d (PlaneWave.Projective.rootValue i) (PlaneWave.Projective.ceilingValue i) h
```

### 430 · `PlaneWave.Projective.sound`

```lean
@PlaneWave.Projective.sound : ∀ {d : ℕ} {i : PlaneWave.Projective.Input},
  2 ≤ d → d ≤ 41 → PlaneWave.Projective.check d i = true → PlaneWave.finiteAlgebra d
```

## [Dim02.lean](formal/Dim02.lean)

### 431 · `PlaneWave.Projective.pass02`

```lean
PlaneWave.Projective.pass02 : PlaneWave.Projective.check 2
    { bits := 7168, depth := 8, top := 13710000000000001, bot := 10000000000000000, mag := 8 } =
  true
```

## [Planar.lean](formal/Planar.lean)

### 432 · `PlaneWave.planar_lens`

```lean
PlaneWave.planar_lens : PlaneWave.LensEstimate 2
```

### 433 · `PlaneWave.planar_count`

```lean
PlaneWave.planar_count : ∀ (Ω : Set (PlaneWave.E 2)),
  PlaneWave.Admissible Ω → ∀ (R : ℝ), 0 < R → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ 2) < ↑(PlaneWave.neumannCount Ω R)
```

### 434 · `PlaneWave.pointwise_trace`

```lean
@PlaneWave.pointwise_trace : ∀ {d : ℕ},
  2 ≤ d →
    PlaneWave.LensEstimate d → ∀ {Ω : Set (PlaneWave.E d)}, PlaneWave.Admissible Ω → 3617 / 5000 < PlaneWave.bestRatio Ω
```

### 435 · `PlaneWave.planar_trace`

```lean
PlaneWave.planar_trace : ∀ (Ω : Set (PlaneWave.E 2)), PlaneWave.Admissible Ω → 3617 / 5000 < PlaneWave.bestRatio Ω
```

### 436 · `PlaneWave.lower_bounds_above_two`

```lean
PlaneWave.lower_bounds_above_two : (∀ (d : ℕ), 3 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.highChecks → PlaneWave.CountingClaim ∧ 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [RadialFlux.lean](formal/RadialFlux.lean)

### 437 · `PlaneWave.radial_depth_nonneg`

```lean
PlaneWave.radial_depth_nonneg : ∀ (d : ℕ) {r : ℝ}, r ∈ Set.Icc 0 1 → 0 ≤ PlaneWave.radialDepth d r
```

### 438 · `PlaneWave.radial_depth_deriv`

```lean
PlaneWave.radial_depth_deriv : ∀ (d : ℕ) (r : ℝ), HasDerivAt (PlaneWave.radialDepth d) (-↑d * r) r
```

### 439 · `PlaneWave.mass_term_integrable`

```lean
PlaneWave.mass_term_integrable : ∀ (d : ℕ) (c : ℝ) (j : ℕ),
  IntervalIntegrable (PlaneWave.massTerm d c j) MeasureTheory.volume 0 1
```

### 440 · `PlaneWave.moment_flux`

```lean
@PlaneWave.moment_flux : ∀ {d : ℕ} [NeZero d] (c : ℝ) (j : ℕ),
  (1 + c + 2 * ↑j * (1 / ↑d)) * PlaneWave.massMoment d c j =
    0 ^ j + ↑j * PlaneWave.massMoment d c (j - 1) + 2 * c * (1 / ↑d) * PlaneWave.massMoment d c (j + 1)
```

## [RadialMajorant.lean](formal/RadialMajorant.lean)

### 441 · `PlaneWave.weighted_integrable`

```lean
PlaneWave.weighted_integrable : ∀ (d : ℕ) (s c : ℝ),
  IntervalIntegrable (PlaneWave.weightedTerm d s c) MeasureTheory.volume 0 1
```

### 442 · `PlaneWave.weighted_split`

```lean
PlaneWave.weighted_split : ∀ (d : ℕ) (s c : ℝ),
  PlaneWave.weightedMoment d s c = s * PlaneWave.massMoment d c 0 + PlaneWave.massMoment d c 1
```

### 443 · `PlaneWave.weighted_upper`

```lean
@PlaneWave.weighted_upper : ∀ {d : ℕ},
  3 ≤ d → ∀ {s c p : ℝ}, 0 ≤ s → 0 < p → p = 1 + c - 2 * (1 / ↑d) → PlaneWave.weightedMoment d s c ≤ (s * p + 1) / p ^ 2
```

## [HighMass.lean](formal/HighMass.lean)

### 444 · `PlaneWave.slow_moment`

```lean
PlaneWave.slow_moment : ∀ (d : ℕ) [NeZero d] {s : ℝ},
  0 ≤ s → (s * Mass.D (1 / ↑d) + Mass.B (1 / ↑d)) / Mass.H (1 / ↑d) ≤ PlaneWave.weightedMoment d s (93 / 100)
```

### 445 · `PlaneWave.constant_moment`

```lean
PlaneWave.constant_moment : ∀ (d : ℕ) [NeZero d] (s : ℝ), PlaneWave.weightedMoment d s 0 = s + 1 / (1 + 2 * (1 / ↑d))
```

### 446 · `PlaneWave.high_mass_identity`

```lean
@PlaneWave.high_mass_identity : ∀ {d : ℕ} [NeZero d],
  42 ≤ d →
    PlaneWave.unitMass d / PlaneWave.ballVol d =
      PlaneWave.weightedMoment d (PlaneWave.offset d) (93 / 100) -
          PlaneWave.weightedMoment d (PlaneWave.offset d) (1418 / 100) +
        28 / 1000 *
          (PlaneWave.weightedMoment d (PlaneWave.offset d) 0 -
            PlaneWave.weightedMoment d (PlaneWave.offset d) (1325 / 100))
```

### 447 · `PlaneWave.band_parameters`

```lean
@PlaneWave.band_parameters : ∀ {d : ℕ},
  42 ≤ d → 23304 / 100000 ≤ PlaneWave.offset d ∧ PlaneWave.offset d ≤ 23493 / 100000 ∧ 1 / ↑d ≤ 1 / 40
```

### 448 · `PlaneWave.high_mass`

```lean
@PlaneWave.high_mass : ∀ {d : ℕ} [NeZero d],
  42 ≤ d →
    0 < (1 + 308 / 1000 * (1 / ↑d)) * Mass.M (PlaneWave.offset d) ∧
      (1 + 308 / 1000 * (1 / ↑d)) * Mass.M (PlaneWave.offset d) ≤ PlaneWave.unitMass d / PlaneWave.ballVol d
```

## [WallisBound.lean](formal/WallisBound.lean)

### 449 · `PlaneWave.wallis_step`

```lean
PlaneWave.wallis_step : ∀ (n : ℕ), PlaneWave.sineCap 0 (n + 2) = (↑n + 1) * PlaneWave.sineCap 0 n / (↑n + 2)
```

### 450 · `PlaneWave.wallis_pair`

```lean
PlaneWave.wallis_pair : ∀ (n : ℕ), (↑n + 1) * PlaneWave.sineCap 0 n * PlaneWave.sineCap 0 (n + 1) = Real.pi / 2
```

### 451 · `PlaneWave.wallis_mono`

```lean
PlaneWave.wallis_mono : ∀ (n : ℕ), PlaneWave.sineCap 0 (n + 1) ≤ PlaneWave.sineCap 0 n
```

### 452 · `PlaneWave.wallis_correction`

```lean
@PlaneWave.wallis_correction : ∀ {x : ℝ},
  0 < x → (x + 1) ^ 2 * PlaneWave.wallisFactor (x + 2) ^ 2 ≤ x * (x + 2) * PlaneWave.wallisFactor x ^ 2
```

### 453 · `PlaneWave.wallis_down`

```lean
@PlaneWave.wallis_down : ∀ {n : ℕ}, 0 < n → PlaneWave.wallisLower (n + 2) ≤ PlaneWave.wallisLower n
```

### 454 · `PlaneWave.wallis_lower`

```lean
@PlaneWave.wallis_lower : ∀ {d : ℕ}, 0 < d → Real.pi / 2 ≤ PlaneWave.wallisLower d
```

## [BallRatio.lean](formal/BallRatio.lean)

### 455 · `PlaneWave.ball_recursion`

```lean
@PlaneWave.ball_recursion : ∀ {d : ℕ},
  2 ≤ d → PlaneWave.ballVol d = 2 * PlaneWave.ballVol (d - 1) * PlaneWave.sineCap 0 d
```

### 456 · `PlaneWave.cap_ratio_bound`

```lean
@PlaneWave.cap_ratio_bound : ∀ {d : ℕ} [NeZero d],
  2 ≤ d → PlaneWave.capRatio d ≤ √(2 / Real.pi) * PlaneWave.wallisFactor ↑d
```

## [HighLogs.lean](formal/HighLogs.lean)

### 457 · `PlaneWave.flux_nonnegative`

```lean
@PlaneWave.flux_nonnegative : ∀ {f g : ℝ → ℝ} {x : ℝ},
  0 ≤ x → (∀ t ∈ Set.Icc 0 x, HasDerivAt f (g t) t) → (∀ t ∈ Set.Icc 0 x, 0 ≤ g t) → f 0 ≤ f x
```

### 458 · `PlaneWave.log_pos_cubic`

```lean
@PlaneWave.log_pos_cubic : ∀ {x : ℝ}, 0 ≤ x → Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3
```

### 459 · `PlaneWave.log_neg_quartic`

```lean
@PlaneWave.log_neg_quartic : ∀ {x : ℝ}, 0 ≤ x → x < 1 → Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 - x ^ 4 / 4
```

### 460 · `PlaneWave.density_peak`

```lean
@PlaneWave.density_peak : ∀ {z : ℝ}, 0 < z → z ≤ 1 / 40 → Bands.F z 3 ≤ 9 / 4 * z + 12 / 5 * z ^ 2
```

## [LogBudget.lean](formal/LogBudget.lean)

### 461 · `PlaneWave.reserve_positive`

```lean
@PlaneWave.reserve_positive : ∀ {z : ℝ}, 0 < z → z ≤ 1 / 40 → 0 < PlaneWave.bandReserve z
```

### 462 · `PlaneWave.log_budget`

```lean
@PlaneWave.log_budget : ∀ {s z : ℝ},
  0 < z →
    z ≤ 1 / 40 →
      23304 / 100000 ≤ s →
        s ≤ 1 / 4 →
          Real.log (1 + 2 * s * z) / (2 * z) - s + Real.log (1 - z) + Real.log (1 + z / 4 + z ^ 2 / 16) + Bands.F z 3 -
              2 * Real.log (1 + 308 / 1000 * z) ≤
            831 / 1000 * z + 212 / 100 * z ^ 2
```

### 463 · `PlaneWave.band_factor`

```lean
@PlaneWave.band_factor : ∀ {d : ℕ} [NeZero d] {s z : ℝ},
  z = 1 / ↑d →
    s = PlaneWave.offset d →
      z ≤ 1 / 40 →
        23304 / 100000 ≤ s →
          s ≤ 1 / 4 →
            (1 - z) * PlaneWave.wallisFactor ↑d * Real.exp (Bands.F z 3) * PlaneWave.bandReserve z ≤
              Real.exp s * PlaneWave.radius d ^ d * (1 + 308 / 1000 * z) ^ 2
```

## [Density.lean](formal/Density.lean)

### 464 · `PlaneWave.section_density_bound`

```lean
@PlaneWave.section_density_bound : ∀ {d : ℕ},
  42 ≤ d →
    ∀ (q : ℝ),
      PlaneWave.sectionDensity d q ≤
        Real.exp (Bands.F (1 / ↑d) 3) * Real.exp (-(q / 2)) * Real.exp (-PlaneWave.densityLoss (1 / ↑d) q)
```

### 465 · `PlaneWave.density_polynomial`

```lean
@PlaneWave.density_polynomial : ∀ {z q : ℝ},
  0 ≤ z → 0 ≤ q → Real.exp (-PlaneWave.densityLoss z q) ≤ min 1 (PlaneWave.densityPoly z q)
```

### 466 · `PlaneWave.density_expansion`

```lean
PlaneWave.density_expansion : ∀ (z q : ℝ),
  have D := q - 3;
  PlaneWave.densityPoly z q =
    1 - D ^ 2 / 4 * z + (D ^ 4 / 32 - 3 * D ^ 2 / 4 - D ^ 3 / 6) * z ^ 2 + (3 * D ^ 4 / 16 + D ^ 5 / 24) * z ^ 3 +
      (9 * D ^ 4 / 32 + D ^ 5 / 8 + D ^ 6 / 72) * z ^ 4
```

## [HighSection.lean](formal/HighSection.lean)

### 467 · `PlaneWave.section_factor_nonneg`

```lean
@PlaneWave.section_factor_nonneg : ∀ {d : ℕ}, 42 ≤ d → 0 ≤ PlaneWave.sectionFactor d
```

### 468 · `PlaneWave.section_normalized`

```lean
@PlaneWave.section_normalized : ∀ {d : ℕ},
  42 ≤ d →
    PlaneWave.bandReserve (1 / ↑d) * PlaneWave.sectionFactor d * Real.exp (Bands.F (1 / ↑d) 3) ≤
      PlaneWave.gaussianFactor (PlaneWave.offset d)
```

### 469 · `PlaneWave.section_estimate`

```lean
@PlaneWave.section_estimate : ∀ {d : ℕ},
  42 ≤ d →
    ∀ {q : ℝ},
      0 ≤ q →
        PlaneWave.bandReserve (1 / ↑d) * PlaneWave.sectionFactor d * PlaneWave.sectionDensity d q ≤
          PlaneWave.gaussianFactor (PlaneWave.offset d) * Real.exp (-(q / 2)) * min 1 (PlaneWave.densityPoly (1 / ↑d) q)
```

## [SectionChange.lean](formal/SectionChange.lean)

### 470 · `PlaneWave.section_change`

```lean
@PlaneWave.section_change : ∀ {d : ℕ},
  42 ≤ d →
    ∀ (u v : ℝ),
      PlaneWave.sectionLine d u v =
        ↑d *
          ∫ (r : ℝ) in Set.Ioi 0, r ^ (d - 2) * PlaneWave.sectionWeight d u v ((↑d - (u + v) ^ 2) / 2 - ↑d / 2 * r ^ 2)
```

## [HighPolar.lean](formal/HighPolar.lean)

### 471 · `PlaneWave.section_kernel`

```lean
@PlaneWave.section_kernel : ∀ {d : ℕ} [NeZero d] {y : ℝ},
  0 ≤ y →
    ∀ (a r : ℝ),
      PlaneWave.sectionWeight d (√y) (√↑d * a) ((↑d - (√y + √↑d * a) ^ 2) / 2 - ↑d / 2 * r ^ 2) =
        PlaneWave.axialKernel d y a (a ^ 2 + r ^ 2)
```

### 472 · `PlaneWave.section_integral`

```lean
@PlaneWave.section_integral : ∀ {m : ℕ},
  42 ≤ m + 1 →
    ∀ {y : ℝ},
      0 ≤ y →
        PlaneWave.axialIntegral m (PlaneWave.axialKernel (m + 1) y) =
          2 * (↑m * PlaneWave.ballVol m / ↑(m + 1)) * (√↑(m + 1))⁻¹ *
            ∫ (v : ℝ) in Set.Ioi 0, PlaneWave.sectionLine (m + 1) (√y) v
```

### 473 · `PlaneWave.high_polar`

```lean
@PlaneWave.high_polar : ∀ {d : ℕ} [inst : NeZero d],
  42 ≤ d →
    ∀ {y : ℝ},
      0 ≤ y →
        PlaneWave.scalarLens d y = PlaneWave.sectionFactor d * ∫ (v : ℝ) in Set.Ioi 0, PlaneWave.sectionLine d (√y) v
```

## [Quadrant.lean](formal/Quadrant.lean)

### 474 · `PlaneWave.poly_const`

```lean
PlaneWave.poly_const : ∀ (a : ℝ), PlaneWave.PolyVT fun x => a
```

### 475 · `PlaneWave.poly_first`

```lean
PlaneWave.poly_first : PlaneWave.PolyVT fun x => x.1
```

### 476 · `PlaneWave.poly_second`

```lean
PlaneWave.poly_second : PlaneWave.PolyVT fun x => x.2
```

### 477 · `PlaneWave.PolyVT.add`

```lean
@PlaneWave.PolyVT.add : ∀ {f g : ℝ × ℝ → ℝ},
  PlaneWave.PolyVT f → PlaneWave.PolyVT g → PlaneWave.PolyVT fun x => f x + g x
```

### 478 · `PlaneWave.PolyVT.mul`

```lean
@PlaneWave.PolyVT.mul : ∀ {f g : ℝ × ℝ → ℝ},
  PlaneWave.PolyVT f → PlaneWave.PolyVT g → PlaneWave.PolyVT fun x => f x * g x
```

### 479 · `PlaneWave.PolyVT.pow`

```lean
@PlaneWave.PolyVT.pow : ∀ {f : ℝ × ℝ → ℝ}, PlaneWave.PolyVT f → ∀ (n : ℕ), PlaneWave.PolyVT fun x => f x ^ n
```

### 480 · `PlaneWave.poly_integrable`

```lean
@PlaneWave.poly_integrable : ∀ {f w : ℝ × ℝ → ℝ},
  PlaneWave.PolyVT f →
    Continuous w →
      (∀ (v t : ℝ), 0 < v → 0 < t → |w (v, t)| ≤ 2 * (Real.exp (-(1 / 2) * v ^ 2) * Real.exp (-t))) →
        MeasureTheory.Integrable (fun x => f x * w x) PlaneWave.quadrant
```

## [GaussMoments.lean](formal/GaussMoments.lean)

### 481 · `PlaneWave.window_high`

```lean
@PlaneWave.window_high : ∀ {d : ℕ}, 42 ≤ d → ∀ {t : ℝ}, 0 < t → PlaneWave.window d t = PlaneWave.bandWeight t
```

### 482 · `PlaneWave.band_weight_bound`

```lean
@PlaneWave.band_weight_bound : ∀ {t : ℝ}, 0 < t → 0 ≤ PlaneWave.bandWeight t ∧ PlaneWave.bandWeight t ≤ 11 / 10
```

### 483 · `PlaneWave.gaussian_poly`

```lean
@PlaneWave.gaussian_poly : ∀ {u : ℝ},
  0 ≤ u →
    ∀ {f : ℝ × ℝ → ℝ},
      PlaneWave.PolyVT f → MeasureTheory.Integrable (fun x => f x * PlaneWave.gaussianWeight u x) PlaneWave.quadrant
```

### 484 · `PlaneWave.section_polynomial`

```lean
PlaneWave.section_polynomial : ∀ (u : ℝ), PlaneWave.PolyVT fun x => PlaneWave.sectionQ u x.1 x.2 - 3
```

### 485 · `PlaneWave.amplitude_polynomial`

```lean
PlaneWave.amplitude_polynomial : ∀ (s u : ℝ), PlaneWave.PolyVT fun x => s + u ^ 2 + x.2 + u * x.1
```

### 486 · `PlaneWave.gaussian_integrable`

```lean
PlaneWave.gaussian_integrable : ∀ (s : ℝ) {u : ℝ},
  0 ≤ u → ∀ (j : ℕ), MeasureTheory.Integrable (PlaneWave.gaussianTerm s u j) PlaneWave.quadrant
```

## [QuarticMoment.lean](formal/QuarticMoment.lean)

### 487 · `PlaneWave.quartic_sum`

```lean
PlaneWave.quartic_sum : ∀ (W : ℕ → ℝ) (z : ℝ),
  ∑ j ∈ Finset.range 7, PlaneWave.momentCoef z j * W j = PlaneWave.bandQuartic W z
```

### 488 · `PlaneWave.quartic_integral`

```lean
PlaneWave.quartic_integral : ∀ (s z : ℝ) {u : ℝ},
  0 ≤ u →
    have f := fun x => PlaneWave.gaussianTerm s u 0 x * PlaneWave.densityPoly z (PlaneWave.sectionQ u x.1 x.2);
    MeasureTheory.Integrable f PlaneWave.quadrant ∧
      ∫ (x : ℝ × ℝ), f x ∂PlaneWave.quadrant = PlaneWave.bandQuartic (PlaneWave.gaussianMoment s u) z
```

## [HighIntegral.lean](formal/HighIntegral.lean)

### 489 · `PlaneWave.section_weight_nonnegative`

```lean
PlaneWave.section_weight_nonnegative : ∀ (d : ℕ) (u v t : ℝ),
  0 ≤ PlaneWave.sectionWeight d u v t * PlaneWave.sectionDensity d (PlaneWave.sectionQ u v t)
```

### 490 · `PlaneWave.section_dominated`

```lean
@PlaneWave.section_dominated : ∀ {d : ℕ},
  42 ≤ d →
    ∀ {u v t : ℝ},
      0 ≤ u →
        0 < v →
          0 < t →
            ∀ {k : ℝ},
              min 1 (PlaneWave.densityPoly (1 / ↑d) (PlaneWave.sectionQ u v t)) ≤ k →
                PlaneWave.bandReserve (1 / ↑d) * PlaneWave.sectionFactor d *
                    (PlaneWave.sectionWeight d u v t * PlaneWave.sectionDensity d (PlaneWave.sectionQ u v t)) ≤
                  PlaneWave.gaussianFactor (PlaneWave.offset d) * Real.exp (-(u ^ 2 / 2)) *
                    (PlaneWave.gaussianTerm (PlaneWave.offset d) u 0 (v, t) * k)
```

### 491 · `PlaneWave.gaussian_comparison`

```lean
@PlaneWave.gaussian_comparison : ∀ {d : ℕ} [inst : NeZero d],
  42 ≤ d →
    ∀ {y : ℝ},
      0 ≤ y →
        ∀ (K : ℝ → ℝ),
          (∀ (q : ℝ), min 1 (PlaneWave.densityPoly (1 / ↑d) q) ≤ K q) →
            MeasureTheory.Integrable
                (fun x => PlaneWave.gaussianTerm (PlaneWave.offset d) (√y) 0 x * K (PlaneWave.sectionQ (√y) x.1 x.2))
                PlaneWave.quadrant →
              PlaneWave.bandReserve (1 / ↑d) * PlaneWave.scalarLens d y ≤
                PlaneWave.gaussianFactor (PlaneWave.offset d) * Real.exp (-(y / 2)) *
                  ∫ (x : ℝ × ℝ),
                    PlaneWave.gaussianTerm (PlaneWave.offset d) (√y) 0 x *
                      K (PlaneWave.sectionQ (√y) x.1 x.2) ∂PlaneWave.quadrant
```

## [BandReduction.lean](formal/BandReduction.lean)

### 492 · `PlaneWave.band_minimum`

```lean
@PlaneWave.band_minimum : ∀ {d : ℕ} [inst : NeZero d],
  42 ≤ d →
    ∀ {y : ℝ},
      0 ≤ y →
        PlaneWave.bandReserve (1 / ↑d) * PlaneWave.scalarLens d y ≤
          PlaneWave.gaussianFactor (PlaneWave.offset d) * Real.exp (-(y / 2)) *
            PlaneWave.bandMinimum (PlaneWave.offset d) (√y) (1 / ↑d)
```

### 493 · `PlaneWave.band_at_dimension`

```lean
@PlaneWave.band_at_dimension : ∀ {d : ℕ},
  PlaneWave.fourBands → 42 ≤ d → ∀ {u : ℝ}, 0 ≤ u → u ≤ 7 → PlaneWave.quarticTest (PlaneWave.offset d) u (1 / ↑d)
```

### 494 · `PlaneWave.high_of_bands`

```lean
PlaneWave.high_of_bands : PlaneWave.fourBands → PlaneWave.highChecks
```

### 495 · `PlaneWave.lower_bounds_of_certificates`

```lean
PlaneWave.lower_bounds_of_certificates : (∀ (d : ℕ), 3 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.fourBands → PlaneWave.CountingClaim ∧ 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [GaussTail.lean](formal/GaussTail.lean)

### 496 · `PlaneWave.tail_integrable`

```lean
PlaneWave.tail_integrable : ∀ (k : ℕ) {x : ℝ},
  0 ≤ x → MeasureTheory.IntegrableOn (PlaneWave.tailTerm k x) (Set.Ioi 0) MeasureTheory.volume
```

### 497 · `PlaneWave.tail_decreasing`

```lean
PlaneWave.tail_decreasing : ∀ (k : ℕ), AntitoneOn (PlaneWave.tailMoment k) (Set.Ici 0)
```

### 498 · `PlaneWave.tail_zero`

```lean
PlaneWave.tail_zero : ∀ (x : ℝ),
  PlaneWave.tailMoment 0 x = √(Real.pi / 2) * Real.exp (x ^ 2 / 2) * PlaneWave.complementaryError (x / √2)
```

### 499 · `PlaneWave.tail_recurrence`

```lean
PlaneWave.tail_recurrence : ∀ (k : ℕ) {x : ℝ},
  0 ≤ x → PlaneWave.tailMoment (k + 1) x = 0 ^ k + ↑k * PlaneWave.tailMoment (k - 1) x - x * PlaneWave.tailMoment k x
```

## [Separated.lean](formal/Separated.lean)

### 500 · `PlaneWave.rate_nonnegative`

```lean
PlaneWave.rate_nonnegative : ∀ (i : Fin 4), 0 ≤ PlaneWave.rate4 i
```

### 501 · `PlaneWave.weight_four`

```lean
PlaneWave.weight_four : ∀ (t : ℝ), PlaneWave.bandWeight t = ∑ i, PlaneWave.gain4 i * Real.exp (-PlaneWave.rate4 i * t)
```

### 502 · `PlaneWave.tail_value`

```lean
@PlaneWave.tail_value : ∀ {x : ℝ}, 0 ≤ x → ∀ (k : ℕ), PlaneWave.tailMoment k x = PlaneWave.tailValue x k
```

### 503 · `PlaneWave.gamma_term`

```lean
@PlaneWave.gamma_term : ∀ {r : ℝ},
  0 < r →
    ∀ (j : ℕ),
      MeasureTheory.IntegrableOn (PlaneWave.gammaTerm j r) (Set.Ioi 0) MeasureTheory.volume ∧
        ∫ (t : ℝ) in Set.Ioi 0, PlaneWave.gammaTerm j r t = ↑j.factorial / r ^ (j + 1)
```

## [Monomial.lean](formal/Monomial.lean)

### 504 · `PlaneWave.monomial_value`

```lean
@PlaneWave.monomial_value : ∀ {u : ℝ},
  0 ≤ u → ∀ (k l : ℕ), PlaneWave.mixedIntegral u (fun x => 1) k l = PlaneWave.monomialValue u k l
```

## [MomentShift.lean](formal/MomentShift.lean)

### 505 · `PlaneWave.shift_integral`

```lean
@PlaneWave.shift_integral : ∀ {u : ℝ},
  0 ≤ u →
    ∀ {F : ℝ × ℝ → ℝ},
      PlaneWave.PolyVT F →
        ∀ (a b c e : ℝ),
          (PlaneWave.mixedIntegral u fun x => (a + b * x.1 + c * x.1 ^ 2 + e * x.2) * F x) =
            PlaneWave.shiftMoment a b c e (PlaneWave.mixedIntegral u F)
```

### 506 · `PlaneWave.depth_integral`

```lean
@PlaneWave.depth_integral : ∀ {u : ℝ},
  0 ≤ u →
    ∀ (j : ℕ), (PlaneWave.mixedIntegral u fun x => (PlaneWave.sectionQ u x.1 x.2 - 3) ^ j) = PlaneWave.depthTable u j
```

### 507 · `PlaneWave.gaussian_value`

```lean
PlaneWave.gaussian_value : ∀ (s : ℝ) {u : ℝ}, 0 ≤ u → PlaneWave.gaussianMoment s u = PlaneWave.gaussianValue s u
```

## [ScalarBands.lean](formal/ScalarBands.lean)

### 508 · `PlaneWave.scalar_band_iff`

```lean
PlaneWave.scalar_band_iff : ∀ (l r s : ℝ), PlaneWave.scalarBand l r s ↔ PlaneWave.bandCheck l r s
```

### 509 · `PlaneWave.lower_bounds_of_scalar_bands`

```lean
PlaneWave.lower_bounds_of_scalar_bands : (∀ (d : ℕ), 3 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.scalarBands → PlaneWave.CountingClaim ∧ 3617 / 5000 ≤ PlaneWave.traceConstant
```

## [RadialForm.lean](formal/RadialForm.lean)

### 510 · `Upper.floor_pos`

```lean
Upper.floor_pos : ∀ (s : ℝ), 0 < Upper.floorS s
```

### 511 · `Upper.window_ae`

```lean
Upper.window_ae : ∀ᵐ (z : ℝ × ℝ) ∂Upper.μ₂, z ∈ Upper.window ×ˢ Upper.window
```

### 512 · `Upper.bounded_factor`

```lean
@Upper.bounded_factor : ∀ {k f : ℝ → ℝ},
  Continuous k → MeasureTheory.Integrable f Upper.μ₁ → MeasureTheory.Integrable (fun x => k x * f x) Upper.μ₁
```

### 513 · `Upper.kernel_integrable`

```lean
@Upper.kernel_integrable : ∀ {k : Upper.Pair → ℝ}, Continuous k → MeasureTheory.Integrable k Upper.μ₂
```

### 514 · `Upper.form_integrable`

```lean
@Upper.form_integrable : ∀ {k : Upper.Pair → ℝ} {f g : ℝ → ℝ},
  Continuous k →
    MeasureTheory.Integrable f Upper.μ₁ →
      MeasureTheory.Integrable g Upper.μ₁ → MeasureTheory.Integrable (fun z => k z * (f z.1 * g z.2)) Upper.μ₂
```

### 515 · `Upper.form_symm`

```lean
@Upper.form_symm : ∀ {k : Upper.Pair → ℝ},
  (∀ (z : Upper.Pair), k (Prod.swap z) = k z) → ∀ (f g : ℝ → ℝ), Upper.form k f g = Upper.form k g f
```

### 516 · `Upper.form_rank`

```lean
@Upper.form_rank : ∀ {k : ℝ → ℝ} (f : ℝ → ℝ),
  Upper.form (fun z => k z.1 * k z.2) f f = (∫ (x : ℝ), k x * f x ∂Upper.μ₁) ^ 2
```

### 517 · `Upper.form_add`

```lean
@Upper.form_add : ∀ {k l : Upper.Pair → ℝ} {f : ℝ → ℝ},
  Continuous k →
    Continuous l → MeasureTheory.Integrable f Upper.μ₁ → Upper.form (k + l) f f = Upper.form k f f + Upper.form l f f
```

### 518 · `Upper.form_scale`

```lean
Upper.form_scale : ∀ (k : Upper.Pair → ℝ) (f : ℝ → ℝ) (a : ℝ), Upper.form (fun z => a * k z) f f = a * Upper.form k f f
```

## [PositiveGaussian.lean](formal/PositiveGaussian.lean)

### 519 · `Upper.positive_exponential`

```lean
@Upper.positive_exponential : ∀ {a : ℝ},
  0 ≤ a → ∀ {f : ℝ → ℝ}, MeasureTheory.Integrable f Upper.μ₁ → 0 ≤ Upper.form (fun z => Real.exp (a * (z.1 * z.2))) f f
```

### 520 · `Upper.good_cont`

```lean
Upper.good_cont : ∀ (y : ℝ), Continuous (Upper.good y)
```

### 521 · `Upper.rem_cont`

```lean
Upper.rem_cont : ∀ (y : ℝ), Continuous (Upper.remK y)
```

### 522 · `Upper.good_pos`

```lean
@Upper.good_pos : ∀ {y : ℝ},
  0 < y → ∀ {f : ℝ → ℝ}, MeasureTheory.Integrable f Upper.μ₁ → 0 ≤ Upper.form (Upper.good y) f f
```

## [HalfGaussian.lean](formal/HalfGaussian.lean)

### 523 · `Upper.half_integral`

```lean
@Upper.half_integral : ∀ {y : ℝ}, 0 < y → ∫ (v : ℝ), Upper.halfSq y v = 2 * y * (√Real.pi * √y)
```

### 524 · `Upper.half_shift`

```lean
@Upper.half_shift : ∀ {y : ℝ}, 0 < y → ∀ (t : ℝ), ∫ (s : ℝ), Upper.halfSq y (s - t) ∂Upper.μ₁ ≤ 2 * y * (√Real.pi * √y)
```

### 525 · `Upper.floor_integral`

```lean
Upper.floor_integral : ∫ (t : ℝ), 1 / Upper.floorS t ^ 2 ∂Upper.μ₁ ≤ 2 / (3 / 20)
```

## [Remainder.lean](formal/Remainder.lean)

### 526 · `Upper.triangle_cont`

```lean
Upper.triangle_cont : ∀ (y : ℝ), Continuous (Upper.triangle y)
```

### 527 · `Upper.tri_bound`

```lean
@Upper.tri_bound : ∀ {y : ℝ},
  0 < y → ∫ (z : ℝ × ℝ), Upper.triangle y z ∂Upper.μ₂ ≤ 2 * y * (√Real.pi * √y) * (2 / (3 / 20))
```

### 528 · `Upper.tri_point`

```lean
@Upper.tri_point : ∀ {y : ℝ},
  0 < y →
    ∀ {s t : ℝ}, 0 ≤ t → t ≤ s → Upper.remK y (s, t) ^ 2 ≤ Real.exp (-y) / (128 * Real.pi * y) * Upper.triangle y (s, t)
```

### 529 · `Upper.rem_sym`

```lean
Upper.rem_sym : ∀ (y s t : ℝ), Upper.remK y (s, t) = Upper.remK y (t, s)
```

### 530 · `Upper.tri_sum`

```lean
@Upper.tri_sum : ∀ {y : ℝ},
  0 < y →
    ∀ (s t : ℝ),
      0 ≤ s →
        0 ≤ t →
          Upper.remK y (s, t) ^ 2 ≤
            Real.exp (-y) / (128 * Real.pi * y) * (Upper.triangle y (s, t) + Upper.triangle y (t, s))
```

### 531 · `Upper.hs_num`

```lean
@Upper.hs_num : ∀ {y : ℝ},
  0 < y →
    Real.exp (-y) / (128 * Real.pi * y) *
        (2 * y * (√Real.pi * √y) * (2 / (3 / 20)) + 2 * y * (√Real.pi * √y) * (2 / (3 / 20))) =
      √y * Real.exp (-y) / (16 * √Real.pi * (3 / 20))
```

### 532 · `Upper.rem_hs`

```lean
@Upper.rem_hs : ∀ {y : ℝ},
  0 < y → ∫ (z : ℝ × ℝ), Upper.remK y z ^ 2 ∂Upper.μ₂ ≤ √y * Real.exp (-y) / (16 * √Real.pi * (3 / 20))
```

## [Schwarz.lean](formal/Schwarz.lean)

### 533 · `Upper.form_lower`

```lean
@Upper.form_lower : ∀ {k : Upper.Pair → ℝ},
  Continuous k →
    ∀ {f : ℝ → ℝ},
      MeasureTheory.MemLp f 2 Upper.μ₁ →
        ∀ {r : ℝ}, ∫ (z : ℝ × ℝ), k z ^ 2 ∂Upper.μ₂ ≤ r → -(√r * Upper.massSq f) ≤ Upper.form k f f
```

## [LimitKernel.lean](formal/LimitKernel.lean)

### 534 · `Upper.split_mode`

```lean
Upper.split_mode : ∀ (j : ℝ),
  Upper.mode j = fun z => Coercive.weight j * (Upper.good (Coercive.Y j) + Upper.remK (Coercive.Y j)) z
```

### 535 · `Upper.mode_cont`

```lean
Upper.mode_cont : ∀ (j : ℝ), Continuous (Upper.mode j)
```

### 536 · `Upper.limit_cont`

```lean
Upper.limit_cont : Continuous Upper.limitK
```

### 537 · `Upper.limit_symm`

```lean
Upper.limit_symm : ∀ (z : Upper.Pair), Upper.limitK (Prod.swap z) = Upper.limitK z
```

### 538 · `Upper.mode_bound`

```lean
@Upper.mode_bound : ∀ {f : ℝ → ℝ},
  MeasureTheory.MemLp f 2 Upper.μ₁ →
    ∀ {j : ℝ}, 0 < j → -(Coercive.loss j * Upper.massSq f) ≤ Upper.form (Upper.mode j) f f
```

### 539 · `Upper.coercivity`

```lean
@Upper.coercivity : ∀ {f : ℝ → ℝ},
  MeasureTheory.MemLp f 2 Upper.μ₁ → 33 / 100 * Upper.massSq f ≤ 12 / 25 * Upper.massSq f + Upper.form Upper.limitK f f
```

## [Action.lean](formal/Action.lean)

### 540 · `Upper.action_pair`

```lean
@Upper.action_pair : ∀ {k : Upper.Pair → ℝ},
  Continuous k →
    ∀ {f g : ℝ → ℝ},
      MeasureTheory.Integrable f Upper.μ₁ →
        MeasureTheory.Integrable g Upper.μ₁ → ∫ (s : ℝ), Upper.action k g s * f s ∂Upper.μ₁ = Upper.form k f g
```

### 541 · `Upper.action_mem`

```lean
@Upper.action_mem : ∀ {k : Upper.Pair → ℝ},
  Continuous k → ∀ {f : ℝ → ℝ}, MeasureTheory.Integrable f Upper.μ₁ → MeasureTheory.MemLp (Upper.action k f) 2 Upper.μ₁
```

### 542 · `Upper.action_sub`

```lean
@Upper.action_sub : ∀ {k : Upper.Pair → ℝ},
  Continuous k →
    ∀ {f g : ℝ → ℝ},
      MeasureTheory.Integrable f Upper.μ₁ →
        MeasureTheory.Integrable g Upper.μ₁ →
          ∀ (s : ℝ), Upper.action k (f - g) s = Upper.action k f s - Upper.action k g s
```

### 543 · `Upper.source_mem`

```lean
Upper.source_mem : MeasureTheory.MemLp Upper.source 2 Upper.μ₁
```

## [WindowDual.lean](formal/WindowDual.lean)

### 544 · `Upper.shifted_mem`

```lean
Upper.shifted_mem : ∀ (γ : ℝ) {f : ℝ → ℝ},
  MeasureTheory.MemLp f 2 Upper.μ₁ → MeasureTheory.MemLp (Upper.shifted γ f) 2 Upper.μ₁
```

### 545 · `Upper.shifted_pair`

```lean
Upper.shifted_pair : ∀ (γ : ℝ) {f g : ℝ → ℝ},
  MeasureTheory.MemLp f 2 Upper.μ₁ →
    MeasureTheory.MemLp g 2 Upper.μ₁ →
      ∫ (s : ℝ), Upper.shifted γ f s * g s ∂Upper.μ₁ =
        (12 / 25 - γ) * ∫ (s : ℝ), f s * g s ∂Upper.μ₁ + Upper.form Upper.limitK g f
```

### 546 · `Upper.shifted_pos`

```lean
@Upper.shifted_pos : ∀ {γ : ℝ},
  γ ≤ 33 / 100 →
    ∀ {f g : ℝ → ℝ},
      MeasureTheory.MemLp f 2 Upper.μ₁ →
        MeasureTheory.MemLp g 2 Upper.μ₁ →
          0 ≤ ∫ (s : ℝ), (Upper.shifted γ f s - Upper.shifted γ g s) * (f s - g s) ∂Upper.μ₁
```

### 547 · `Upper.shifted_symm`

```lean
Upper.shifted_symm : ∀ (γ : ℝ) {f g : ℝ → ℝ},
  MeasureTheory.MemLp f 2 Upper.μ₁ →
    MeasureTheory.MemLp g 2 Upper.μ₁ → ∫ (s : ℝ), Upper.shifted γ g s * f s - Upper.shifted γ f s * g s ∂Upper.μ₁ = 0
```

### 548 · `Upper.window_dual`

```lean
@Upper.window_dual : ∀ {γ : ℝ},
  0 < γ →
    γ ≤ 33 / 100 →
      ∀ {f u : ℝ → ℝ},
        MeasureTheory.MemLp f 2 Upper.μ₁ →
          MeasureTheory.MemLp u 2 Upper.μ₁ →
            (∀ᵐ (s : ℝ) ∂Upper.μ₁, 0 ≤ f s) → 2 * Upper.projectedMass f - Upper.projectedEnergy f ≤ Upper.windowDual γ u
```

## [HalfLineDual.lean](formal/HalfLineDual.lean)

### 549 · `Upper.tail_source`

```lean
Upper.tail_source : MeasureTheory.MemLp Upper.source 2 (MeasureTheory.volume.restrict (Set.Ioi 16))
```

### 550 · `Upper.tail_dual`

```lean
@Upper.tail_dual : ∀ {f : ℝ → ℝ},
  MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioi 16)) →
    (2 * ∫ (s : ℝ) in Set.Ioi 16, Upper.source s * f s) - 12 / 25 * ∫ (s : ℝ) in Set.Ioi 16, f s ^ 2 ≤
      Real.exp (-16) / (12 / 25)
```

### 551 · `Upper.continuous_dual`

```lean
@Upper.continuous_dual : ∀ {γ : ℝ},
  0 < γ →
    γ ≤ 33 / 100 →
      ∀ {f u : ℝ → ℝ},
        MeasureTheory.MemLp f 2 Upper.halfLine →
          MeasureTheory.MemLp u 2 Upper.μ₁ →
            (∀ᵐ (s : ℝ) ∂Upper.halfLine, 0 ≤ f s) → 2 * Upper.totalMass f - Upper.totalEnergy f ≤ Upper.dualValue γ u
```

### 552 · `Upper.scaled_dual`

```lean
@Upper.scaled_dual : ∀ {γ : ℝ},
  0 < γ →
    γ ≤ 33 / 100 →
      ∀ {f u : ℝ → ℝ},
        MeasureTheory.MemLp f 2 Upper.halfLine →
          MeasureTheory.MemLp u 2 Upper.μ₁ →
            (∀ᵐ (s : ℝ) ∂Upper.halfLine, 0 ≤ f s) →
              ∀ {r : ℝ}, 0 ≤ r → 2 * r * Upper.totalMass f - r ^ 2 * Upper.totalEnergy f ≤ Upper.dualValue γ u
```

## [DualWitness.lean](formal/DualWitness.lean)

### 553 · `Upper.entry_count`

```lean
Upper.entry_count : Upper.entries.length = 390
```

### 554 · `Upper.knot_ends`

```lean
Upper.knot_ends : Upper.knot 0 = 0 ∧
  Upper.knot 30 = 3 / 20 ∧ Upper.knot 120 = 1 ∧ Upper.knot 210 = 3 ∧ Upper.knot 300 = 7 ∧ Upper.knot 390 = 16
```

### 555 · `Upper.witness_mem`

```lean
Upper.witness_mem : MeasureTheory.MemLp Upper.witness 2 Upper.μ₁
```

## [TraceEnergy.lean](formal/TraceEnergy.lean)

### 556 · `PlaneWave.high_ratio_gives_measure`

```lean
@PlaneWave.high_ratio_gives_measure : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {C : ℝ},
  0 < C →
    2 ≤ d →
      PlaneWave.Admissible Ω →
        ENNReal.ofReal C < PlaneWave.bestRatio Ω →
          ∃ μ,
            MeasureTheory.IsProbabilityMeasure μ ∧
              (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) ∧ C * PlaneWave.clipEnergy Ω μ < 1
```

### 557 · `PlaneWave.bad_at_every_domain`

```lean
@PlaneWave.bad_at_every_domain : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {C : ℝ},
  0 < C →
    ENNReal.ofReal C < PlaneWave.traceConstant →
      2 ≤ d →
        PlaneWave.Admissible Ω →
          ∃ μ,
            MeasureTheory.IsProbabilityMeasure μ ∧
              (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) ∧ C * PlaneWave.clipEnergy Ω μ < 1
```

## [TraceCeiling.lean](formal/TraceCeiling.lean)

### 558 · `PlaneWave.ceiling_of_transfer`

```lean
PlaneWave.ceiling_of_transfer : PlaneWave.radialTransfer → Upper.witnessBound → PlaneWave.traceConstant < 3663 / 5000
```

### 559 · `PlaneWave.both_of_inputs`

```lean
PlaneWave.both_of_inputs : (∀ (d : ℕ), 3 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.scalarBands → PlaneWave.radialTransfer → Upper.witnessBound → PlaneWave.CountingClaim ∧ PlaneWave.TraceClaim
```

## [MovingSignal.lean](formal/MovingSignal.lean)

### 560 · `PlaneWave.prod_full`

```lean
@PlaneWave.prod_full : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsFiniteMeasure μ]
  {P : PlaneWave.E d → Prop},
  (∀ᵐ (p : PlaneWave.E d) ∂μ, P p) → ∀ᵐ (z : PlaneWave.E d × PlaneWave.E d) ∂μ.prod μ, P z.1 ∧ P z.2
```

### 561 · `PlaneWave.unit_bound`

```lean
@PlaneWave.unit_bound : ∀ {d : ℕ} {f : PlaneWave.E d → ℝ},
  Continuous f → ∃ C, 0 ≤ C ∧ ∀ (p : PlaneWave.E d), ‖p‖ < 1 → ‖f p‖ ≤ C
```

### 562 · `PlaneWave.pair_integrable`

```lean
@PlaneWave.pair_integrable : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ] {k : PlaneWave.EP d → ℝ},
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) → Continuous k → MeasureTheory.Integrable k (μ.prod μ)
```

### 563 · `PlaneWave.signal_int`

```lean
@PlaneWave.signal_int : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} {k : PlaneWave.EP d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) →
    ∀ (x : PlaneWave.E d), MeasureTheory.Integrable (fun z => k z * Real.cos (inner ℝ (z.1 - z.2) x)) (μ.prod μ)
```

### 564 · `PlaneWave.signal_cont`

```lean
@PlaneWave.signal_cont : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} {k : PlaneWave.EP d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) → Continuous (PlaneWave.signal μ k)
```

### 565 · `PlaneWave.signal_bound`

```lean
@PlaneWave.signal_bound : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} {k : PlaneWave.EP d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) →
    ∀ (x : PlaneWave.E d), ‖PlaneWave.signal μ k x‖ ≤ ∫ (z : PlaneWave.E d × PlaneWave.E d), ‖k z‖ ∂μ.prod μ
```

### 566 · `PlaneWave.tensor_signal`

```lean
@PlaneWave.tensor_signal : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ]
  {f g : PlaneWave.E d → ℝ},
  MeasureTheory.Integrable f μ →
    MeasureTheory.Integrable g μ →
      ∀ (x : PlaneWave.E d),
        PlaneWave.signal μ (PlaneWave.tensorK f g) x =
          (∫ (p : PlaneWave.E d), f p * Real.cos (inner ℝ p x) ∂μ) *
              ∫ (p : PlaneWave.E d), g p * Real.cos (inner ℝ p x) ∂μ +
            (∫ (p : PlaneWave.E d), f p * Real.sin (inner ℝ p x) ∂μ) *
              ∫ (p : PlaneWave.E d), g p * Real.sin (inner ℝ p x) ∂μ
```

## [SignalAverage.lean](formal/SignalAverage.lean)

### 567 · `PlaneWave.clipped_cont`

```lean
@PlaneWave.clipped_cont : ∀ {d : ℕ}, Continuous fun z => PlaneWave.clipped z.1 z.2
```

### 568 · `PlaneWave.clipped_one`

```lean
@PlaneWave.clipped_one : ∀ {d : ℕ} (z : PlaneWave.EP d), 1 ≤ PlaneWave.clipped z.1 z.2
```

### 569 · `PlaneWave.box_int`

```lean
@PlaneWave.box_int : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ]
  (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ],
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
    MeasureTheory.Integrable (fun z => PlaneWave.clipped z.1 z.2 * PlaneWave.power σ (z.1 - z.2)) (μ.prod μ)
```

### 570 · `PlaneWave.box_nonneg`

```lean
@PlaneWave.box_nonneg : ∀ {d : ℕ} (σ μ : MeasureTheory.Measure (PlaneWave.E d)), 0 ≤ PlaneWave.boxEnergy σ μ
```

### 571 · `PlaneWave.signal_translate`

```lean
@PlaneWave.signal_translate : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ] (σ : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure σ] {k : PlaneWave.EP d → ℝ},
  Continuous k →
    MeasureTheory.Integrable k (μ.prod μ) →
      ∀ (a : PlaneWave.E d),
        ∫ (v : PlaneWave.E d × PlaneWave.E d), PlaneWave.signal μ k (a + v.1 - v.2) ∂σ.prod σ =
          ∫ (z : PlaneWave.E d × PlaneWave.E d),
            k z * (PlaneWave.power σ (z.1 - z.2) * Real.cos (inner ℝ (z.1 - z.2) a)) ∂μ.prod μ
```

### 572 · `PlaneWave.diagonal_bound`

```lean
@PlaneWave.diagonal_bound : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ]
  (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ],
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
    ∀ {f : PlaneWave.E d → ℝ},
      Continuous f →
        ∀ {C : ℝ},
          (∀ (p : PlaneWave.E d), ‖p‖ < 1 → ‖f p‖ ≤ C) →
            ∀ (a : PlaneWave.E d),
              ∫ (v : PlaneWave.E d × PlaneWave.E d),
                  PlaneWave.signal μ (PlaneWave.tensorK f f) (a + v.1 - v.2) ∂σ.prod σ ≤
                C ^ 2 * PlaneWave.boxEnergy σ μ
```

## [ClipSeparation.lean](formal/ClipSeparation.lean)

### 573 · `PlaneWave.SeparatedK.cont`

```lean
@PlaneWave.SeparatedK.cont : ∀ {d : ℕ} {k : PlaneWave.EP d → ℝ}, PlaneWave.SeparatedK k → Continuous k
```

### 574 · `PlaneWave.SeparatedK.mul`

```lean
@PlaneWave.SeparatedK.mul : ∀ {d : ℕ} {k l : PlaneWave.EP d → ℝ},
  PlaneWave.SeparatedK k → PlaneWave.SeparatedK l → PlaneWave.SeparatedK (k * l)
```

### 575 · `PlaneWave.sep_const`

```lean
@PlaneWave.sep_const : ∀ {d : ℕ} (a : ℝ), PlaneWave.SeparatedK fun x => a
```

### 576 · `PlaneWave.sep_dot`

```lean
@PlaneWave.sep_dot : ∀ {d : ℕ}, PlaneWave.SeparatedK fun z => inner ℝ z.1 z.2
```

### 577 · `PlaneWave.clipped_separated`

```lean
@PlaneWave.clipped_separated : ∀ {d : ℕ}, PlaneWave.SeparatedK fun z => PlaneWave.clipped z.1 z.2
```

## [WeightedAverage.lean](formal/WeightedAverage.lean)

### 578 · `PlaneWave.unit_integrable`

```lean
@PlaneWave.unit_integrable : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) → ∀ {f : PlaneWave.E d → ℝ}, Continuous f → MeasureTheory.Integrable f μ
```

### 579 · `PlaneWave.tensor_abs`

```lean
@PlaneWave.tensor_abs : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ]
  {f g : PlaneWave.E d → ℝ},
  MeasureTheory.Integrable f μ →
    MeasureTheory.Integrable g μ →
      ∀ (x : PlaneWave.E d),
        |PlaneWave.signal μ (PlaneWave.tensorK f g) x| ≤
          PlaneWave.signal μ (PlaneWave.tensorK f f) x + PlaneWave.signal μ (PlaneWave.tensorK g g) x
```

### 580 · `PlaneWave.shift_integrable`

```lean
@PlaneWave.shift_integrable : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ] {k : PlaneWave.EP d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) →
    ∀ (a : PlaneWave.E d), MeasureTheory.Integrable (fun v => PlaneWave.signal μ k (a + v.1 - v.2)) (σ.prod σ)
```

### 581 · `PlaneWave.tensor_cost`

```lean
@PlaneWave.tensor_cost : ∀ {d : ℕ} {f g : PlaneWave.E d → ℝ},
  Continuous f →
    Continuous g →
      ∃ C,
        0 ≤ C ∧
          ∀ (σ μ : MeasureTheory.Measure (PlaneWave.E d)),
            MeasureTheory.IsProbabilityMeasure σ →
              MeasureTheory.IsProbabilityMeasure μ →
                (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
                  ∀ (a : PlaneWave.E d), PlaneWave.shiftCost σ μ (PlaneWave.tensorK f g) a ≤ C * PlaneWave.boxEnergy σ μ
```

### 582 · `PlaneWave.add_cost`

```lean
@PlaneWave.add_cost : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} (σ : MeasureTheory.Measure (PlaneWave.E d))
  [MeasureTheory.IsProbabilityMeasure σ] {k l : PlaneWave.EP d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) →
    MeasureTheory.Integrable l (μ.prod μ) →
      ∀ (a : PlaneWave.E d),
        PlaneWave.shiftCost σ μ (k + l) a ≤ PlaneWave.shiftCost σ μ k a + PlaneWave.shiftCost σ μ l a
```

## [ShiftWindow.lean](formal/ShiftWindow.lean)

### 583 · `PlaneWave.translated_window`

```lean
@PlaneWave.translated_window : ∀ {d : ℕ} {R : ℝ} {v : PlaneWave.E d},
  ‖v‖ ≤ R →
    ∀ {F : PlaneWave.E d → ℝ},
      Continuous F →
        (∀ (x : PlaneWave.E d), 0 ≤ F x) →
          ∫ (x : PlaneWave.E d) in Metric.ball 0 R, F x ≤ ∫ (x : PlaneWave.E d) in Metric.ball 0 (2 * R), F (x + v)
```

### 584 · `PlaneWave.window_average`

```lean
@PlaneWave.window_average : ∀ {d : ℕ} (σ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ]
  {R : ℝ},
  (∀ᵐ (v : PlaneWave.E d × PlaneWave.E d) ∂σ.prod σ, ‖v.1 - v.2‖ ≤ R) →
    ∀ {F : PlaneWave.E d → ℝ},
      Continuous F →
        (∀ (x : PlaneWave.E d), 0 ≤ F x) →
          ∀ {M : ℝ},
            (∀ (x : PlaneWave.E d), F x ≤ M) →
              ∀ {P : ℝ},
                (∀ (a : PlaneWave.E d), ∫ (v : PlaneWave.E d × PlaneWave.E d), F (a + v.1 - v.2) ∂σ.prod σ ≤ P) →
                  ∫ (x : PlaneWave.E d) in Metric.ball 0 R, F x ≤ MeasureTheory.volume.real (Metric.ball 0 (2 * R)) * P
```

## [WindowBound.lean](formal/WindowBound.lean)

### 585 · `PlaneWave.separated_cost`

```lean
@PlaneWave.separated_cost : ∀ {d : ℕ} {k : PlaneWave.EP d → ℝ},
  PlaneWave.SeparatedK k →
    ∃ C,
      0 ≤ C ∧
        ∀ (σ μ : MeasureTheory.Measure (PlaneWave.E d)),
          MeasureTheory.IsProbabilityMeasure σ →
            MeasureTheory.IsProbabilityMeasure μ →
              (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
                ∀ (a : PlaneWave.E d), PlaneWave.shiftCost σ μ k a ≤ C * PlaneWave.boxEnergy σ μ
```

### 586 · `PlaneWave.separated_window`

```lean
@PlaneWave.separated_window : ∀ {d : ℕ} {k : PlaneWave.EP d → ℝ},
  PlaneWave.SeparatedK k →
    ∃ C,
      0 ≤ C ∧
        ∀ (σ μ : MeasureTheory.Measure (PlaneWave.E d)),
          MeasureTheory.IsProbabilityMeasure σ →
            MeasureTheory.IsProbabilityMeasure μ →
              (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
                ∀ (R : ℝ),
                  (∀ᵐ (v : PlaneWave.E d × PlaneWave.E d) ∂σ.prod σ, ‖v.1 - v.2‖ ≤ R) →
                    ∫ (x : PlaneWave.E d) in Metric.ball 0 R, |PlaneWave.signal μ k x| ≤
                      MeasureTheory.volume.real (Metric.ball 0 (2 * R)) * (C * PlaneWave.boxEnergy σ μ)
```

### 587 · `PlaneWave.unit_window`

```lean
@PlaneWave.unit_window : ∀ {d : ℕ} (σ μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure σ]
  [MeasureTheory.IsProbabilityMeasure μ],
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
    ∀ {R : ℝ},
      (∀ᵐ (v : PlaneWave.E d × PlaneWave.E d) ∂σ.prod σ, ‖v.1 - v.2‖ ≤ R) →
        ∀ {f : PlaneWave.E d → ℝ},
          Continuous f →
            ∀ {C : ℝ},
              (∀ (p : PlaneWave.E d), ‖p‖ < 1 → ‖f p‖ ≤ C) →
                ∫ (x : PlaneWave.E d) in Metric.ball 0 R, PlaneWave.signal μ (PlaneWave.tensorK f f) x ≤
                  MeasureTheory.volume.real (Metric.ball 0 (2 * R)) * (C ^ 2 * PlaneWave.boxEnergy σ μ)
```

## [CovIdentity.lean](formal/CovIdentity.lean)

### 588 · `PlaneWave.spatial_prob`

```lean
@PlaneWave.spatial_prob : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω → MeasureTheory.IsProbabilityMeasure (PlaneWave.spatial Ω)
```

### 589 · `PlaneWave.spatial_span`

```lean
@PlaneWave.spatial_span : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω →
    PlaneWave.fits Ω R →
      ∀ᵐ (v : PlaneWave.E d × PlaneWave.E d) ∂(PlaneWave.spatial Ω).prod (PlaneWave.spatial Ω), ‖v.1 - v.2‖ ≤ R
```

### 590 · `PlaneWave.cov_zero`

```lean
@PlaneWave.cov_zero : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω → PlaneWave.fits Ω R → ∀ {z : PlaneWave.E d}, R ≤ ‖z‖ → PlaneWave.covariogram Ω z = 0
```

### 591 · `PlaneWave.shift_cov`

```lean
@PlaneWave.shift_cov : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω →
    ∀ (F : PlaneWave.E d → ℝ) (x : PlaneWave.E d),
      ∫ (z : PlaneWave.E d), Ω.indicator 1 (x + z) * F z =
        MeasureTheory.volume.real Ω * ∫ (y : PlaneWave.E d), F (y - x) ∂PlaneWave.spatial Ω
```

### 592 · `PlaneWave.cov_identity`

```lean
@PlaneWave.cov_identity : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω →
    PlaneWave.fits Ω R →
      ∀ {F : PlaneWave.E d → ℝ},
        Continuous F →
          ∀ {M : ℝ},
            (∀ (x : PlaneWave.E d), ‖F x‖ ≤ M) →
              MeasureTheory.Integrable (fun x => PlaneWave.covariogram Ω x * F x) MeasureTheory.volume ∧
                ∫ (z : PlaneWave.E d), PlaneWave.covariogram Ω z * F z =
                  MeasureTheory.volume.real Ω *
                    ∫ (v : PlaneWave.E d × PlaneWave.E d),
                      F (v.1 - v.2) ∂(PlaneWave.spatial Ω).prod (PlaneWave.spatial Ω)
```

## [CovEnergy.lean](formal/CovEnergy.lean)

### 593 · `PlaneWave.covScale_nonneg`

```lean
PlaneWave.covScale_nonneg : ∀ (d : ℕ), 0 ≤ PlaneWave.covScale d
```

### 594 · `PlaneWave.weyl_scale`

```lean
@PlaneWave.weyl_scale : ∀ {d : ℕ} (Ω : Set (PlaneWave.E d)),
  PlaneWave.weyl Ω = PlaneWave.covScale d * MeasureTheory.volume.real Ω
```

### 595 · `PlaneWave.cov_energy`

```lean
@PlaneWave.cov_energy : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  PlaneWave.Admissible Ω →
    PlaneWave.fits Ω R →
      (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
        ∀ {k : PlaneWave.EP d → ℝ},
          Continuous k → PlaneWave.modelEnergy μ k (PlaneWave.covariogram Ω) = PlaneWave.rawEnergy Ω μ k
```

### 596 · `PlaneWave.cov_clip`

```lean
@PlaneWave.cov_clip : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  PlaneWave.Admissible Ω →
    PlaneWave.fits Ω R →
      (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
        PlaneWave.modelEnergy μ PlaneWave.clipK (PlaneWave.covariogram Ω) = PlaneWave.clipEnergy Ω μ
```

### 597 · `PlaneWave.plain_signal`

```lean
@PlaneWave.plain_signal : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure μ]
  (x : PlaneWave.E d), PlaneWave.signal μ 1 x = PlaneWave.power μ x
```

### 598 · `PlaneWave.plain_bound`

```lean
@PlaneWave.plain_bound : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure μ]
  (x : PlaneWave.E d), ‖PlaneWave.power μ x‖ ≤ 1
```

### 599 · `PlaneWave.cov_clip_lower`

```lean
@PlaneWave.cov_clip_lower : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  PlaneWave.Admissible Ω →
    PlaneWave.fits Ω R →
      (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
        PlaneWave.modelEnergy μ 1 (PlaneWave.covariogram Ω) ≤
          PlaneWave.modelEnergy μ PlaneWave.clipK (PlaneWave.covariogram Ω)
```

### 600 · `PlaneWave.cov_model_int`

```lean
@PlaneWave.cov_model_int : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} {k : PlaneWave.EP d → ℝ}
  {F : PlaneWave.E d → ℝ},
  MeasureTheory.Integrable F MeasureTheory.volume →
    MeasureTheory.Integrable k (μ.prod μ) →
      MeasureTheory.Integrable (fun x => F x * PlaneWave.signal μ k x) MeasureTheory.volume
```

## [CovStability.lean](formal/CovStability.lean)

### 601 · `PlaneWave.window_error`

```lean
@PlaneWave.window_error : ∀ {d : ℕ} {R δ : ℝ} {F J g : PlaneWave.E d → ℝ},
  Continuous g →
    MeasureTheory.Integrable (fun x => F x * g x) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => J x * g x) MeasureTheory.volume →
        (∀ (x : PlaneWave.E d), |F x - J x| ≤ δ) →
          (∀ (x : PlaneWave.E d), R ≤ ‖x‖ → F x = J x) →
            |(∫ (x : PlaneWave.E d), F x * g x) - ∫ (x : PlaneWave.E d), J x * g x| ≤
              δ * ∫ (x : PlaneWave.E d) in Metric.ball 0 R, |g x|
```

### 602 · `PlaneWave.cov_stability`

```lean
PlaneWave.cov_stability : ∀ (d : ℕ),
  ∃ C,
    0 ≤ C ∧
      ∀ (Ω : Set (PlaneWave.E d)) (μ : MeasureTheory.Measure (PlaneWave.E d)) (F : PlaneWave.E d → ℝ) (R B δ : ℝ),
        PlaneWave.Admissible Ω →
          MeasureTheory.IsProbabilityMeasure μ →
            (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
              PlaneWave.fits Ω R →
                MeasureTheory.volume.real (Metric.ball 0 (2 * R)) ≤ B * MeasureTheory.volume.real Ω →
                  MeasureTheory.Integrable F MeasureTheory.volume →
                    (∀ (x : PlaneWave.E d), R ≤ ‖x‖ → F x = 0) →
                      0 ≤ δ →
                        (∀ (x : PlaneWave.E d), |PlaneWave.covariogram Ω x - F x| ≤ δ) →
                          |PlaneWave.clipEnergy Ω μ - PlaneWave.modelEnergy μ PlaneWave.clipK F| ≤
                            δ * C * B * PlaneWave.clipEnergy Ω μ
```

## [StripeSeries.lean](formal/StripeSeries.lean)

### 603 · `PlaneWave.stripe_nonneg`

```lean
PlaneWave.stripe_nonneg : ∀ (j : ℕ), 0 ≤ PlaneWave.stripeWeight j
```

### 604 · `PlaneWave.stripe_bound`

```lean
PlaneWave.stripe_bound : ∀ (n : ℕ), ∑ j ∈ Finset.range n, PlaneWave.stripeWeight j ≤ 1 - 1 / (↑n + 1)
```

### 605 · `PlaneWave.rate_positive`

```lean
@PlaneWave.rate_positive : ∀ {d : ℕ} [NeZero d] (j : ℕ), 0 < PlaneWave.rate d j
```

### 606 · `PlaneWave.harmonic_nonneg`

```lean
@PlaneWave.harmonic_nonneg : ∀ {d : ℕ} (j : ℕ) (x : PlaneWave.E d), 0 ≤ PlaneWave.harmonic j x
```

### 607 · `PlaneWave.stripe_partial`

```lean
@PlaneWave.stripe_partial : ∀ {d : ℕ} (n : ℕ) (x : PlaneWave.E d),
  ∑ j ∈ Finset.range n, PlaneWave.harmonic j x ≤ PlaneWave.damp (PlaneWave.rate d 0) x
```

### 608 · `PlaneWave.harmonic_sum`

```lean
@PlaneWave.harmonic_sum : ∀ {d : ℕ} (x : PlaneWave.E d), Summable fun j => PlaneWave.harmonic j x
```

### 609 · `PlaneWave.stripe_int`

```lean
@PlaneWave.stripe_int : ∀ {d : ℕ} [NeZero d], MeasureTheory.Integrable PlaneWave.stripeCorr MeasureTheory.volume
```

## [ModelCalculus.lean](formal/ModelCalculus.lean)

### 610 · `PlaneWave.model_add`

```lean
@PlaneWave.model_add : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} {k : PlaneWave.EP d → ℝ}
  {F G : PlaneWave.E d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) →
    MeasureTheory.Integrable F MeasureTheory.volume →
      MeasureTheory.Integrable G MeasureTheory.volume →
        PlaneWave.modelEnergy μ k (F + G) = PlaneWave.modelEnergy μ k F + PlaneWave.modelEnergy μ k G
```

### 611 · `PlaneWave.model_smul`

```lean
@PlaneWave.model_smul : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) (k : PlaneWave.EP d → ℝ) (a : ℝ)
  (F : PlaneWave.E d → ℝ), PlaneWave.modelEnergy μ k (a • F) = a * PlaneWave.modelEnergy μ k F
```

### 612 · `PlaneWave.model_gap`

```lean
@PlaneWave.model_gap : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} {k : PlaneWave.EP d → ℝ}
  {F G : PlaneWave.E d → ℝ},
  MeasureTheory.Integrable k (μ.prod μ) →
    MeasureTheory.Integrable F MeasureTheory.volume →
      MeasureTheory.Integrable G MeasureTheory.volume →
        ∀ {C : ℝ},
          (∀ (x : PlaneWave.E d), ‖PlaneWave.signal μ k x‖ ≤ C) →
            |PlaneWave.modelEnergy μ k F - PlaneWave.modelEnergy μ k G| ≤
              PlaneWave.covScale d * C * ∫ (x : PlaneWave.E d), |F x - G x|
```

### 613 · `PlaneWave.clip_uniform`

```lean
PlaneWave.clip_uniform : ∀ (d : ℕ),
  ∃ C,
    0 ≤ C ∧
      ∀ (μ : MeasureTheory.Measure (PlaneWave.E d)),
        MeasureTheory.IsProbabilityMeasure μ →
          (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) → ∀ (x : PlaneWave.E d), ‖PlaneWave.signal μ PlaneWave.clipK x‖ ≤ C
```

### 614 · `PlaneWave.cov_int`

```lean
@PlaneWave.cov_int : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Ω → PlaneWave.fits Ω R → MeasureTheory.Integrable (PlaneWave.covariogram Ω) MeasureTheory.volume
```

### 615 · `PlaneWave.cov_range`

```lean
@PlaneWave.cov_range : ∀ {d : ℕ} {Ω : Set (PlaneWave.E d)},
  PlaneWave.Admissible Ω → ∀ (x : PlaneWave.E d), 0 ≤ PlaneWave.covariogram Ω x ∧ PlaneWave.covariogram Ω x ≤ 1
```

## [GaussianPair.lean](formal/GaussianPair.lean)

### 616 · `PlaneWave.damp_model`

```lean
@PlaneWave.damp_model : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ]
  {k : PlaneWave.EP d → ℝ},
  Continuous k →
    MeasureTheory.Integrable k (μ.prod μ) →
      ∀ {a : ℝ}, 0 < a → PlaneWave.modelEnergy μ k (PlaneWave.damp a) = PlaneWave.pairHeat μ k a
```

### 617 · `PlaneWave.heat_nonneg`

```lean
@PlaneWave.heat_nonneg : ∀ {d : ℕ} (μ : MeasureTheory.Measure (PlaneWave.E d)) {a : ℝ},
  0 < a → 0 ≤ PlaneWave.pairHeat μ PlaneWave.clipK a
```

### 618 · `PlaneWave.three_lower`

```lean
@PlaneWave.three_lower : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ]
  [NeZero d],
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
    PlaneWave.firstThree μ ≤ PlaneWave.modelEnergy μ PlaneWave.clipK PlaneWave.stripeCorr
```

## [Taper.lean](formal/Taper.lean)

### 619 · `PlaneWave.taper_int`

```lean
@PlaneWave.taper_int : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {R : ℝ},
  PlaneWave.Admissible Q →
    PlaneWave.fits Q R →
      ∀ {F : PlaneWave.E d → ℝ},
        MeasureTheory.Integrable F MeasureTheory.volume →
          MeasureTheory.Integrable (PlaneWave.taper Q F) MeasureTheory.volume
```

### 620 · `PlaneWave.taper_limit`

```lean
@PlaneWave.taper_limit : ∀ {d : ℕ} {Q : ℕ → Set (PlaneWave.E d)} {R : ℕ → ℝ},
  (∀ (n : ℕ), PlaneWave.Admissible (Q n)) →
    (∀ (n : ℕ), PlaneWave.fits (Q n) (R n)) →
      (∀ (x : PlaneWave.E d), Filter.Tendsto (fun n => PlaneWave.covariogram (Q n) x) Filter.atTop (nhds 1)) →
        ∀ {F : PlaneWave.E d → ℝ},
          MeasureTheory.Integrable F MeasureTheory.volume →
            Filter.Tendsto (fun n => ∫ (x : PlaneWave.E d), |PlaneWave.taper (Q n) F x - F x|) Filter.atTop (nhds 0)
```

## [BaseHeat.lean](formal/BaseHeat.lean)

### 621 · `PlaneWave.base_heat`

```lean
@PlaneWave.base_heat : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {R a δ : ℝ},
  PlaneWave.Admissible Q →
    PlaneWave.fits Q R →
      ∀ {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ],
        (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
          0 < a →
            ∫ (x : PlaneWave.E d), |PlaneWave.taper Q (PlaneWave.damp a) x - PlaneWave.damp a x| ≤ δ →
              PlaneWave.pairHeat μ 1 a ≤
                PlaneWave.modelEnergy μ PlaneWave.clipK (PlaneWave.covariogram Q) + PlaneWave.covScale d * δ
```

## [Stripes.lean](formal/Stripes.lean)

### 622 · `PlaneWave.stripes_at`

```lean
@PlaneWave.stripes_at : ∀ {d : ℕ} [NeZero d] (w : PlaneWave.Stripes d) {a δ : ℝ},
  0 < a →
    0 < δ →
      ∃ n,
        (∀ (x : PlaneWave.E d),
            |PlaneWave.covariogram (w.domain n) x -
                  (12 / 25 * PlaneWave.covariogram (w.box n) x + PlaneWave.taper (w.tile n) PlaneWave.stripeCorr x)| ≤
              δ) ∧
          ∫ (x : PlaneWave.E d), |PlaneWave.taper (w.tile n) PlaneWave.stripeCorr x - PlaneWave.stripeCorr x| ≤ δ ∧
            ∫ (x : PlaneWave.E d), |PlaneWave.taper (w.box n) (PlaneWave.damp a) x - PlaneWave.damp a x| ≤ δ
```

## [UniformModel.lean](formal/UniformModel.lean)

### 623 · `PlaneWave.uniform_model`

```lean
@PlaneWave.uniform_model : ∀ {d : ℕ} [NeZero d] (w : PlaneWave.Stripes d) {a ε : ℝ},
  0 < a →
    0 < ε →
      ∃ Ω,
        PlaneWave.Admissible Ω ∧
          ∀ (μ : MeasureTheory.Measure (PlaneWave.E d)),
            MeasureTheory.IsProbabilityMeasure μ →
              (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
                PlaneWave.clipEnergy Ω μ ≤ 2 → PlaneWave.softEnergy μ a ≤ PlaneWave.clipEnergy Ω μ + ε
```

## [ModelTransfer.lean](formal/ModelTransfer.lean)

### 624 · `PlaneWave.transfer_of_models`

```lean
PlaneWave.transfer_of_models : (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
  PlaneWave.SoftRadial → PlaneWave.radialTransfer
```

### 625 · `PlaneWave.both_of_models`

```lean
PlaneWave.both_of_models : (∀ (d : ℕ), 3 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.scalarBands →
    (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
      PlaneWave.SoftRadial → Upper.witnessBound → PlaneWave.CountingClaim ∧ PlaneWave.TraceClaim
```

## [Dim03.lean](formal/Dim03.lean)

### 626 · `PlaneWave.Projective.pass03`

```lean
PlaneWave.Projective.pass03 : PlaneWave.Projective.check 3
    { bits := 7168, depth := 8, top := 424330056565649, bot := 312500000000000, mag := 13 } =
  true
```

## [Three.lean](formal/Three.lean)

### 627 · `PlaneWave.three_lens`

```lean
PlaneWave.three_lens : PlaneWave.LensEstimate 3
```

### 628 · `PlaneWave.count_three`

```lean
PlaneWave.count_three : ∀ (Ω : Set (PlaneWave.E 3)),
  PlaneWave.Admissible Ω → ∀ (R : ℝ), 0 < R → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ 3) < ↑(PlaneWave.neumannCount Ω R)
```

### 629 · `PlaneWave.trace_three`

```lean
PlaneWave.trace_three : ∀ (Ω : Set (PlaneWave.E 3)), PlaneWave.Admissible Ω → 3617 / 5000 < PlaneWave.bestRatio Ω
```

### 630 · `PlaneWave.both_above_three`

```lean
PlaneWave.both_above_three : (∀ (d : ℕ), 4 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.scalarBands →
    (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
      PlaneWave.SoftRadial → Upper.witnessBound → PlaneWave.CountingClaim ∧ PlaneWave.TraceClaim
```

## [TranslatedTail.lean](formal/TranslatedTail.lean)

### 631 · `PlaneWave.translated_int`

```lean
@PlaneWave.translated_int : ∀ {x : ℝ} (a : ℝ),
  0 ≤ x →
    ∀ (n k : ℕ),
      MeasureTheory.IntegrableOn (fun v => (a - v) ^ n * PlaneWave.tailTerm k x v) (Set.Ioi 0) MeasureTheory.volume
```

### 632 · `PlaneWave.translated_step`

```lean
@PlaneWave.translated_step : ∀ {x : ℝ} (a : ℝ),
  0 ≤ x →
    ∀ (n k : ℕ),
      PlaneWave.translated a x (n + 1) k = a * PlaneWave.translated a x n k - PlaneWave.translated a x n (k + 1)
```

### 633 · `PlaneWave.translated_ibp`

```lean
@PlaneWave.translated_ibp : ∀ {x : ℝ} (a : ℝ),
  0 ≤ x →
    ∀ (n k : ℕ),
      PlaneWave.translated a x n (k + 1) =
        a ^ n * 0 ^ k + ↑k * PlaneWave.translated a x n (k - 1) - ↑n * PlaneWave.translated a x (n - 1) k -
          x * PlaneWave.translated a x n k
```

### 634 · `PlaneWave.translated_even`

```lean
@PlaneWave.translated_even : ∀ {x : ℝ} (a : ℝ),
  0 ≤ x →
    ∀ (m : ℕ),
      0 ≤ PlaneWave.translated a x (2 * m) 0 ∧ PlaneWave.translated a x (2 * m) 0 ≤ PlaneWave.translated a 0 (2 * m) 0
```

## [TailFraction.lean](formal/TailFraction.lean)

### 635 · `PlaneWave.tp_step`

```lean
PlaneWave.tp_step : ∀ (x : ℝ) (n : ℕ),
  PlaneWave.tp x (n + 2) = (x + 2) * PlaneWave.tp x (n + 1) + (↑n + 1) * PlaneWave.tp x n + 2 ^ (n + 1)
```

### 636 · `PlaneWave.tq_step`

```lean
PlaneWave.tq_step : ∀ (x : ℝ) (n : ℕ),
  PlaneWave.tq x (n + 2) = (x + 2) * PlaneWave.tq x (n + 1) + (↑n + 1) * PlaneWave.tq x n
```

### 637 · `PlaneWave.tq_pos`

```lean
@PlaneWave.tq_pos : ∀ {x : ℝ}, 0 ≤ x → ∀ (n : ℕ), 0 < PlaneWave.tq x n
```

### 638 · `PlaneWave.translated_eq`

```lean
@PlaneWave.translated_eq : ∀ {x : ℝ},
  0 ≤ x → ∀ (n : ℕ), PlaneWave.translated 2 x n 0 = PlaneWave.tq x n * PlaneWave.tailMoment 0 x - PlaneWave.tp x n
```

### 639 · `PlaneWave.zero_pair`

```lean
PlaneWave.zero_pair : ∀ (n : ℕ),
  PlaneWave.tailPair 0 n =
    have f := fun p => (↑p.1, ↑p.2);
    (f (PlaneWave.tailPair 0 n).1, f (PlaneWave.tailPair 0 n).2)
```

### 640 · `PlaneWave.tail_initial`

```lean
PlaneWave.tail_initial : PlaneWave.tailMoment 0 0 ≤ 1.253314137315501
```

### 641 · `PlaneWave.tail_error_zero`

```lean
PlaneWave.tail_error_zero : PlaneWave.translated 2 0 24 0 ≤ 8105503
```

### 642 · `PlaneWave.tail_fraction`

```lean
@PlaneWave.tail_fraction : ∀ {x : ℝ},
  0 ≤ x →
    PlaneWave.tp x 24 / PlaneWave.tq x 24 ≤ PlaneWave.tailMoment 0 x ∧
      PlaneWave.tailMoment 0 x ≤ (PlaneWave.tp x 24 + 8105503) / PlaneWave.tq x 24
```

## [GlobalEnvelope.lean](formal/GlobalEnvelope.lean)

### 643 · `PlaneWave.tail_dom`

```lean
PlaneWave.tail_dom : ∀ (n : ℕ),
  25 ≤ n → 0.213 * (8 * 0.4857 ^ 2 / 9) * (↑n + 2) * (↑n + 1) * 0.28285 ^ n ≤ 0.787 * 0.39285 ^ (n + 2)
```

### 644 · `PlaneWave.env_step`

```lean
@PlaneWave.env_step : ∀ {y : ℝ}, 0 ≤ y → ∀ {n : ℕ}, 25 ≤ n → PlaneWave.envCut y n ≤ PlaneWave.envCut y (n + 1)
```

### 645 · `PlaneWave.expCut_lim`

```lean
PlaneWave.expCut_lim : ∀ (x : ℝ) (j : ℕ),
  Filter.Tendsto (fun n => PlaneWave.expCut x (n + j)) Filter.atTop (nhds (Real.exp x))
```

### 646 · `PlaneWave.env_global`

```lean
@PlaneWave.env_global : ∀ {y : ℝ},
  0 ≤ y → PlaneWave.envCut y 25 ≤ Real.exp (0.39285 * y) * Envelope.H 0.213 0.4857 0.11 0.10715 y
```

## [RationalSeed.lean](formal/RationalSeed.lean)

### 647 · `PlaneWave.seed_exists`

```lean
@PlaneWave.seed_exists : ∀ {x : ℝ},
  0 ≤ x → ∃ e, (0 ≤ e ∧ e ≤ 8105503) ∧ PlaneWave.rationalMoment x e = PlaneWave.tailValue x
```

### 648 · `PlaneWave.seeds_joint`

```lean
PlaneWave.seeds_joint : ∀ (s : ℝ) {u : ℝ},
  0 ≤ u → ∃ e, PlaneWave.budget e ∧ PlaneWave.rationalGaussian s u e = PlaneWave.gaussianMoment s u
```

## [SmoothChoice.lean](formal/SmoothChoice.lean)

### 649 · `PlaneWave.min_blend`

```lean
PlaneWave.min_blend : ∀ (s u z : ℝ),
  (1 + PlaneWave.blendPower u) * PlaneWave.bandMinimum s u z ≤ PlaneWave.blend u z (PlaneWave.gaussianMoment s u)
```

### 650 · `PlaneWave.min_nonnegative`

```lean
PlaneWave.min_nonnegative : ∀ (s z : ℝ) {u : ℝ}, 0 ≤ u → 0 ≤ PlaneWave.bandMinimum s u z
```

## [FactorCut.lean](formal/FactorCut.lean)

### 651 · `PlaneWave.normCut_le`

```lean
@PlaneWave.normCut_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → PlaneWave.gaussianFactor s ≤ PlaneWave.normCut s
```

## [PolarFour.lean](formal/PolarFour.lean)

### 652 · `PlaneWave.five_pos`

```lean
@PlaneWave.five_pos : ∀ {l h z a b c d e : ℝ},
  l < h →
    l ≤ z →
      z ≤ h →
        PlaneWave.fiveRows l h (PlaneWave.quarticForm a b c d e) →
          0 < PlaneWave.quarticForm a b c d e z (z ^ 2) (z ^ 3) (z ^ 4)
```

## [FromBlend.lean](formal/FromBlend.lean)

### 653 · `PlaneWave.quartic_of_blend`

```lean
@PlaneWave.quartic_of_blend : ∀ {s u z : ℝ},
  0 ≤ s →
    s ≤ 1 →
      0 ≤ u →
        0 ≤ z →
          z ≤ 24e-3 →
            (∀ (e : Fin 4 → ℝ),
                PlaneWave.budget e →
                  PlaneWave.normCut s * PlaneWave.blend u z (PlaneWave.rationalGaussian s u e) <
                    (1 + PlaneWave.blendPower u) * (5000 / 3617 * PlaneWave.envCut (u ^ 2) 25) *
                      PlaneWave.bandReserve z) →
              PlaneWave.quarticTest s u z
```

## [RationalBands.lean](formal/RationalBands.lean)

### 654 · `PlaneWave.gap_identity`

```lean
PlaneWave.gap_identity : ∀ (s u z : ℝ) (w : ℕ → ℝ),
  PlaneWave.gapRow s u w z (z ^ 2) (z ^ 3) (z ^ 4) =
    (1 + PlaneWave.blendPower u) * (5000 / 3617 * PlaneWave.envCut (u ^ 2) 25) * PlaneWave.bandReserve z -
      PlaneWave.normCut s * PlaneWave.blend u z w
```

### 655 · `PlaneWave.band_of_rows`

```lean
@PlaneWave.band_of_rows : ∀ {l h s : ℝ},
  0 ≤ l → h ≤ 24 → l < h → 0 ≤ s → s ≤ 1 → PlaneWave.rationalBand l h s → PlaneWave.bandCheck l h s
```

### 656 · `PlaneWave.scalar_of_rows`

```lean
PlaneWave.scalar_of_rows : PlaneWave.rationalBands → PlaneWave.scalarBands
```

### 657 · `PlaneWave.high_of_rows`

```lean
PlaneWave.high_of_rows : PlaneWave.rationalBands → PlaneWave.highChecks
```

## [SquareWitness.lean](formal/SquareWitness.lean)

### 658 · `PlaneWave.coeffSum_nonneg`

```lean
PlaneWave.coeffSum_nonneg : ∀ (c : List ℚ≥0) {u : ℝ}, 0 ≤ u → 0 ≤ PlaneWave.coeffSum c u
```

### 659 · `PlaneWave.block_pos`

```lean
PlaneWave.block_pos : ∀ (w : PlaneWave.SquareWitness) (j : ℕ) {u : ℝ}, 0 ≤ u → 0 < PlaneWave.squareBlock w j u
```

### 660 · `PlaneWave.row_pos`

```lean
PlaneWave.row_pos : ∀ (w : PlaneWave.RowWitness) {u : ℝ},
  0 ≤ u → ∀ {e : Fin 4 → ℝ}, PlaneWave.budget e → 0 < PlaneWave.rowSum w u e
```

### 661 · `PlaneWave.common_pos`

```lean
@PlaneWave.common_pos : ∀ {u : ℝ}, 0 ≤ u → 0 < PlaneWave.commonDen u
```

## [GlobalRows.lean](formal/GlobalRows.lean)

### 662 · `PlaneWave.band_of_identities`

```lean
@PlaneWave.band_of_identities : ∀ {x y s : ℝ}, PlaneWave.rowIdentities x y s → PlaneWave.rationalBand x y s
```

### 663 · `PlaneWave.scalar_of_identities`

```lean
PlaneWave.scalar_of_identities : PlaneWave.globalIdentities → PlaneWave.scalarBands
```

### 664 · `PlaneWave.high_count_of_identities`

```lean
PlaneWave.high_count_of_identities : PlaneWave.globalIdentities →
  ∀ {d : ℕ},
    42 ≤ d →
      ∀ {Ω : Set (PlaneWave.E d)},
        PlaneWave.Admissible Ω →
          ∀ {R : ℝ}, 0 < R → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ d) < ↑(PlaneWave.neumannCount Ω R)
```

### 665 · `PlaneWave.both_of_global`

```lean
PlaneWave.both_of_global : (∀ (d : ℕ), 4 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  PlaneWave.globalIdentities →
    (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
      PlaneWave.SoftRadial → Upper.witnessBound → PlaneWave.CountingClaim ∧ PlaneWave.TraceClaim
```

## [PackSound.lean](formal/PackSound.lean)

### 666 · `PlaneWave.Packed.D.num`

```lean
PlaneWave.Packed.D.num : ∀ (u : ℝ) (k : ℕ), PlaneWave.Packed.D u k k ↑k
```

### 667 · `PlaneWave.Packed.D.add`

```lean
@PlaneWave.Packed.D.add : ∀ {u a b : ℝ} {p q m n : ℕ},
  PlaneWave.Packed.D u p m a → PlaneWave.Packed.D u q n b → PlaneWave.Packed.D u (p + q) (m + n) (a + b)
```

### 668 · `PlaneWave.Packed.D.scale`

```lean
@PlaneWave.Packed.D.scale : ∀ {u a : ℝ} {p m : ℕ},
  PlaneWave.Packed.D u p m a → ∀ (r : ℕ), PlaneWave.Packed.D u (p * r) (m * r) (a * ↑r)
```

### 669 · `PlaneWave.Packed.D.mul`

```lean
@PlaneWave.Packed.D.mul : ∀ {u a b : ℝ} {p q m n : ℕ},
  PlaneWave.Packed.D u p m a → PlaneWave.Packed.D u q n b → PlaneWave.Packed.D u (p * q) (m * n) (a * b)
```

### 670 · `PlaneWave.Packed.D.eq`

```lean
@PlaneWave.Packed.D.eq : ∀ {u a b : ℝ} {p q m n : ℕ},
  PlaneWave.Packed.D u p m a →
    PlaneWave.Packed.D u q n b → m < PlaneWave.Packed.base → n < PlaneWave.Packed.base → p = q → a = b
```

### 671 · `PlaneWave.Packed.hc`

```lean
PlaneWave.Packed.hc : ∀ (u : ℝ) (k : ℕ), PlaneWave.Packed.Holds u (PlaneWave.Packed.c k) ↑k
```

### 672 · `PlaneWave.Packed.hf`

```lean
PlaneWave.Packed.hf : ∀ (u : ℝ) (k l : ℕ), 0 < l → PlaneWave.Packed.Holds u (PlaneWave.Packed.frac k l) (↑k / ↑l)
```

### 673 · `PlaneWave.Packed.hx`

```lean
PlaneWave.Packed.hx : ∀ (u : ℝ), PlaneWave.Packed.Holds u PlaneWave.Packed.x u
```

### 674 · `PlaneWave.Packed.Holds.negate`

```lean
@PlaneWave.Packed.Holds.negate : ∀ {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a → PlaneWave.Packed.Holds u (PlaneWave.Packed.neg v) (-a)
```

### 675 · `PlaneWave.Packed.Holds.add`

```lean
@PlaneWave.Packed.Holds.add : ∀ {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a → PlaneWave.Packed.Holds u w b → PlaneWave.Packed.Holds u (v +: w) (a + b)
```

### 676 · `PlaneWave.Packed.Holds.sub`

```lean
@PlaneWave.Packed.Holds.sub : ∀ {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a →
    PlaneWave.Packed.Holds u w b → PlaneWave.Packed.Holds u ((fun a b => a +: PlaneWave.Packed.neg b) v w) (a - b)
```

### 677 · `PlaneWave.Packed.Holds.mul`

```lean
@PlaneWave.Packed.Holds.mul : ∀ {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a → PlaneWave.Packed.Holds u w b → PlaneWave.Packed.Holds u (v *: w) (a * b)
```

### 678 · `PlaneWave.Packed.Holds.pow`

```lean
@PlaneWave.Packed.Holds.pow : ∀ {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a → ∀ (k : ℕ), PlaneWave.Packed.Holds u (PlaneWave.Packed.power v k) (a ^ k)
```

## [PackedProof.lean](formal/PackedProof.lean)

### 679 · `PlaneWave.Packed.fac_eq`

```lean
PlaneWave.Packed.fac_eq : ∀ (n : ℕ), PlaneWave.Packed.fac n = n.factorial
```

### 680 · `PlaneWave.Packed.cut_h`

```lean
@PlaneWave.Packed.cut_h : ∀ {u a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a → ∀ (n : ℕ), PlaneWave.Packed.Holds u (PlaneWave.Packed.cut v n) (PlaneWave.expCut a n)
```

### 681 · `PlaneWave.Packed.major_h`

```lean
PlaneWave.Packed.major_h : ∀ (u : ℝ),
  PlaneWave.Packed.Holds u PlaneWave.Packed.major
    ((1 + PlaneWave.blendPower u) * (5000 / 3617 * PlaneWave.envCut (u ^ 2) 25))
```

### 682 · `PlaneWave.Packed.arg_h`

```lean
PlaneWave.Packed.arg_h : ∀ (u : ℝ) (j : Fin 4),
  PlaneWave.Packed.Holds u (PlaneWave.Packed.arg j) ((1 + 2 * PlaneWave.rate4 j) * u)
```

### 683 · `PlaneWave.Packed.tails_h`

```lean
@PlaneWave.Packed.tails_h : ∀ {u z : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v z →
    ∀ (k : ℕ),
      PlaneWave.Packed.Holds u (PlaneWave.Packed.tails v k).1.1 (PlaneWave.tp z k) ∧
        PlaneWave.Packed.Holds u (PlaneWave.Packed.tails v k).1.2 (PlaneWave.tq z k) ∧
          PlaneWave.Packed.Holds u (PlaneWave.Packed.tails v k).2.1 (PlaneWave.tp z (k + 1)) ∧
            PlaneWave.Packed.Holds u (PlaneWave.Packed.tails v k).2.2 (PlaneWave.tq z (k + 1))
```

### 684 · `PlaneWave.Packed.den_h`

```lean
PlaneWave.Packed.den_h : ∀ (u : ℝ) (j : Fin 4),
  PlaneWave.Packed.Holds u (PlaneWave.Packed.den j) (PlaneWave.Packed.Q u j)
```

### 685 · `PlaneWave.Packed.mom_h`

```lean
PlaneWave.Packed.mom_h : ∀ (u : ℝ) (j : Fin 4) (v : Bool) (k : ℕ),
  PlaneWave.Packed.Holds u (PlaneWave.Packed.mom j v k) (PlaneWave.Packed.seed (PlaneWave.Packed.X u j) v k)
```

### 686 · `PlaneWave.Packed.seed_eq`

```lean
@PlaneWave.Packed.seed_eq : ∀ {z : ℝ},
  0 ≤ z →
    ∀ (e : ℝ) (k : ℕ),
      PlaneWave.tq z 24 * PlaneWave.rationalMoment z e k =
        PlaneWave.Packed.seed z false k + e * PlaneWave.Packed.seed z true k
```

### 687 · `PlaneWave.Packed.sum_h`

```lean
@PlaneWave.Packed.sum_h : ∀ {u : ℝ} {f : Fin 4 → PlaneWave.Packed.P} {g : Fin 4 → ℝ},
  (∀ (j : Fin 4), PlaneWave.Packed.Holds u (f j) (g j)) → PlaneWave.Packed.Holds u (PlaneWave.Packed.sum4 f) (∑ j, g j)
```

### 688 · `PlaneWave.Packed.prod_h`

```lean
@PlaneWave.Packed.prod_h : ∀ {u : ℝ} {f : Fin 4 → PlaneWave.Packed.P} {g : Fin 4 → ℝ},
  (∀ (j : Fin 4), PlaneWave.Packed.Holds u (f j) (g j)) → PlaneWave.Packed.Holds u (PlaneWave.Packed.prod4 f) (∏ j, g j)
```

### 689 · `PlaneWave.Packed.rest_h`

```lean
PlaneWave.Packed.rest_h : ∀ (u : ℝ) (j : Fin 4),
  PlaneWave.Packed.Holds u (PlaneWave.Packed.other j) (PlaneWave.Packed.rest u j)
```

### 690 · `PlaneWave.Packed.rest_eq`

```lean
PlaneWave.Packed.rest_eq : ∀ (u : ℝ) (j : Fin 4),
  PlaneWave.commonDen u = PlaneWave.Packed.rest u j * PlaneWave.Packed.Q u j
```

### 691 · `PlaneWave.Packed.wt_h`

```lean
PlaneWave.Packed.wt_h : ∀ (u : ℝ) (j : Fin 4) (l : ℕ),
  PlaneWave.Packed.Holds u (PlaneWave.Packed.wt j l) (PlaneWave.Packed.W j l)
```

### 692 · `PlaneWave.Packed.tab_h`

```lean
PlaneWave.Packed.tab_h : ∀ (u : ℝ) (j : Fin 4) (v : Bool) (n k l : ℕ),
  PlaneWave.Packed.Holds u (PlaneWave.Packed.tab j v n k l) (PlaneWave.Packed.T u j v n k l)
```

### 693 · `PlaneWave.Packed.raise_h`

```lean
@PlaneWave.Packed.raise_h : ∀ {s u : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v s →
    ∀ {f : ℕ → ℕ → PlaneWave.Packed.P} {g : ℕ → ℕ → ℝ},
      (∀ (k l : ℕ), PlaneWave.Packed.Holds u (f k l) (g k l)) →
        ∀ (k l : ℕ),
          PlaneWave.Packed.Holds u (PlaneWave.Packed.raise v f k l) (PlaneWave.shiftMoment (s + u ^ 2) u 0 1 g k l)
```

### 694 · `PlaneWave.Packed.gauss_h`

```lean
@PlaneWave.Packed.gauss_h : ∀ {s u : ℝ} {p : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u p s →
    ∀ (j : Fin 4) (v : Bool) (n : ℕ),
      PlaneWave.Packed.Holds u (PlaneWave.Packed.gauss p j v n) (PlaneWave.Packed.G u s j v n)
```

### 695 · `PlaneWave.Packed.Mix.add`

```lean
@PlaneWave.Packed.Mix.add : ∀ {u a b : ℝ} {e : Fin 4 → ℝ} {f g : Fin 4 → Bool → ℝ},
  PlaneWave.Packed.Mix u e a f →
    PlaneWave.Packed.Mix u e b g → PlaneWave.Packed.Mix u e (a + b) fun j v => f j v + g j v
```

### 696 · `PlaneWave.Packed.Mix.sub`

```lean
@PlaneWave.Packed.Mix.sub : ∀ {u a b : ℝ} {e : Fin 4 → ℝ} {f g : Fin 4 → Bool → ℝ},
  PlaneWave.Packed.Mix u e a f →
    PlaneWave.Packed.Mix u e b g → PlaneWave.Packed.Mix u e (a - b) fun j v => f j v - g j v
```

### 697 · `PlaneWave.Packed.Mix.mul`

```lean
@PlaneWave.Packed.Mix.mul : ∀ {u a : ℝ} {e : Fin 4 → ℝ} {f : Fin 4 → Bool → ℝ} (r : ℝ),
  PlaneWave.Packed.Mix u e a f → PlaneWave.Packed.Mix u e (r * a) fun j v => r * f j v
```

### 698 · `PlaneWave.Packed.shift_mix`

```lean
@PlaneWave.Packed.shift_mix : ∀ {u : ℝ} {e : Fin 4 → ℝ} {t : ℕ → ℕ → ℝ} {w : Fin 4 → Bool → ℕ → ℕ → ℝ},
  (∀ (k l : ℕ), PlaneWave.Packed.Mix u e (t k l) fun j v => w j v k l) →
    ∀ (r s z y : ℝ) (k l : ℕ),
      PlaneWave.Packed.Mix u e (PlaneWave.shiftMoment r s z y t k l) fun j v =>
        PlaneWave.shiftMoment r s z y (w j v) k l
```

### 699 · `PlaneWave.Packed.tab_mix`

```lean
@PlaneWave.Packed.tab_mix : ∀ {u : ℝ},
  0 ≤ u →
    ∀ (e : Fin 4 → ℝ) (n k l : ℕ),
      PlaneWave.Packed.Mix u e (PlaneWave.rationalTable u e n k l) fun j v => PlaneWave.Packed.T u j v n k l
```

### 700 · `PlaneWave.Packed.gauss_mix`

```lean
@PlaneWave.Packed.gauss_mix : ∀ {u : ℝ},
  0 ≤ u →
    ∀ (e : Fin 4 → ℝ) (s : ℝ) (n : ℕ),
      PlaneWave.Packed.Mix u e (PlaneWave.rationalGaussian s u e n) fun j v => PlaneWave.Packed.G u s j v n
```

### 701 · `PlaneWave.Packed.cleared`

```lean
@PlaneWave.Packed.cleared : ∀ {u : ℝ},
  0 ≤ u →
    ∀ (s p q r t : ℝ) (e : Fin 4 → ℝ),
      PlaneWave.commonDen u * PlaneWave.gapRow s u (PlaneWave.rationalGaussian s u e) p q r t =
        PlaneWave.Packed.mainRow s u p q r t + ∑ j, e j * PlaneWave.Packed.coeffRow s u p q r t j true
```

### 702 · `PlaneWave.Packed.same_eq`

```lean
@PlaneWave.Packed.same_eq : ∀ {u a b : ℝ} {v w : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds u v a → PlaneWave.Packed.Holds u w b → PlaneWave.Packed.same v w = true → a = b
```

### 703 · `PlaneWave.Packed.poly_h`

```lean
PlaneWave.Packed.poly_h : ∀ (u : ℝ) (l : List ℕ) {d : ℕ},
  0 < d → PlaneWave.Packed.Holds u (PlaneWave.Packed.poly l d) (PlaneWave.coeffSum (PlaneWave.Packed.listQ d l) u)
```

### 704 · `PlaneWave.Packed.Block.holds`

```lean
PlaneWave.Packed.Block.holds : ∀ (u : ℝ) (w : PlaneWave.Packed.Block) (j : ℕ) (h : w.ok = true),
  PlaneWave.Packed.Holds u (w.pack j) (PlaneWave.squareBlock (w.toW h) j u)
```

### 705 · `PlaneWave.Packed.Matches.comp_h`

```lean
@PlaneWave.Packed.Matches.comp_h : ∀ {a : PlaneWave.Packed.Params} {s p q r t : ℝ},
  PlaneWave.Packed.Matches a s p q r t →
    ∀ (u : ℝ) (j : Fin 4) (v : Bool),
      PlaneWave.Packed.Holds u (PlaneWave.Packed.comp a j v) (PlaneWave.Packed.coeffRow s u p q r t j v)
```

### 706 · `PlaneWave.Packed.Matches.const_h`

```lean
@PlaneWave.Packed.Matches.const_h : ∀ {a : PlaneWave.Packed.Params} {s p q r t : ℝ},
  PlaneWave.Packed.Matches a s p q r t →
    ∀ (u : ℝ), PlaneWave.Packed.Holds u (PlaneWave.Packed.const a) (PlaneWave.Packed.mainRow s u p q r t)
```

### 707 · `PlaneWave.Packed.sound`

```lean
@PlaneWave.Packed.sound : ∀ {a : PlaneWave.Packed.Params} {s p q r t : ℝ} {R S : ℕ},
  PlaneWave.Packed.check a R S = true → PlaneWave.Packed.Matches a s p q r t → PlaneWave.rowIdentity s p q r t
```

## [Batch0.lean](formal/Batch0.lean)

### 708 · `PlaneWave.Packed.test00`

```lean
PlaneWave.Packed.test00 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 2913 12500,
      b :=
        PlaneWave.Packed.frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
          14554761173271265022462803575074679290924072265625000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 0 1, z2 := PlaneWave.Packed.frac 0 1, z3 := PlaneWave.Packed.frac 0 1,
      z4 := PlaneWave.Packed.frac 0 1 }
    125087 447768 =
  true
```

### 709 · `PlaneWave.Packed.test01`

```lean
PlaneWave.Packed.test01 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 2913 12500,
      b :=
        PlaneWave.Packed.frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
          14554761173271265022462803575074679290924072265625000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 1 800, z2 := PlaneWave.Packed.frac 0 1, z3 := PlaneWave.Packed.frac 0 1,
      z4 := PlaneWave.Packed.frac 0 1 }
    124871 447760 =
  true
```

### 710 · `PlaneWave.Packed.test02`

```lean
PlaneWave.Packed.test02 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 2913 12500,
      b :=
        PlaneWave.Packed.frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
          14554761173271265022462803575074679290924072265625000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 1 400, z2 := PlaneWave.Packed.frac 1 240000, z3 := PlaneWave.Packed.frac 0 1,
      z4 := PlaneWave.Packed.frac 0 1 }
    124657 447752 =
  true
```

### 711 · `PlaneWave.Packed.test03`

```lean
PlaneWave.Packed.test03 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 2913 12500,
      b :=
        PlaneWave.Packed.frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
          14554761173271265022462803575074679290924072265625000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 3 800, z2 := PlaneWave.Packed.frac 1 80000, z3 := PlaneWave.Packed.frac 1 32000000,
      z4 := PlaneWave.Packed.frac 0 1 }
    124444 447744 =
  true
```

### 712 · `PlaneWave.Packed.test04`

```lean
PlaneWave.Packed.test04 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 2913 12500,
      b :=
        PlaneWave.Packed.frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
          14554761173271265022462803575074679290924072265625000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 1 200, z2 := PlaneWave.Packed.frac 1 40000, z3 := PlaneWave.Packed.frac 1 8000000,
      z4 := PlaneWave.Packed.frac 1 1600000000 }
    124234 447735 =
  true
```

## [Row10.lean](formal/Row10.lean)

### 713 · `PlaneWave.Packed.test10`

```lean
PlaneWave.Packed.test10 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23367 100000,
      b :=
        PlaneWave.Packed.frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
          15651408943007456829094169860810330525903360000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 1 200, z2 := PlaneWave.Packed.frac 1 40000, z3 := PlaneWave.Packed.frac 1 8000000,
      z4 := PlaneWave.Packed.frac 1 1600000000 }
    124205 447742 =
  true
```

## [Row11.lean](formal/Row11.lean)

### 714 · `PlaneWave.Packed.test11`

```lean
PlaneWave.Packed.test11 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23367 100000,
      b :=
        PlaneWave.Packed.frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
          15651408943007456829094169860810330525903360000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 7 1000, z2 := PlaneWave.Packed.frac 9 200000, z3 := PlaneWave.Packed.frac 11 40000000,
      z4 := PlaneWave.Packed.frac 13 8000000000 }
    123879 447729 =
  true
```

## [Row12.lean](formal/Row12.lean)

### 715 · `PlaneWave.Packed.test12`

```lean
PlaneWave.Packed.test12 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23367 100000,
      b :=
        PlaneWave.Packed.frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
          15651408943007456829094169860810330525903360000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 9 1000, z2 := PlaneWave.Packed.frac 227 3000000,
      z3 := PlaneWave.Packed.frac 117 200000000, z4 := PlaneWave.Packed.frac 169 40000000000 }
    123555 447715 =
  true
```

## [Row13.lean](formal/Row13.lean)

### 716 · `PlaneWave.Packed.test13`

```lean
PlaneWave.Packed.test13 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23367 100000,
      b :=
        PlaneWave.Packed.frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
          15651408943007456829094169860810330525903360000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 11 1000, z2 := PlaneWave.Packed.frac 117 1000000,
      z3 := PlaneWave.Packed.frac 1183 1000000000, z4 := PlaneWave.Packed.frac 2197 200000000000 }
    123232 447699 =
  true
```

## [Row14.lean](formal/Row14.lean)

### 717 · `PlaneWave.Packed.test14`

```lean
PlaneWave.Packed.test14 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23367 100000,
      b :=
        PlaneWave.Packed.frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
          15651408943007456829094169860810330525903360000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 13 1000, z2 := PlaneWave.Packed.frac 169 1000000,
      z3 := PlaneWave.Packed.frac 2197 1000000000, z4 := PlaneWave.Packed.frac 28561 1000000000000 }
    122908 447683 =
  true
```

## [Row20.lean](formal/Row20.lean)

### 718 · `PlaneWave.Packed.test20`

```lean
PlaneWave.Packed.test20 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 5859 25000,
      b :=
        PlaneWave.Packed.frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
          14950758160633565633649805875947468040976562500000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 13 1000, z2 := PlaneWave.Packed.frac 169 1000000,
      z3 := PlaneWave.Packed.frac 2197 1000000000, z4 := PlaneWave.Packed.frac 28561 1000000000000 }
    122892 447691 =
  true
```

## [Row21.lean](formal/Row21.lean)

### 719 · `PlaneWave.Packed.test21`

```lean
PlaneWave.Packed.test21 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 5859 25000,
      b :=
        PlaneWave.Packed.frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
          14950758160633565633649805875947468040976562500000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 3 200, z2 := PlaneWave.Packed.frac 221 1000000,
      z3 := PlaneWave.Packed.frac 3211 1000000000, z4 := PlaneWave.Packed.frac 46137 1000000000000 }
    122576 447674 =
  true
```

## [Row22.lean](formal/Row22.lean)

### 720 · `PlaneWave.Packed.test22`

```lean
PlaneWave.Packed.test22 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 5859 25000,
      b :=
        PlaneWave.Packed.frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
          14950758160633565633649805875947468040976562500000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 17 1000, z2 := PlaneWave.Packed.frac 851 3000000,
      z3 := PlaneWave.Packed.frac 4641 1000000000, z4 := PlaneWave.Packed.frac 74529 1000000000000 }
    122257 447657 =
  true
```

## [Row23.lean](formal/Row23.lean)

### 721 · `PlaneWave.Packed.test23`

```lean
PlaneWave.Packed.test23 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 5859 25000,
      b :=
        PlaneWave.Packed.frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
          14950758160633565633649805875947468040976562500000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 19 1000, z2 := PlaneWave.Packed.frac 357 1000000,
      z3 := PlaneWave.Packed.frac 1323 200000000, z4 := PlaneWave.Packed.frac 120393 1000000000000 }
    121931 447638 =
  true
```

## [Row24.lean](formal/Row24.lean)

### 722 · `PlaneWave.Packed.test24`

```lean
PlaneWave.Packed.test24 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 5859 25000,
      b :=
        PlaneWave.Packed.frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
          14950758160633565633649805875947468040976562500000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 21 1000, z2 := PlaneWave.Packed.frac 441 1000000,
      z3 := PlaneWave.Packed.frac 9261 1000000000, z4 := PlaneWave.Packed.frac 194481 1000000000000 }
    121595 447617 =
  true
```

## [Row31.lean](formal/Row31.lean)

### 723 · `PlaneWave.Packed.test31`

```lean
PlaneWave.Packed.test31 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23493 100000,
      b :=
        PlaneWave.Packed.frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
          15698167514972887137321704176766884700469760000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 87 4000, z2 := PlaneWave.Packed.frac 189 400000,
      z3 := PlaneWave.Packed.frac 41013 4000000000, z4 := PlaneWave.Packed.frac 27783 125000000000 }
    121467 447616 =
  true
```

## [Row32.lean](formal/Row32.lean)

### 724 · `PlaneWave.Packed.test32`

```lean
PlaneWave.Packed.test32 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23493 100000,
      b :=
        PlaneWave.Packed.frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
          15698167514972887137321704176766884700469760000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 9 400, z2 := PlaneWave.Packed.frac 1011 2000000,
      z3 := PlaneWave.Packed.frac 567 50000000, z4 := PlaneWave.Packed.frac 3969 15625000000 }
    121340 447608 =
  true
```

## [Row33.lean](formal/Row33.lean)

### 725 · `PlaneWave.Packed.test33`

```lean
PlaneWave.Packed.test33 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23493 100000,
      b :=
        PlaneWave.Packed.frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
          15698167514972887137321704176766884700469760000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 93 4000, z2 := PlaneWave.Packed.frac 27 50000,
      z3 := PlaneWave.Packed.frac 783 62500000, z4 := PlaneWave.Packed.frac 567 1953125000 }
    121211 447600 =
  true
```

## [Row34.lean](formal/Row34.lean)

### 726 · `PlaneWave.Packed.test34`

```lean
PlaneWave.Packed.test34 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23493 100000,
      b :=
        PlaneWave.Packed.frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
          15698167514972887137321704176766884700469760000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 3 125, z2 := PlaneWave.Packed.frac 9 15625, z3 := PlaneWave.Packed.frac 27 1953125,
      z4 := PlaneWave.Packed.frac 81 244140625 }
    121080 447591 =
  true
```

## [Batch3.lean](formal/Batch3.lean)

### 727 · `PlaneWave.Packed.test30`

```lean
PlaneWave.Packed.test30 : PlaneWave.Packed.check
    { s := PlaneWave.Packed.frac 23493 100000,
      b :=
        PlaneWave.Packed.frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
          15698167514972887137321704176766884700469760000000000000000000000000000000000000000000,
      z1 := PlaneWave.Packed.frac 21 1000, z2 := PlaneWave.Packed.frac 441 1000000,
      z3 := PlaneWave.Packed.frac 9261 1000000000, z4 := PlaneWave.Packed.frac 194481 1000000000000 }
    121591 447624 =
  true
```

## [HighClosed.lean](formal/HighClosed.lean)

### 728 · `PlaneWave.packed_frac`

```lean
@PlaneWave.packed_frac : ∀ {p q : ℕ} {z : ℝ},
  0 < q → z = ↑p / ↑q → ∀ (u : ℝ), PlaneWave.Packed.Holds u (PlaneWave.Packed.frac p q) z
```

### 729 · `PlaneWave.normal_0`

```lean
PlaneWave.normal_0 : ∀ (u : ℝ),
  PlaneWave.Packed.Holds u
    (PlaneWave.Packed.frac 90069743309022381472450740021395226281180691966780896853131095041138139787661
      14554761173271265022462803575074679290924072265625000000000000000000000000000)
    (PlaneWave.normCut 0.23304)
```

### 730 · `PlaneWave.normal_1`

```lean
PlaneWave.normal_1 : ∀ (u : ℝ),
  PlaneWave.Packed.Holds u
    (PlaneWave.Packed.frac 96772598004094567816300462096260555743838953393616797604841661198053094150373864735561
      15651408943007456829094169860810330525903360000000000000000000000000000000000000000000)
    (PlaneWave.normCut 0.23367)
```

### 731 · `PlaneWave.normal_2`

```lean
PlaneWave.normal_2 : ∀ (u : ℝ),
  PlaneWave.Packed.Holds u
    (PlaneWave.Packed.frac 92353243006452559751157699089496267974224973546663413207257309733017994550740089
      14950758160633565633649805875947468040976562500000000000000000000000000000000000)
    (PlaneWave.normCut 0.23436)
```

### 732 · `PlaneWave.normal_3`

```lean
PlaneWave.normal_3 : ∀ (u : ℝ),
  PlaneWave.Packed.Holds u
    (PlaneWave.Packed.frac 96894608327942325177201143309664748574116279481239855974391209959596012637329620439761
      15698167514972887137321704176766884700469760000000000000000000000000000000000000000000)
    (PlaneWave.normCut 0.23493)
```

### 733 · `PlaneWave.global_done`

```lean
PlaneWave.global_done : PlaneWave.globalIdentities
```

### 734 · `PlaneWave.lens_high`

```lean
@PlaneWave.lens_high : ∀ {d : ℕ}, 42 ≤ d → PlaneWave.LensEstimate d
```

### 735 · `PlaneWave.count_high`

```lean
@PlaneWave.count_high : ∀ {d : ℕ},
  42 ≤ d →
    ∀ {Ω : Set (PlaneWave.E d)},
      PlaneWave.Admissible Ω →
        ∀ {R : ℝ}, 0 < R → 3617 / 5000 * (PlaneWave.weyl Ω * R ^ d) < ↑(PlaneWave.neumannCount Ω R)
```

### 736 · `PlaneWave.trace_high`

```lean
@PlaneWave.trace_high : ∀ {d : ℕ},
  42 ≤ d → ∀ {Ω : Set (PlaneWave.E d)}, PlaneWave.Admissible Ω → 3617 / 5000 < PlaneWave.bestRatio Ω
```

### 737 · `PlaneWave.both_after_high`

```lean
PlaneWave.both_after_high : (∀ (d : ℕ), 4 ≤ d → d ≤ 41 → PlaneWave.Covered (PlaneWave.scalarTest d) 0 ↑d) →
  (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
    PlaneWave.SoftRadial → Upper.witnessBound → PlaneWave.CountingClaim ∧ PlaneWave.TraceClaim
```

## [FinitePolynomial.lean](formal/FinitePolynomial.lean)

### 738 · `PlaneWave.lenses_of_polynomials`

```lean
PlaneWave.lenses_of_polynomials : PlaneWave.middleAlgebra → ∀ (d : ℕ), 2 ≤ d → PlaneWave.LensEstimate d
```

### 739 · `PlaneWave.lower_of_polynomials`

```lean
PlaneWave.lower_of_polynomials : PlaneWave.middleAlgebra →
  PlaneWave.CountingClaim ∧ 3617 / 5000 ≤ PlaneWave.traceConstant
```

### 740 · `PlaneWave.both_of_polynomials`

```lean
PlaneWave.both_of_polynomials : PlaneWave.middleAlgebra →
  (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
    PlaneWave.SoftRadial → Upper.witnessBound → PlaneWave.CountingClaim ∧ PlaneWave.TraceClaim
```

## [Widen.lean](formal/Widen.lean)

### 741 · `PlaneWave.Projective.move_ok`

```lean
PlaneWave.Projective.move_ok : ∀ (S B k z : ℕ) (u : ℝ),
  ∃ a,
    PlaneWave.Projective.D S u z (PlaneWave.Projective.weight S k z) a ∧
      PlaneWave.Projective.D B u (PlaneWave.Projective.move S B k z) (PlaneWave.Projective.weight S k z) a
```

### 742 · `PlaneWave.Projective.expand_ok`

```lean
@PlaneWave.Projective.expand_ok : ∀ {S B : ℕ} {u h : ℝ} {f g : PlaneWave.Projective.F} (k : ℕ),
  PlaneWave.Projective.Eval S u f h →
    PlaneWave.Projective.Eval B u g h → PlaneWave.Projective.Eval B u (PlaneWave.Projective.expand S B k f g) h
```

### 743 · `PlaneWave.Projective.wide_ok`

```lean
@PlaneWave.Projective.wide_ok : ∀ {S B d : ℕ} {i : PlaneWave.Projective.Input},
  2 ≤ d →
    d ≤ 41 →
      0 < i.bot →
        PlaneWave.capFactor (d - 2) (PlaneWave.capLength d) < 1 →
          ∀ {u : ℝ},
            0 ≤ u →
              PlaneWave.Projective.Eval B u (PlaneWave.Projective.wide S B d i.root i.ceiling)
                (PlaneWave.polyGap d (PlaneWave.Projective.rootValue i) (PlaneWave.Projective.ceilingValue i)
                  (u / (1 + u)))
```

## [SquareSound.lean](formal/SquareSound.lean)

### 744 · `PlaneWave.Projective.valid_ok`

```lean
@PlaneWave.Projective.valid_ok : ∀ {B : ℕ} {u a : ℝ} {v : PlaneWave.Packed.P} {p : PlaneWave.Projective.Pivot}
  {w : PlaneWave.Projective.Witness},
  0 ≤ u → PlaneWave.Projective.Holds B u v a → ∀ (k : ℕ), PlaneWave.Projective.valid B k p v w = true → 0 < a
```

### 745 · `PlaneWave.Projective.square_sound`

```lean
@PlaneWave.Projective.square_sound : ∀ {d bits : ℕ} {i : PlaneWave.Projective.Input} {p : PlaneWave.Projective.Pivot},
  2 ≤ d → d ≤ 41 → PlaneWave.Projective.squareCheck d bits i p = true → PlaneWave.finiteAlgebra d
```

## [Dim04.lean](formal/Dim04.lean)

### 746 · `PlaneWave.Projective.pass04`

```lean
PlaneWave.Projective.pass04 : PlaneWave.Projective.check 4
    { bits := 8192, depth := 9, top := 13496630625000001, bot := 10000000000000000, mag := 18 } =
  true
```

## [Dim05.lean](formal/Dim05.lean)

### 747 · `PlaneWave.Projective.pass05`

```lean
PlaneWave.Projective.pass05 : PlaneWave.Projective.check 5
    { bits := 8192, depth := 9, top := 13441886099579661, bot := 10000000000000000, mag := 22 } =
  true
```

## [Dim06.lean](formal/Dim06.lean)

### 748 · `PlaneWave.Projective.pass06`

```lean
PlaneWave.Projective.pass06 : PlaneWave.Projective.check 6
    { bits := 8192, depth := 9, top := 13402982352085049, bot := 10000000000000000, mag := 26 } =
  true
```

## [Dim07.lean](formal/Dim07.lean)

### 749 · `PlaneWave.Projective.pass07`

```lean
PlaneWave.Projective.pass07 : PlaneWave.Projective.check 7
    { bits := 8192, depth := 9, top := 6686996346369777, bot := 5000000000000000, mag := 29 } =
  true
```

## [Dim08.lean](formal/Dim08.lean)

### 750 · `PlaneWave.Projective.pass08`

```lean
PlaneWave.Projective.pass08 : PlaneWave.Projective.check 8
    { bits := 8192, depth := 9, top := 3337896483725403, bot := 2500000000000000, mag := 33 } =
  true
```

## [Dim09.lean](formal/Dim09.lean)

### 751 · `PlaneWave.Projective.pass09`

```lean
PlaneWave.Projective.pass09 : PlaneWave.Projective.check 9
    { bits := 10240, depth := 9, top := 1666720207525107, bot := 1250000000000000, mag := 37 } =
  true
```

## [Dim10.lean](formal/Dim10.lean)

### 752 · `PlaneWave.Projective.pass10`

```lean
PlaneWave.Projective.pass10 : PlaneWave.Projective.check 10
    { bits := 10240, depth := 9, top := 13319250917292991, bot := 10000000000000000, mag := 41 } =
  true
```

## [Dim11.lean](formal/Dim11.lean)

### 753 · `PlaneWave.Projective.pass11`

```lean
PlaneWave.Projective.pass11 : PlaneWave.Projective.check 11
    { bits := 10240, depth := 9, top := 6653605837075427, bot := 5000000000000000, mag := 44 } =
  true
```

## [Dim12.lean](formal/Dim12.lean)

### 754 · `PlaneWave.Projective.pass12`

```lean
PlaneWave.Projective.pass12 : PlaneWave.Projective.check 12
    { bits := 10240, depth := 9, top := 13297063943368857, bot := 10000000000000000, mag := 48 } =
  true
```

## [Dim13.lean](formal/Dim13.lean)

### 755 · `PlaneWave.Projective.pass13`

```lean
PlaneWave.Projective.pass13 : PlaneWave.Projective.check 13
    { bits := 10240, depth := 9, top := 2657679107186903, bot := 2000000000000000, mag := 51 } =
  true
```

## [Dim14.lean](formal/Dim14.lean)

### 756 · `PlaneWave.Projective.pass14`

```lean
PlaneWave.Projective.pass14 : PlaneWave.Projective.check 14
    { bits := 10240, depth := 9, top := 13280905633544367, bot := 10000000000000000, mag := 55 } =
  true
```

## [Dim15.lean](formal/Dim15.lean)

### 757 · `PlaneWave.Projective.pass15`

```lean
PlaneWave.Projective.pass15 : PlaneWave.Projective.check 15
    { bits := 10240, depth := 9, top := 13274369638322233, bot := 10000000000000000, mag := 59 } =
  true
```

## [Dim16.lean](formal/Dim16.lean)

### 758 · `PlaneWave.Projective.pass16`

```lean
PlaneWave.Projective.pass16 : PlaneWave.Projective.check 16
    { bits := 11264, depth := 9, top := 3317154129070567, bot := 2500000000000000, mag := 62 } =
  true
```

## [Dim17.lean](formal/Dim17.lean)

### 759 · `PlaneWave.Projective.pass17`

```lean
PlaneWave.Projective.pass17 : PlaneWave.Projective.check 17
    { bits := 10240, depth := 9, top := 828969609633433, bot := 625000000000000, mag := 66 } =
  true
```

## [Dim18.lean](formal/Dim18.lean)

### 760 · `PlaneWave.Projective.pass18`

```lean
PlaneWave.Projective.pass18 : PlaneWave.Projective.check 18
    { bits := 11008, depth := 9, top := 13258957108262351, bot := 10000000000000000, mag := 69 } =
  true
```

## [Dim19.lean](formal/Dim19.lean)

### 761 · `PlaneWave.Projective.pass19`

```lean
PlaneWave.Projective.pass19 : PlaneWave.Projective.check 19
    { bits := 10752, depth := 9, top := 3313715864333097, bot := 2500000000000000, mag := 73 } =
  true
```

## [Dim20.lean](formal/Dim20.lean)

### 762 · `PlaneWave.Projective.pass20`

```lean
PlaneWave.Projective.pass20 : PlaneWave.Projective.squareCheck 20 3072
    { bits := 12032, depth := 9, top := 828197857274121, bot := 625000000000000, mag := 76 }
    { j := 151, r := 1, q := 2 } =
  true
```

## [Dim21.lean](formal/Dim21.lean)

### 763 · `PlaneWave.Projective.pass21`

```lean
PlaneWave.Projective.pass21 : PlaneWave.Projective.squareCheck 21 3072
    { bits := 11520, depth := 9, top := 827988071959461, bot := 625000000000000, mag := 80 }
    { j := 133, r := 1, q := 2 } =
  true
```

## [Dim22.lean](formal/Dim22.lean)

### 764 · `PlaneWave.Projective.pass22`

```lean
PlaneWave.Projective.pass22 : PlaneWave.Projective.squareCheck 22 3200
    { bits := 12800, depth := 9, top := 13244748664311983, bot := 10000000000000000, mag := 83 }
    { j := 157, r := 1, q := 2 } =
  true
```

## [Dim23.lean](formal/Dim23.lean)

### 765 · `PlaneWave.Projective.pass23`

```lean
PlaneWave.Projective.pass23 : PlaneWave.Projective.squareCheck 23 3200
    { bits := 12544, depth := 9, top := 3310486691009551, bot := 2500000000000000, mag := 87 }
    { j := 94, r := 1, q := 3 } =
  true
```

## [Dim24.lean](formal/Dim24.lean)

### 766 · `PlaneWave.Projective.pass24`

```lean
PlaneWave.Projective.pass24 : PlaneWave.Projective.squareCheck 24 3328
    { bits := 13568, depth := 9, top := 2647874405658913, bot := 2000000000000000, mag := 90 }
    { j := 117, r := 1, q := 3 } =
  true
```

## [Dim25.lean](formal/Dim25.lean)

### 767 · `PlaneWave.Projective.pass25`

```lean
PlaneWave.Projective.pass25 : PlaneWave.Projective.squareCheck 25 3328
    { bits := 13312, depth := 9, top := 330924948109941, bot := 250000000000000, mag := 94 }
    { j := 111, r := 1, q := 3 } =
  true
```

## [Dim26.lean](formal/Dim26.lean)

### 768 · `PlaneWave.Projective.pass26`

```lean
PlaneWave.Projective.pass26 : PlaneWave.Projective.squareCheck 26 3456
    { bits := 14336, depth := 9, top := 13234801894356413, bot := 10000000000000000, mag := 97 }
    { j := 135, r := 1, q := 3 } =
  true
```

## [Dim27.lean](formal/Dim27.lean)

### 769 · `PlaneWave.Projective.pass27`

```lean
PlaneWave.Projective.pass27 : PlaneWave.Projective.squareCheck 27 3456
    { bits := 13824, depth := 9, top := 13232764637889109, bot := 10000000000000000, mag := 101 }
    { j := 124, r := 1, q := 3 } =
  true
```

## [Dim28.lean](formal/Dim28.lean)

### 770 · `PlaneWave.Projective.pass28`

```lean
PlaneWave.Projective.pass28 : PlaneWave.Projective.squareCheck 28 3584
    { bits := 15616, depth := 10, top := 661543477257541, bot := 500000000000000, mag := 104 }
    { j := 101, r := 2, q := 7 } =
  true
```

## [Dim29.lean](formal/Dim29.lean)

### 771 · `PlaneWave.Projective.pass29`

```lean
PlaneWave.Projective.pass29 : PlaneWave.Projective.squareCheck 29 3712
    { bits := 15104, depth := 9, top := 2645820448789481, bot := 2000000000000000, mag := 107 }
    { j := 90, r := 2, q := 7 } =
  true
```

## [Dim30.lean](formal/Dim30.lean)

### 772 · `PlaneWave.Projective.pass30`

```lean
PlaneWave.Projective.pass30 : PlaneWave.Projective.squareCheck 30 3712
    { bits := 16128, depth := 10, top := 6613725117684961, bot := 5000000000000000, mag := 111 }
    { j := 111, r := 2, q := 7 } =
  true
```

## [Dim31.lean](formal/Dim31.lean)

### 773 · `PlaneWave.Projective.pass31`

```lean
PlaneWave.Projective.pass31 : PlaneWave.Projective.squareCheck 31 3840
    { bits := 15616, depth := 9, top := 661295129917461, bot := 500000000000000, mag := 114 }
    { j := 110, r := 2, q := 7 } =
  true
```

## [Dim32.lean](formal/Dim32.lean)

### 774 · `PlaneWave.Projective.pass32`

```lean
PlaneWave.Projective.pass32 : PlaneWave.Projective.squareCheck 32 3968
    { bits := 17152, depth := 10, top := 6612224874196511, bot := 5000000000000000, mag := 118 }
    { j := 140, r := 2, q := 7 } =
  true
```

## [Dim33.lean](formal/Dim33.lean)

### 775 · `PlaneWave.Projective.pass33`

```lean
PlaneWave.Projective.pass33 : PlaneWave.Projective.squareCheck 33 4352
    { bits := 17408, depth := 9, top := 13214398838032669, bot := 10000000000000000, mag := 121 }
    { j := 126, r := 2, q := 7 } =
  true
```

## [Dim34.lean](formal/Dim34.lean)

### 776 · `PlaneWave.Projective.pass34`

```lean
PlaneWave.Projective.pass34 : PlaneWave.Projective.squareCheck 34 4480
    { bits := 18688, depth := 10, top := 3303259541251401, bot := 2500000000000000, mag := 125 }
    { j := 101, r := 1, q := 4 } =
  true
```

## [Dim35.lean](formal/Dim35.lean)

### 777 · `PlaneWave.Projective.pass35`

```lean
PlaneWave.Projective.pass35 : PlaneWave.Projective.squareCheck 35 4480
    { bits := 17920, depth := 10, top := 2642350770190023, bot := 2000000000000000, mag := 128 }
    { j := 89, r := 1, q := 4 } =
  true
```

## [Dim36.lean](formal/Dim36.lean)

### 778 · `PlaneWave.Projective.pass36`

```lean
PlaneWave.Projective.pass36 : PlaneWave.Projective.squareCheck 36 4608
    { bits := 19200, depth := 10, top := 13210539645444859, bot := 10000000000000000, mag := 132 }
    { j := 106, r := 1, q := 4 } =
  true
```

## [Dim37.lean](formal/Dim37.lean)

### 779 · `PlaneWave.Projective.pass37`

```lean
PlaneWave.Projective.pass37 : PlaneWave.Projective.squareCheck 37 4736
    { bits := 18688, depth := 10, top := 13209389961933741, bot := 10000000000000000, mag := 135 }
    { j := 101, r := 1, q := 4 } =
  true
```

## [Dim38.lean](formal/Dim38.lean)

### 780 · `PlaneWave.Projective.pass38`

```lean
PlaneWave.Projective.pass38 : PlaneWave.Projective.squareCheck 38 4864
    { bits := 19968, depth := 10, top := 6604149895946227, bot := 5000000000000000, mag := 139 }
    { j := 127, r := 1, q := 4 } =
  true
```

## [Dim39.lean](formal/Dim39.lean)

### 781 · `PlaneWave.Projective.pass39`

```lean
PlaneWave.Projective.pass39 : PlaneWave.Projective.squareCheck 39 4864
    { bits := 19200, depth := 10, top := 3301816157993251, bot := 2500000000000000, mag := 142 }
    { j := 131, r := 1, q := 4 } =
  true
```

## [Dim40.lean](formal/Dim40.lean)

### 782 · `PlaneWave.Projective.pass40`

```lean
PlaneWave.Projective.pass40 : PlaneWave.Projective.squareCheck 40 4992
    { bits := 22528, depth := 10, top := 13206280421893807, bot := 10000000000000000, mag := 145 }
    { j := 105, r := 5, q := 21 } =
  true
```

## [Dim41.lean](formal/Dim41.lean)

### 783 · `PlaneWave.Projective.pass41`

```lean
PlaneWave.Projective.pass41 : PlaneWave.Projective.squareCheck 41 4992
    { bits := 21248, depth := 10, top := 6602671745635563, bot := 5000000000000000, mag := 149 }
    { j := 90, r := 4, q := 17 } =
  true
```

## [LowerClosed.lean](formal/LowerClosed.lean)

### 784 · `PlaneWave.middle_done`

```lean
PlaneWave.middle_done : PlaneWave.middleAlgebra
```

### 785 · `PlaneWave.count_all`

```lean
PlaneWave.count_all : PlaneWave.CountingClaim
```

### 786 · `PlaneWave.trace_lower`

```lean
PlaneWave.trace_lower : 3617 / 5000 ≤ PlaneWave.traceConstant
```

### 787 · `PlaneWave.trace_all`

```lean
@PlaneWave.trace_all : ∀ {d : ℕ},
  2 ≤ d → ∀ {Ω : Set (PlaneWave.E d)}, PlaneWave.Admissible Ω → 3617 / 5000 < PlaneWave.bestRatio Ω
```

### 788 · `PlaneWave.trace_of_upper`

```lean
PlaneWave.trace_of_upper : (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
  PlaneWave.SoftRadial → Upper.witnessBound → PlaneWave.TraceClaim
```

## [NoiseWindow.lean](formal/NoiseWindow.lean)

### 789 · `PlaneWave.freq_finite`

```lean
PlaneWave.freq_finite : ∀ (d : ℕ), MeasureTheory.IsFiniteMeasure (PlaneWave.freqVol d)
```

### 790 · `PlaneWave.freq_ae`

```lean
PlaneWave.freq_ae : ∀ (d : ℕ), ∀ᵐ (x : PlaneWave.E d) ∂PlaneWave.freqVol d, ‖x‖ < 1
```

### 791 · `PlaneWave.noiseCut_range`

```lean
@PlaneWave.noiseCut_range : ∀ {d : ℕ} (n : ℕ) (z : PlaneWave.E d),
  0 ≤ PlaneWave.noiseCut n z ∧ PlaneWave.noiseCut n z ≤ PlaneWave.damp 1 z ∧ PlaneWave.damp 1 z ≤ 1
```

### 792 · `PlaneWave.damp_mass`

```lean
@PlaneWave.damp_mass : ∀ {d : ℕ} {a : ℝ}, 0 < a → ∫ (z : PlaneWave.E d), PlaneWave.damp a z = (Real.pi / a) ^ (↑d / 2)
```

### 793 · `PlaneWave.noise_limit`

```lean
PlaneWave.noise_limit : ∀ (d : ℕ), Filter.Tendsto (PlaneWave.noiseMass d) Filter.atTop (nhds (Real.pi ^ (↑d / 2)))
```

### 794 · `PlaneWave.scale_shift`

```lean
@PlaneWave.scale_shift : ∀ {d : ℕ} (f : PlaneWave.E d → ℝ) {v : ℝ},
  0 < v → ∀ (z : PlaneWave.E d), ∫ (x : PlaneWave.E d), f (v • x - z) = (v ^ d)⁻¹ * ∫ (x : PlaneWave.E d), f x
```

### 795 · `PlaneWave.stretch_pos`

```lean
@PlaneWave.stretch_pos : ∀ {n : ℕ}, 0 < n → 0 < PlaneWave.stretch n
```

### 796 · `PlaneWave.blur_near`

```lean
@PlaneWave.blur_near : ∀ {d n : ℕ},
  0 < n → ∀ {p x : PlaneWave.E d}, ‖p‖ < 1 → PlaneWave.blurDensity n p x ≠ 0 → ‖x‖ < 1 ∧ dist x p ≤ 2 / ↑n
```

### 797 · `PlaneWave.blur_unit`

```lean
@PlaneWave.blur_unit : ∀ {d n : ℕ},
  0 < n →
    0 < PlaneWave.noiseMass d n →
      ∀ {p : PlaneWave.E d}, ‖p‖ < 1 → ∫ (x : PlaneWave.E d), PlaneWave.blurDensity n p x ∂PlaneWave.freqVol d = 1
```

### 798 · `PlaneWave.blur_range`

```lean
@PlaneWave.blur_range : ∀ {d n : ℕ},
  0 < n →
    0 < PlaneWave.noiseMass d n →
      ∀ (p x : PlaneWave.E d),
        0 ≤ PlaneWave.blurDensity n p x ∧
          PlaneWave.blurDensity n p x ≤ PlaneWave.stretch n ^ d / PlaneWave.noiseMass d n
```

### 799 · `PlaneWave.blur_cont`

```lean
PlaneWave.blur_cont : ∀ (d n : ℕ), Continuous fun z => PlaneWave.blurDensity n z.1 z.2
```

## [NoiseOverlap.lean](formal/NoiseOverlap.lean)

### 800 · `PlaneWave.noiseLoss_limit`

```lean
PlaneWave.noiseLoss_limit : ∀ (d : ℕ), Filter.Tendsto (PlaneWave.noiseLoss d) Filter.atTop (nhds 1)
```

### 801 · `PlaneWave.blur_product`

```lean
@PlaneWave.blur_product : ∀ {d : ℕ} (u v : ℝ) (x p q : PlaneWave.E d),
  PlaneWave.damp 1 (v • x - u • p) * PlaneWave.damp 1 (v • x - u • q) =
    Real.exp (-(u ^ 2 * ‖p - q‖ ^ 2) / 2) * PlaneWave.damp 2 (v • x - (u / 2) • (p + q))
```

### 802 · `PlaneWave.gauss_factor`

```lean
PlaneWave.gauss_factor : ∀ (d : ℕ) {u : ℝ},
  0 < u →
    (Real.pi / (1 / (2 * u ^ 2))) ^ (↑d / 2) * (Real.pi ^ (↑d / 2)) ^ 2 =
      (2 * Real.pi) ^ d * u ^ d * (Real.pi / 2) ^ (↑d / 2)
```

### 803 · `PlaneWave.noise_factor`

```lean
@PlaneWave.noise_factor : ∀ {n : ℕ} (d : ℕ),
  0 < n →
    0 < PlaneWave.noiseMass d n →
      PlaneWave.ballVol d *
          ((PlaneWave.stretch n ^ d / PlaneWave.noiseMass d n) ^ 2 *
            ((PlaneWave.stretch n ^ d)⁻¹ * (Real.pi / 2) ^ (↑d / 2))) =
        PlaneWave.noiseLoss d n * PlaneWave.covScale d * (Real.pi / PlaneWave.heatTime n) ^ (↑d / 2)
```

### 804 · `PlaneWave.blur_overlap`

```lean
@PlaneWave.blur_overlap : ∀ {d n : ℕ},
  0 < n →
    0 < PlaneWave.noiseMass d n →
      ∀ (p q : PlaneWave.E d),
        PlaneWave.ballVol d *
            ∫ (x : PlaneWave.E d), PlaneWave.blurDensity n p x * PlaneWave.blurDensity n q x ∂PlaneWave.freqVol d ≤
          PlaneWave.noiseLoss d n * PlaneWave.covScale d *
            ((Real.pi / PlaneWave.heatTime n) ^ (↑d / 2) * Real.exp (-‖p - q‖ ^ 2 / (4 * PlaneWave.heatTime n)))
```

## [NoiseAverage.lean](formal/NoiseAverage.lean)

### 805 · `PlaneWave.blur_continuous`

```lean
@PlaneWave.blur_continuous : ∀ {d n : ℕ},
  0 < n →
    0 < PlaneWave.noiseMass d n →
      ∀ (μ : MeasureTheory.Measure (PlaneWave.E d)) [MeasureTheory.IsProbabilityMeasure μ],
        Continuous (PlaneWave.smoothDensity n μ)
```

### 806 · `PlaneWave.compact_average`

```lean
@PlaneWave.compact_average : ∀ {X : Type u_1} [inst : TopologicalSpace X] [inst_1 : MeasurableSpace X]
  [OpensMeasurableSpace X] {ν : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure ν] {S : Set X},
  IsCompact S → (∀ᵐ (p : X) ∂ν, p ∈ S) → ∀ {f : X → ℝ}, Continuous f → MeasureTheory.Integrable f ν
```

### 807 · `PlaneWave.freq_support`

```lean
@PlaneWave.freq_support : ∀ {d : ℕ} {ν : MeasureTheory.Measure (PlaneWave.E d)},
  (∀ᵐ (p : PlaneWave.E d) ∂ν, ‖p‖ < 1) → ∀ᵐ (p : PlaneWave.E d) ∂ν, p ∈ PlaneWave.freqClosed d
```

### 808 · `PlaneWave.pair_support`

```lean
@PlaneWave.pair_support : ∀ {X : Type u_1} {Y : Type u_2} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y]
  {ν : MeasureTheory.Measure X} {ρ : MeasureTheory.Measure Y} [MeasureTheory.SFinite ν] [MeasureTheory.SFinite ρ]
  {S : Set X} {T : Set Y}, (∀ᵐ (p : X) ∂ν, p ∈ S) → (∀ᵐ (p : Y) ∂ρ, p ∈ T) → ∀ᵐ (z : X × Y) ∂ν.prod ρ, z ∈ S ×ˢ T
```

### 809 · `PlaneWave.smooth_unit`

```lean
@PlaneWave.smooth_unit : ∀ {d n : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ],
  0 < n →
    0 < PlaneWave.noiseMass d n →
      (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
        ∫ (x : PlaneWave.E d), PlaneWave.smoothDensity n μ x ∂PlaneWave.freqVol d = 1
```

### 810 · `PlaneWave.smooth_outside`

```lean
@PlaneWave.smooth_outside : ∀ {d n : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)},
  0 < n → (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) → ∀ {x : PlaneWave.E d}, 1 ≤ ‖x‖ → PlaneWave.smoothDensity n μ x = 0
```

## [BlurForm.lean](formal/BlurForm.lean)

### 811 · `PlaneWave.mode_cont`

```lean
PlaneWave.mode_cont : ∀ (d : ℕ), Continuous PlaneWave.modeSum
```

### 812 · `PlaneWave.mode_mass`

```lean
@PlaneWave.mode_mass : ∀ {d : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)} [MeasureTheory.IsProbabilityMeasure μ],
  (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
    ∫ (z : PlaneWave.E d × PlaneWave.E d), PlaneWave.modeSum z ∂μ.prod μ = PlaneWave.firstThree μ
```

### 813 · `PlaneWave.smooth_square`

```lean
@PlaneWave.smooth_square : ∀ {d n : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  0 < n →
    0 < PlaneWave.noiseMass d n →
      (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
        PlaneWave.ballVol d * ∫ (x : PlaneWave.E d), PlaneWave.smoothDensity n μ x ^ 2 ∂PlaneWave.freqVol d ≤
          PlaneWave.noiseLoss d n * PlaneWave.pairHeat μ 1 (PlaneWave.heatTime n)
```

### 814 · `PlaneWave.smooth_modes`

```lean
@PlaneWave.smooth_modes : ∀ {d n : ℕ} {μ : MeasureTheory.Measure (PlaneWave.E d)}
  [MeasureTheory.IsProbabilityMeasure μ],
  0 < n →
    0 < PlaneWave.noiseMass d n →
      (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
        ∀ {ε : ℝ},
          (∀ x ∈ PlaneWave.freqClosed d ×ˢ PlaneWave.freqClosed d,
              ∀ y ∈ PlaneWave.freqClosed d ×ˢ PlaneWave.freqClosed d,
                dist x y ≤ 2 / ↑n → dist (PlaneWave.modeSum x) (PlaneWave.modeSum y) ≤ ε) →
            PlaneWave.densityModes (PlaneWave.smoothDensity n μ) ≤ PlaneWave.firstThree μ + ε
```

## [DensityTransfer.lean](formal/DensityTransfer.lean)

### 815 · `PlaneWave.smooth_reduction`

```lean
PlaneWave.smooth_reduction : ∀ (d : ℕ) [NeZero d] {ε : ℝ},
  0 < ε →
    ∃ a,
      0 < a ∧
        ∀ (μ : MeasureTheory.Measure (PlaneWave.E d)),
          MeasureTheory.IsProbabilityMeasure μ →
            (∀ᵐ (p : PlaneWave.E d) ∂μ, ‖p‖ < 1) →
              PlaneWave.softEnergy μ a ≤ 3 →
                ∃ g, PlaneWave.BallDensity g ∧ PlaneWave.densityEnergy g ≤ PlaneWave.softEnergy μ a + ε
```

### 816 · `PlaneWave.soft_of_density`

```lean
PlaneWave.soft_of_density : PlaneWave.DensityRadial → PlaneWave.SoftRadial
```

### 817 · `PlaneWave.trace_of_density`

```lean
PlaneWave.trace_of_density : (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
  PlaneWave.DensityRadial → Upper.witnessBound → PlaneWave.TraceClaim
```

## [AngularGamma.lean](formal/AngularGamma.lean)

### 818 · `Upper.ray_mass`

```lean
@Upper.ray_mass : ∀ {k b : ℝ},
  0 ≤ k → 0 < b → ∫ (u : ℝ) in Set.Ioi 0, Upper.gammaRay k b u = (1 / b) ^ (k + 1) * Real.Gamma (k + 1)
```

### 819 · `Upper.ray_int`

```lean
@Upper.ray_int : ∀ {k b : ℝ},
  0 ≤ k → 0 < b → MeasureTheory.IntegrableOn (Upper.gammaRay k b) (Set.Ioi 0) MeasureTheory.volume
```

### 820 · `Upper.ray_one`

```lean
@Upper.ray_one : ∀ {k : ℝ}, 0 ≤ k → ∫ (u : ℝ) in Set.Ioi 0, Upper.gammaRay k 1 u = Real.Gamma (k + 1)
```

### 821 · `Upper.angular_int`

```lean
@Upper.angular_int : ∀ {k a : ℝ},
  0 ≤ k →
    0 ≤ a →
      MeasureTheory.IntegrableOn (fun u => max 0 (1 - a * u) ^ k * Upper.gammaRay k 1 u) (Set.Ioi 0)
        MeasureTheory.volume
```

### 822 · `Upper.angular_range`

```lean
@Upper.angular_range : ∀ {k a : ℝ}, 0 ≤ k → 0 ≤ a → 0 ≤ Upper.angularFactor k a ∧ Upper.angularFactor k a ≤ 1
```

### 823 · `Upper.angular_upper`

```lean
@Upper.angular_upper : ∀ {k a : ℝ},
  0 ≤ k → 0 ≤ a → Upper.angularFactor k a ≤ Real.exp ((1 - (1 + a * k)) / (1 + a * k) * (k + 1))
```

### 824 · `Upper.tangent_cut`

```lean
@Upper.tangent_cut : ∀ {k b : ℝ}, 1 ≤ k → 0 < b → ∀ (x : ℝ), b ^ k * (1 + k * ((x - b) / b)) ≤ max 0 x ^ k
```

### 825 · `Upper.angular_lower`

```lean
@Upper.angular_lower : ∀ {k a : ℝ},
  1 ≤ k → 0 ≤ a → 0 < 1 - a * (k + 1) → Real.exp ((1 - (1 - a * (k + 1))⁻¹) * k) ≤ Upper.angularFactor k a
```

## [RadialLimit.lean](formal/RadialLimit.lean)

### 826 · `Upper.angular_limit`

```lean
@Upper.angular_limit : ∀ {ι : Type u_1} {l : Filter ι} {K A : ι → ℝ} {c : ℝ},
  (∀ᶠ (i : ι) in l, 1 ≤ K i) →
    (∀ᶠ (i : ι) in l, 0 ≤ A i) →
      Filter.Tendsto (fun i => A i * K i) l (nhds 0) →
        Filter.Tendsto (fun i => A i * (K i + 1)) l (nhds 0) →
          Filter.Tendsto (fun i => A i * K i * (K i + 1)) l (nhds c) →
            Filter.Tendsto (fun i => Upper.angularFactor (K i) (A i)) l (nhds (Real.exp (-c)))
```

### 827 · `Upper.degree_limit`

```lean
@Upper.degree_limit : ∀ {ι : Type u_1} {l : Filter ι} {D : ι → ℕ},
  Filter.Tendsto D l Filter.atTop → Filter.Tendsto (fun i => Upper.angularDegree (D i) / ↑(D i)) l (nhds (1 / 2))
```

### 828 · `Upper.scale_limit`

```lean
@Upper.scale_limit : ∀ {ι : Type u_1} {l : Filter ι} {D : ι → ℕ},
  Filter.Tendsto D l Filter.atTop →
    ∀ {B : ι → ℝ} {b : ℝ},
      0 < b →
        Filter.Tendsto B l (nhds b) →
          Filter.Tendsto (fun i => Upper.angularFactor (Upper.angularDegree (D i)) (B i / ↑(D i) ^ 2)) l
            (nhds (Real.exp (-(b / 4))))
```

### 829 · `Upper.radius_limit`

```lean
@Upper.radius_limit : ∀ {ι : Type u_1} {l : Filter ι} {D : ι → ℕ},
  Filter.Tendsto D l Filter.atTop →
    ∀ {f : ι → ℝ} {s : ℝ},
      Filter.Tendsto f l (nhds s) → Filter.Tendsto (fun i => Upper.shellRadius (D i) (f i)) l (nhds 1)
```

### 830 · `Upper.radial_limit`

```lean
@Upper.radial_limit : ∀ {ι : Type u_1} {l : Filter ι} {D : ι → ℕ} {y : ℝ},
  0 < y →
    Filter.Tendsto D l Filter.atTop →
      ∀ {Z : ι → Upper.Pair} {z : Upper.Pair},
        Filter.Tendsto Z l (nhds z) → Filter.Tendsto (fun i => Upper.radialG (D i) y (Z i)) l (nhds (Upper.G y z))
```

### 831 · `Upper.radial_uniform`

```lean
@Upper.radial_uniform : ∀ {y : ℝ} {W : Upper.Pair → ℝ},
  Continuous W →
    0 < y →
      TendstoUniformlyOn (fun d z => W z * Upper.radialG d y z) (fun z => W z * Upper.G y z) Filter.atTop
        (Upper.window ×ˢ Upper.window)
```

## [RadialNorm.lean](formal/RadialNorm.lean)

### 832 · `Upper.angular_measurable`

```lean
Upper.angular_measurable : ∀ (k : ℝ), Measurable (Upper.angularFactor k)
```

### 833 · `Upper.radial_measurable`

```lean
Upper.radial_measurable : ∀ (d : ℕ) (y : ℝ), Measurable (Upper.radialG d y)
```

### 834 · `Upper.window_l1`

```lean
@Upper.window_l1 : ∀ {f : ℝ → ℝ}, MeasureTheory.MemLp f 2 Upper.μ₁ → ∫ (s : ℝ), ‖f s‖ ∂Upper.μ₁ ≤ 4 * √(Upper.massSq f)
```

### 835 · `Upper.form_perturb`

```lean
@Upper.form_perturb : ∀ {k m : Upper.Pair → ℝ},
  Continuous k →
    Measurable m →
      ∀ {δ : ℝ},
        0 ≤ δ →
          (∀ z ∈ Upper.window ×ˢ Upper.window, dist (k z) (m z) < δ) →
            ∀ {f g : ℝ → ℝ},
              MeasureTheory.MemLp f 2 Upper.μ₁ →
                MeasureTheory.MemLp g 2 Upper.μ₁ →
                  |Upper.form m f g - Upper.form k f g| ≤ 16 * δ * (√(Upper.massSq f) * √(Upper.massSq g))
```

### 836 · `Upper.radial_operator_limit`

```lean
@Upper.radial_operator_limit : ∀ {W : Upper.Pair → ℝ},
  Continuous W →
    ∀ {y : ℝ},
      0 < y →
        ∀ {ε : ℝ},
          0 < ε →
            ∀ᶠ (d : ℕ) in Filter.atTop,
              ∀ (f g : ℝ → ℝ),
                MeasureTheory.MemLp f 2 Upper.μ₁ →
                  MeasureTheory.MemLp g 2 Upper.μ₁ →
                    |Upper.form (fun z => W z * Upper.radialG d y z) f g -
                          Upper.form (fun z => W z * Upper.G y z) f g| ≤
                      ε * (√(Upper.massSq f) * √(Upper.massSq g))
```

## [SphereRows.lean](formal/SphereRows.lean)

### 837 · `PlaneWave.turn_cont`

```lean
@PlaneWave.turn_cont : ∀ {d : ℕ} (e : PlaneWave.E d ≃ₗᵢ[ℝ] PlaneWave.E d), Continuous (PlaneWave.turn e)
```

### 838 · `PlaneWave.turn_preserving`

```lean
@PlaneWave.turn_preserving : ∀ {d : ℕ} (e : PlaneWave.E d ≃ₗᵢ[ℝ] PlaneWave.E d),
  MeasureTheory.MeasurePreserving (PlaneWave.turn e) (PlaneWave.surface d) (PlaneWave.surface d)
```

### 839 · `PlaneWave.shell_cont`

```lean
@PlaneWave.shell_cont : ∀ {d : ℕ} {F : ℝ → ℝ}, Continuous F → ∀ (r t : ℝ), Continuous (PlaneWave.shellPair r t F)
```

### 840 · `PlaneWave.shell_rows`

```lean
@PlaneWave.shell_rows : ∀ {d : ℕ} {F : ℝ → ℝ},
  Continuous F →
    ∀ (r t : ℝ) (p q : ↑(PlaneWave.Dir d)),
      ∫ (v : ↑(Metric.sphere 0 1)), PlaneWave.shellPair r t F (p, v) ∂PlaneWave.surface d =
        ∫ (v : ↑(Metric.sphere 0 1)), PlaneWave.shellPair r t F (q, v) ∂PlaneWave.surface d
```

## [SphereSchur.lean](formal/SphereSchur.lean)

### 841 · `PlaneWave.compact_int`

```lean
@PlaneWave.compact_int : ∀ {X : Type u_1} [inst : TopologicalSpace X] [CompactSpace X] [inst_2 : MeasurableSpace X]
  [OpensMeasurableSpace X] {ν : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure ν] {f : X → ℝ},
  Continuous f → MeasureTheory.Integrable f ν
```

### 842 · `PlaneWave.compact_cs`

```lean
@PlaneWave.compact_cs : ∀ {X : Type u_1} [inst : TopologicalSpace X] [CompactSpace X] [inst_2 : MeasurableSpace X]
  [OpensMeasurableSpace X] (ν : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure ν] {f g : X → ℝ},
  Continuous f → Continuous g → |∫ (x : X), f x * g x ∂ν| ≤ √(∫ (x : X), f x ^ 2 ∂ν) * √(∫ (x : X), g x ^ 2 ∂ν)
```

### 843 · `PlaneWave.shell_swap`

```lean
@PlaneWave.shell_swap : ∀ {d : ℕ} (F : ℝ → ℝ) (r t : ℝ) (p q : ↑(PlaneWave.Dir d)),
  PlaneWave.shellPair r t F (p, q) = PlaneWave.shellPair r t F (q, p)
```

### 844 · `PlaneWave.shell_marginal`

```lean
@PlaneWave.shell_marginal : ∀ {d : ℕ} {F : ℝ → ℝ},
  Continuous F →
    ∀ (r t : ℝ) (p : ↑(PlaneWave.Dir d)) {f : ↑(PlaneWave.Dir d) → ℝ},
      Continuous f →
        ∫ (z : ↑(Metric.sphere 0 1) × ↑(Metric.sphere 0 1)),
            PlaneWave.shellPair r t F z * f z.1 ∂(PlaneWave.surface d).prod (PlaneWave.surface d) =
          (∫ (v : ↑(Metric.sphere 0 1)), PlaneWave.shellPair r t F (p, v) ∂PlaneWave.surface d) *
            ∫ (u : ↑(Metric.sphere 0 1)), f u ∂PlaneWave.surface d
```

### 845 · `PlaneWave.shell_schur`

```lean
@PlaneWave.shell_schur : ∀ {d : ℕ} {F : ℝ → ℝ},
  Continuous F →
    (∀ (x : ℝ), 0 ≤ F x) →
      ∀ (r t : ℝ) (p : ↑(PlaneWave.Dir d)) {f g : ↑(PlaneWave.Dir d) → ℝ},
        Continuous f →
          Continuous g →
            |∫ (z : ↑(Metric.sphere 0 1) × ↑(Metric.sphere 0 1)),
                  PlaneWave.shellPair r t F z * (f z.1 * g z.2) ∂(PlaneWave.surface d).prod (PlaneWave.surface d)| ≤
              (∫ (v : ↑(Metric.sphere 0 1)), PlaneWave.shellPair r t F (p, v) ∂PlaneWave.surface d) *
                (√(∫ (u : ↑(Metric.sphere 0 1)), f u ^ 2 ∂PlaneWave.surface d) *
                  √(∫ (v : ↑(Metric.sphere 0 1)), g v ^ 2 ∂PlaneWave.surface d))
```

## [SphereCone.lean](formal/SphereCone.lean)

### 846 · `PlaneWave.cone_integral`

```lean
@PlaneWave.cone_integral : ∀ {m : ℕ} (F : ℝ → ℝ),
  ∫ (x : PlaneWave.E (m + 1)) in Metric.ball 0 1, F (x 0 / ‖x‖) =
    (∫ (u : ↑(Metric.sphere 0 1)), F (↑u 0) ∂PlaneWave.surface (m + 1)) * (1 / (↑m + 1))
```

### 847 · `PlaneWave.sphere_slice`

```lean
@PlaneWave.sphere_slice : ∀ {m : ℕ} [NeZero m] {F : ℝ → ℝ},
  Continuous F →
    (∀ (u : ℝ), ‖F u‖ ≤ 1) →
      (∫ (u : ↑(Metric.sphere 0 1)), F (↑u 0) ∂PlaneWave.surface (m + 1)) * (1 / (↑m + 1)) =
        PlaneWave.axialIntegral m (PlaneWave.sectionValue F)
```

## [SpherePolar.lean](formal/SpherePolar.lean)

### 848 · `PlaneWave.disk_int`

```lean
@PlaneWave.disk_int : ∀ {F : ℝ → ℝ} (m : ℕ),
  Continuous F → (∀ (u : ℝ), ‖F u‖ ≤ 1) → MeasureTheory.Integrable (PlaneWave.upperDisk m F) MeasureTheory.volume
```

### 849 · `PlaneWave.disk_slice`

```lean
@PlaneWave.disk_slice : ∀ {F : ℝ → ℝ} (m : ℕ),
  Continuous F →
    (∀ (u : ℝ), ‖F u‖ ≤ 1) →
      PlaneWave.axialIntegral m (PlaneWave.sectionValue F) =
        ↑m * PlaneWave.ballVol m * ∫ (z : ℝ × ℝ), PlaneWave.upperDisk m F z
```

### 850 · `PlaneWave.disk_polar`

```lean
@PlaneWave.disk_polar : ∀ {m : ℕ} [NeZero m] {F : ℝ → ℝ} {z : ℝ × ℝ},
  z ∈ polarCoord.target →
    z.1 • PlaneWave.upperDisk m F (↑polarCoord.symm z) =
      (Set.Iio 1).indicator (fun r => r ^ m) z.1 *
        (Set.Ioi 0).indicator (fun t => Real.sin t ^ (m - 1) * F (Real.cos t)) z.2
```

### 851 · `PlaneWave.sphere_polar`

```lean
@PlaneWave.sphere_polar : ∀ {m : ℕ} [NeZero m] {F : ℝ → ℝ},
  Continuous F →
    (∀ (u : ℝ), ‖F u‖ ≤ 1) →
      ∫ (u : ↑(Metric.sphere 0 1)), F (↑u 0) ∂PlaneWave.surface (m + 1) =
        ↑m * PlaneWave.ballVol m * ∫ (t : ℝ) in Set.Ioo 0 Real.pi, Real.sin t ^ (m - 1) * F (Real.cos t)
```

## [SphereGamma.lean](formal/SphereGamma.lean)

### 852 · `PlaneWave.area_gamma`

```lean
PlaneWave.area_gamma : ∀ (m : ℕ) [NeZero m], ↑m * PlaneWave.ballVol m * Real.Gamma (↑m / 2) = 2 * Real.pi ^ (↑m / 2)
```

### 853 · `PlaneWave.chord_integral`

```lean
@PlaneWave.chord_integral : ∀ {k L : ℝ},
  0 < k →
    0 < L →
      ∫ (x : ℝ) in 0..2 * L, PlaneWave.chordWeight k L x = Upper.angularFactor k (1 / (2 * L)) * Real.Gamma (k + 1)
```

### 854 · `PlaneWave.chord_power`

```lean
@PlaneWave.chord_power : ∀ {m : ℕ},
  3 ≤ m →
    ∀ {L t : ℝ},
      0 < L →
        0 ≤ Real.sin t →
          have k := Upper.angularDegree (m + 1);
          PlaneWave.chordWeight k L (L * (1 - Real.cos t)) * (L * Real.sin t) =
            (L / 2) ^ k * L * (Real.sin t ^ (m - 1) * Real.exp (-(L * (1 - Real.cos t))))
```

### 855 · `PlaneWave.angular_change`

```lean
@PlaneWave.angular_change : ∀ {m : ℕ},
  3 ≤ m →
    ∀ {L : ℝ},
      0 < L →
        have k := Upper.angularDegree (m + 1);
        (L / 2) ^ k * L * ∫ (t : ℝ) in Set.Ioo 0 Real.pi, Real.sin t ^ (m - 1) * Real.exp (-(L * (1 - Real.cos t))) =
          Upper.angularFactor k (1 / (2 * L)) * Real.Gamma (k + 1)
```

## [AngularRow.lean](formal/AngularRow.lean)

### 856 · `PlaneWave.sphere_exponential`

```lean
@PlaneWave.sphere_exponential : ∀ {m : ℕ} {L : ℝ},
  3 ≤ m →
    0 < L →
      (L / (2 * Real.pi)) ^ (↑m / 2) *
          ∫ (u : ↑(Metric.sphere 0 1)), Real.exp (-(L * (1 - ↑u 0))) ∂PlaneWave.surface (m + 1) =
        Upper.angularFactor (Upper.angularDegree (m + 1)) (1 / (2 * L))
```

### 857 · `PlaneWave.gaussian_row`

```lean
@PlaneWave.gaussian_row : ∀ {m : ℕ},
  3 ≤ m →
    ∀ {c r t : ℝ},
      0 < c →
        0 < r →
          0 < t →
            ∀ (p : ↑(PlaneWave.Dir (m + 1))),
              (2 * c * r * t / (2 * Real.pi)) ^ (↑m / 2) *
                  ∫ (v : ↑(Metric.sphere 0 1)),
                    PlaneWave.shellPair r t (PlaneWave.gaussianDistance c) (p, v) ∂PlaneWave.surface (m + 1) =
                Real.exp (-(c * (r - t) ^ 2)) *
                  Upper.angularFactor (Upper.angularDegree (m + 1)) (1 / (2 * (2 * c * r * t)))
```

## [ShellKernel.lean](formal/ShellKernel.lean)

### 858 · `PlaneWave.shell_normalizer`

```lean
PlaneWave.shell_normalizer : ∀ (m : ℕ) {r t y : ℝ},
  0 < r →
    0 < t →
      0 < y →
        have d := ↑(m + 1);
        have c := PlaneWave.shellRate (m + 1) y;
        (r * t) ^ ((d - 2) / 2) / d * (c / Real.pi) ^ (d / 2) =
          (2 * c * r * t / (2 * Real.pi)) ^ (↑m / 2) / √(8 * Real.pi * y * (r * t))
```

### 859 · `PlaneWave.shell_radius_pos`

```lean
@PlaneWave.shell_radius_pos : ∀ {d : ℕ}, 32 < d → ∀ {s : ℝ}, s ∈ Upper.window → 0 < Upper.shellRadius d s
```

### 860 · `PlaneWave.shell_exact`

```lean
@PlaneWave.shell_exact : ∀ {m : ℕ},
  32 < m + 1 →
    ∀ {y : ℝ},
      0 < y →
        ∀ (p : ↑(PlaneWave.Dir (m + 1))) {z : Upper.Pair},
          z ∈ Upper.window ×ˢ Upper.window → PlaneWave.shellKernel (m + 1) y p z = Upper.radialG (m + 1) y z
```

### 861 · `PlaneWave.shell_operator_limit`

```lean
@PlaneWave.shell_operator_limit : ∀ {W : Upper.Pair → ℝ},
  Continuous W →
    ∀ {y : ℝ},
      0 < y →
        ∀ {ε : ℝ},
          0 < ε →
            ∀ᶠ (d : ℕ) in Filter.atTop,
              ∀ (p : ↑(PlaneWave.Dir d)) (f g : ℝ → ℝ),
                MeasureTheory.MemLp f 2 Upper.μ₁ →
                  MeasureTheory.MemLp g 2 Upper.μ₁ →
                    |Upper.form (fun z => W z * PlaneWave.shellKernel d y p z) f g -
                          Upper.form (fun z => W z * Upper.G y z) f g| ≤
                      ε * (√(Upper.massSq f) * √(Upper.massSq g))
```

## [AngularLoss.lean](formal/AngularLoss.lean)

### 862 · `PlaneWave.remWeight_cont`

```lean
PlaneWave.remWeight_cont : ∀ (j : ℝ), Continuous (PlaneWave.remWeight j)
```

### 863 · `PlaneWave.shellSize_mem`

```lean
@PlaneWave.shellSize_mem : ∀ {d : ℕ} {f : PlaneWave.ShellField d},
  Continuous f → MeasureTheory.MemLp (PlaneWave.shellSize f) 2 Upper.μ₁
```

### 864 · `PlaneWave.angular_point`

```lean
@PlaneWave.angular_point : ∀ {d : ℕ} {f : PlaneWave.ShellField d},
  Continuous f →
    ∀ (p : ↑(PlaneWave.Dir d)) (j : ℝ) (z : Upper.Pair),
      |PlaneWave.angularTerm j f z| ≤
        PlaneWave.remWeight j z * PlaneWave.shellKernel d (Coercive.Y j) p z *
          (PlaneWave.shellSize f z.1 * PlaneWave.shellSize f z.2)
```

### 865 · `PlaneWave.rem_upper`

```lean
@PlaneWave.rem_upper : ∀ {j : ℝ},
  0 < j →
    ∀ {g : ℝ → ℝ},
      MeasureTheory.MemLp g 2 Upper.μ₁ →
        Upper.form (fun z => PlaneWave.remWeight j z * Upper.G (Coercive.Y j) z) g g ≤ Coercive.loss j * Upper.massSq g
```

### 866 · `PlaneWave.angular_loss`

```lean
@PlaneWave.angular_loss : ∀ {j ε : ℝ},
  0 < j →
    0 < ε →
      ∀ᶠ (d : ℕ) in Filter.atTop,
        ∀ (f : PlaneWave.ShellField d),
          Continuous f →
            |∫ (z : ℝ × ℝ), PlaneWave.angularTerm j f z ∂Upper.μ₂| ≤
              (Coercive.loss j + ε) * Upper.massSq (PlaneWave.shellSize f)
```

## [GaussianPositive.lean](formal/GaussianPositive.lean)

### 867 · `PlaneWave.cosine_square`

```lean
@PlaneWave.cosine_square : ∀ {d : ℕ} {X : Type u_1} [inst : TopologicalSpace X] [inst_1 : MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] {ν : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure ν]
  {P : X → PlaneWave.E d} {f : X → ℝ},
  Continuous P →
    MeasureTheory.Integrable f ν →
      ∀ (ξ : PlaneWave.E d), 0 ≤ ∫ (z : X × X), f z.1 * f z.2 * Real.cos (inner ℝ (P z.1 - P z.2) ξ) ∂ν.prod ν
```

### 868 · `PlaneWave.gaussian_positive`

```lean
@PlaneWave.gaussian_positive : ∀ {d : ℕ} {X : Type u_1} [inst : TopologicalSpace X] [inst_1 : MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] {ν : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasure ν]
  {P : X → PlaneWave.E d} {f : X → ℝ},
  Continuous P →
    Continuous f →
      MeasureTheory.Integrable f ν →
        ∀ {b : ℝ}, 0 < b → 0 ≤ ∫ (z : X × X), f z.1 * f z.2 * PlaneWave.gaussianDistance b ‖P z.1 - P z.2‖ ∂ν.prod ν
```

## [ShellCoercive.lean](formal/ShellCoercive.lean)

### 869 · `PlaneWave.shell_int`

```lean
@PlaneWave.shell_int : ∀ {d : ℕ} {f : PlaneWave.ShellField d},
  Continuous f → MeasureTheory.Integrable f (PlaneWave.shellMeasure d)
```

### 870 · `PlaneWave.shellMultiplier_cont`

```lean
@PlaneWave.shellMultiplier_cont : ∀ {d : ℕ}, 32 < d → ∀ (y : ℝ), Continuous (PlaneWave.shellMultiplier d y)
```

### 871 · `PlaneWave.shellGood_pos`

```lean
@PlaneWave.shellGood_pos : ∀ {d : ℕ},
  32 < d → ∀ {j : ℝ}, 0 < j → ∀ {f : PlaneWave.ShellField d}, Continuous f → 0 ≤ PlaneWave.shellGood j f
```

### 872 · `PlaneWave.shellCoercive`

```lean
PlaneWave.shellCoercive : ∀ᶠ (d : ℕ) in Filter.atTop,
  ∀ (f : PlaneWave.ShellField d), Continuous f → 3 / 10 * Upper.massSq (PlaneWave.shellSize f) ≤ PlaneWave.shellEnergy f
```

## [ShellSplit.lean](formal/ShellSplit.lean)

### 873 · `PlaneWave.cross_prod_integral`

```lean
@PlaneWave.cross_prod_integral : ∀ {X : Type u_1} {Y : Type u_2} [inst : MeasurableSpace X] [inst_1 : MeasurableSpace Y]
  (a : MeasureTheory.Measure X) (b : MeasureTheory.Measure Y) [MeasureTheory.SFinite a] [MeasureTheory.SFinite b]
  (F : (X × Y) × X × Y → ℝ),
  ∫ (z : (X × Y) × X × Y), F z ∂(a.prod b).prod (a.prod b) =
    ∫ (z : (X × X) × Y × Y), F ((z.1.1, z.2.1), z.1.2, z.2.2) ∂(a.prod a).prod (b.prod b)
```

### 874 · `PlaneWave.orbit_cont`

```lean
@PlaneWave.orbit_cont : ∀ {d : ℕ} {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f → ∀ (y : ℝ), Continuous (PlaneWave.orbit y f)
```

### 875 · `PlaneWave.radialPart_cont`

```lean
@PlaneWave.radialPart_cont : ∀ {d : ℕ} {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f → Continuous (PlaneWave.radialPart f)
```

### 876 · `PlaneWave.area_pos`

```lean
PlaneWave.area_pos : ∀ (d : ℕ) [NeZero d], 0 < (PlaneWave.surface d).real Set.univ
```

### 877 · `PlaneWave.radialPart_mass`

```lean
@PlaneWave.radialPart_mass : ∀ {d : ℕ} [NeZero d] (f : PlaneWave.ShellField d) (s : ℝ),
  ∫ (v : ↑(Metric.sphere 0 1)), PlaneWave.radialPart f (s, v) ∂PlaneWave.surface d =
    ∫ (v : ↑(Metric.sphere 0 1)), f (s, v) ∂PlaneWave.surface d
```

### 878 · `PlaneWave.radialPart_nonneg`

```lean
@PlaneWave.radialPart_nonneg : ∀ {d : ℕ} {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  (∀ (x : ℝ × ↑(PlaneWave.Dir d)), 0 ≤ f x) → ∀ (z : ℝ × ↑(PlaneWave.Dir d)), 0 ≤ PlaneWave.radialPart f z
```

### 879 · `PlaneWave.orbit_split`

```lean
@PlaneWave.orbit_split : ∀ {d : ℕ} [NeZero d] {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f →
    ∀ (y : ℝ) (z : Upper.Pair),
      PlaneWave.orbit y f z =
        PlaneWave.orbit y (PlaneWave.radialPart f) z + PlaneWave.orbit y (f - PlaneWave.radialPart f) z
```

## [ShellProjection.lean](formal/ShellProjection.lean)

### 880 · `PlaneWave.coeff_cont`

```lean
@PlaneWave.coeff_cont : ∀ {d : ℕ},
  32 < d → ∀ (j : ℝ), Continuous (PlaneWave.shellCoeff d j) ∧ Continuous (PlaneWave.remCoeff d j)
```

### 881 · `PlaneWave.shellGood_orbit`

```lean
@PlaneWave.shellGood_orbit : ∀ {d : ℕ},
  32 < d →
    ∀ (j : ℝ) {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
      Continuous f →
        PlaneWave.shellGood j f =
          ∫ (z : ℝ × ℝ), PlaneWave.shellCoeff d j z * PlaneWave.orbit (Coercive.Y j) f z ∂Upper.μ₂
```

### 882 · `PlaneWave.orbit_add`

```lean
@PlaneWave.orbit_add : ∀ {d : ℕ} [NeZero d] {w : Upper.Pair → ℝ},
  Continuous w →
    ∀ {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
      Continuous f →
        ∀ (y : ℝ),
          ∫ (z : ℝ × ℝ), w z * PlaneWave.orbit y f z ∂Upper.μ₂ =
            ∫ (z : ℝ × ℝ), w z * PlaneWave.orbit y (PlaneWave.radialPart f) z ∂Upper.μ₂ +
              ∫ (z : ℝ × ℝ), w z * PlaneWave.orbit y (f - PlaneWave.radialPart f) z ∂Upper.μ₂
```

### 883 · `PlaneWave.mode_add`

```lean
@PlaneWave.mode_add : ∀ {d : ℕ},
  32 < d →
    ∀ {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
      Continuous f →
        ∀ (j : ℝ),
          PlaneWave.shellMode j f =
            PlaneWave.shellMode j (PlaneWave.radialPart f) + PlaneWave.shellMode j (f - PlaneWave.radialPart f)
```

### 884 · `PlaneWave.mass_split`

```lean
@PlaneWave.mass_split : ∀ {d : ℕ} [NeZero d] {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f →
    Upper.massSq (PlaneWave.shellSize f) =
      Upper.massSq (PlaneWave.shellSize (PlaneWave.radialPart f)) +
        Upper.massSq (PlaneWave.shellSize (f - PlaneWave.radialPart f))
```

### 885 · `PlaneWave.angular_projection`

```lean
PlaneWave.angular_projection : ∀ᶠ (d : ℕ) in Filter.atTop,
  ∀ (f : ℝ × ↑(PlaneWave.Dir d) → ℝ),
    Continuous f →
      PlaneWave.shellEnergy (PlaneWave.radialPart f) +
          3 / 10 * Upper.massSq (PlaneWave.shellSize (f - PlaneWave.radialPart f)) ≤
        PlaneWave.shellEnergy f
```

## [ProjectedLimit.lean](formal/ProjectedLimit.lean)

### 886 · `PlaneWave.fixed_cont`

```lean
PlaneWave.fixed_cont : ∀ (j : ℝ), Continuous (PlaneWave.fixedWeight j)
```

### 887 · `PlaneWave.profile_sq`

```lean
@PlaneWave.profile_sq : ∀ {d : ℕ} (f : PlaneWave.ShellField d) (s : ℝ),
  PlaneWave.shellProfile f s ^ 2 = PlaneWave.shellSize (PlaneWave.radialPart f) s ^ 2
```

### 888 · `PlaneWave.profile_mem`

```lean
@PlaneWave.profile_mem : ∀ {d : ℕ} [NeZero d] {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f → MeasureTheory.MemLp (PlaneWave.shellProfile f) 2 Upper.μ₁
```

### 889 · `PlaneWave.radial_orbit`

```lean
@PlaneWave.radial_orbit : ∀ {d : ℕ} (f : PlaneWave.ShellField d) (p : ↑(PlaneWave.Dir d)) (z : Upper.Pair) (y : ℝ),
  PlaneWave.orbit y (PlaneWave.radialPart f) z =
    (∫ (v : ↑(Metric.sphere 0 1)),
        PlaneWave.shellPair (Upper.shellRadius d z.1) (Upper.shellRadius d z.2)
          (PlaneWave.gaussianDistance (PlaneWave.shellRate d y)) (p, v) ∂PlaneWave.surface d) *
      (PlaneWave.shellProfile f z.1 * PlaneWave.shellProfile f z.2)
```

### 890 · `PlaneWave.mode_profile`

```lean
@PlaneWave.mode_profile : ∀ {d : ℕ},
  32 < d →
    ∀ {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
      Continuous f →
        ∀ (p : ↑(PlaneWave.Dir d)) (j : ℝ),
          PlaneWave.shellMode j (PlaneWave.radialPart f) =
            Upper.form (fun z => PlaneWave.fixedWeight j z * PlaneWave.shellKernel d (Coercive.Y j) p z)
              (PlaneWave.shellProfile f) (PlaneWave.shellProfile f)
```

### 891 · `PlaneWave.mode_convergence`

```lean
@PlaneWave.mode_convergence : ∀ {j ε : ℝ},
  0 < j →
    0 < ε →
      ∀ᶠ (d : ℕ) in Filter.atTop,
        ∀ (f : ℝ × ↑(PlaneWave.Dir d) → ℝ),
          Continuous f →
            |PlaneWave.shellMode j (PlaneWave.radialPart f) -
                  Upper.form (Upper.mode j) (PlaneWave.shellProfile f) (PlaneWave.shellProfile f)| ≤
              ε * Upper.massSq (PlaneWave.shellProfile f)
```

### 892 · `PlaneWave.shell_limit`

```lean
@PlaneWave.shell_limit : ∀ {ε : ℝ},
  0 < ε →
    ∀ᶠ (d : ℕ) in Filter.atTop,
      ∀ (f : ℝ × ↑(PlaneWave.Dir d) → ℝ),
        Continuous f →
          12 / 25 * Upper.massSq (PlaneWave.shellProfile f) +
                Upper.form Upper.limitK (PlaneWave.shellProfile f) (PlaneWave.shellProfile f) +
              3 / 10 * Upper.massSq (PlaneWave.shellSize (f - PlaneWave.radialPart f)) ≤
            PlaneWave.shellEnergy f + ε * Upper.massSq (PlaneWave.shellProfile f)
```

## [RadialMass.lean](formal/RadialMass.lean)

### 893 · `Upper.depth_pointwise`

```lean
Upper.depth_pointwise : ∀ (s : ℝ), Filter.Tendsto (fun d => Upper.depthRoot d s) Filter.atTop (nhds (Upper.source s))
```

### 894 · `Upper.depth_dominated`

```lean
@Upper.depth_dominated : ∀ {d : ℕ},
  4 ≤ d → ∀ {s : ℝ}, 0 ≤ s → ‖(Upper.depthRoot d s - Upper.source s) ^ 2‖ ≤ Real.exp (-1 / 2 * s)
```

### 895 · `Upper.depth_L2`

```lean
Upper.depth_L2 : Filter.Tendsto (fun d => ∫ (s : ℝ), (Upper.depthRoot d s - Upper.source s) ^ 2 ∂Upper.halfLine)
  Filter.atTop (nhds 0)
```

### 896 · `Upper.mass_convergence`

```lean
@Upper.mass_convergence : ∀ {B ε : ℝ},
  0 < ε →
    ∀ᶠ (d : ℕ) in Filter.atTop,
      ∀ (f : ℝ → ℝ),
        MeasureTheory.MemLp f 2 Upper.halfLine →
          ∫ (s : ℝ), f s ^ 2 ∂Upper.halfLine ≤ B →
            ∫ (s : ℝ), Upper.depthRoot d s * f s ∂Upper.halfLine = 1 → |1 - Upper.totalMass f| ≤ ε
```

## [HalfLineProjection.lean](formal/HalfLineProjection.lean)

### 897 · `PlaneWave.profile_contraction`

```lean
@PlaneWave.profile_contraction : ∀ {d : ℕ} [NeZero d] {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f → ∀ (s : ℝ), PlaneWave.shellProfile f s ^ 2 ≤ PlaneWave.shellSize f s ^ 2
```

### 898 · `PlaneWave.profile_half`

```lean
@PlaneWave.profile_half : ∀ {d : ℕ} [NeZero d] {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous f →
    MeasureTheory.MemLp (PlaneWave.shellSize f) 2 Upper.halfLine →
      MeasureTheory.MemLp (PlaneWave.shellProfile f) 2 Upper.halfLine
```

### 899 · `PlaneWave.halfLine_projection`

```lean
@PlaneWave.halfLine_projection : ∀ {B ε : ℝ},
  0 < B →
    0 < ε →
      ∀ᶠ (d : ℕ) in Filter.atTop,
        ∀ (f : ℝ × ↑(PlaneWave.Dir d) → ℝ),
          Continuous f →
            (∀ (z : ℝ × ↑(PlaneWave.Dir d)), 0 ≤ f z) →
              MeasureTheory.MemLp (PlaneWave.shellSize f) 2 Upper.halfLine →
                ∫ (s : ℝ), PlaneWave.shellSize f s ^ 2 ∂Upper.halfLine ≤ B →
                  ∫ (s : ℝ), Upper.depthRoot d s * PlaneWave.shellProfile f s ∂Upper.halfLine = 1 →
                    MeasureTheory.MemLp (PlaneWave.shellProfile f) 2 Upper.halfLine ∧
                      (∀ᵐ (s : ℝ) ∂Upper.halfLine, 0 ≤ PlaneWave.shellProfile f s) ∧
                        |1 - Upper.totalMass (PlaneWave.shellProfile f)| ≤ ε ∧
                          Upper.totalEnergy (PlaneWave.shellProfile f) +
                              3 / 10 * Upper.massSq (PlaneWave.shellSize (f - PlaneWave.radialPart f)) ≤
                            PlaneWave.frozenEnergy f + ε
```

## [GaussTilt.lean](formal/GaussTilt.lean)

### 900 · `PlaneWave.K_freeze`

```lean
@PlaneWave.K_freeze : ∀ {s t y x : ℝ},
  3 / 20 ≤ s → 3 / 20 ≤ t → 0 < y → 0 ≤ x → Upper.K s t y - Upper.K s t x ≤ PlaneWave.slopeK y * max (y - x) 0
```

### 901 · `PlaneWave.tilt_log`

```lean
@PlaneWave.tilt_log : ∀ {a : ℝ}, 0 ≤ a → a - a ^ 2 ≤ Real.log (1 + a)
```

### 902 · `PlaneWave.gauss_tilt`

```lean
@PlaneWave.gauss_tilt : ∀ {d : ℕ},
  0 < d →
    ∀ {y : ℝ},
      0 < y →
        ∀ (r : ℝ),
          max (y - ↑d * r ^ 2 / 4) 0 * PlaneWave.gaussD d (PlaneWave.shellRate d y) r ≤
            2 * y * PlaneWave.tiltStep d * Real.exp (1 / 2) *
              PlaneWave.gaussD d ((1 + PlaneWave.tiltStep d) * PlaneWave.shellRate d y) r
```

## [BallPolar.lean](formal/BallPolar.lean)

### 903 · `PlaneWave.freq_int`

```lean
@PlaneWave.freq_int : ∀ {d : ℕ} {F : PlaneWave.E d → ℝ}, Continuous F → MeasureTheory.Integrable F (PlaneWave.freqVol d)
```

### 904 · `PlaneWave.pair_int`

```lean
@PlaneWave.pair_int : ∀ {d : ℕ} {F : PlaneWave.EP d → ℝ},
  Continuous F → MeasureTheory.Integrable F ((PlaneWave.freqVol d).prod (PlaneWave.freqVol d))
```

### 905 · `PlaneWave.polar_ray`

```lean
PlaneWave.polar_ray : ∀ (F : ℝ → ℝ) (m : ℕ),
  ∫ (t : ↑(Set.Ioi 0)), F ↑t ∂MeasureTheory.Measure.volumeIoiPow m = ∫ (t : ℝ) in Set.Ioi 0, t ^ m * F t
```

### 906 · `PlaneWave.ball_polar`

```lean
@PlaneWave.ball_polar : ∀ {d : ℕ} [NeZero d] {F : PlaneWave.E d → ℝ},
  Continuous F →
    ∫ (x : PlaneWave.E d), F x ∂PlaneWave.freqVol d =
      ∫ (r : ℝ) in 0..1, r ^ (d - 1) * ∫ (u : ↑(Metric.sphere 0 1)), F (r • ↑u) ∂PlaneWave.surface d
```

## [DepthJac.lean](formal/DepthJac.lean)

### 907 · `PlaneWave.root_cont`

```lean
@PlaneWave.root_cont : ∀ {d : ℕ}, 32 < d → Continuous (Upper.depthRoot d)
```

### 908 · `PlaneWave.jac_cont`

```lean
@PlaneWave.jac_cont : ∀ {d : ℕ}, 32 < d → Continuous (PlaneWave.depthJac d)
```

### 909 · `PlaneWave.root_as_radius`

```lean
PlaneWave.root_as_radius : ∀ (d : ℕ) (s : ℝ), Upper.depthRoot d s = Upper.shellRadius d s ^ ((↑d - 2) / 2)
```

### 910 · `PlaneWave.root_tail`

```lean
@PlaneWave.root_tail : ∀ {d : ℕ}, 32 < d → ∀ {s : ℝ}, ↑d / 2 ≤ s → Upper.depthRoot d s = 0
```

### 911 · `PlaneWave.depth_subst`

```lean
@PlaneWave.depth_subst : ∀ {d : ℕ},
  32 < d →
    ∀ {H : ℝ → ℝ},
      Continuous H →
        ∫ (r : ℝ) in 0..1, r ^ (d - 1) * H r =
          ∫ (s : ℝ) in Set.Icc 0 (↑d / 2), PlaneWave.depthJac d s * H (Upper.shellRadius d s)
```

## [BallSchur.lean](formal/BallSchur.lean)

### 912 · `PlaneWave.gp_cont`

```lean
PlaneWave.gp_cont : ∀ (d : ℕ) (c : ℝ), Continuous (PlaneWave.gPair c)
```

### 913 · `PlaneWave.gp_nonneg`

```lean
@PlaneWave.gp_nonneg : ∀ {d : ℕ} {c : ℝ}, 0 < c → ∀ (z : PlaneWave.EP d), 0 ≤ PlaneWave.gPair c z
```

### 914 · `PlaneWave.gp_row`

```lean
@PlaneWave.gp_row : ∀ {d : ℕ} {c : ℝ},
  0 < c → ∀ (x : PlaneWave.E d), ∫ (y : PlaneWave.E d), PlaneWave.gPair c (x, y) ∂PlaneWave.freqVol d ≤ 1
```

### 915 · `PlaneWave.gp_schur`

```lean
@PlaneWave.gp_schur : ∀ {d : ℕ} {c : ℝ},
  0 < c →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g →
        ∫ (z : PlaneWave.E d × PlaneWave.E d),
            PlaneWave.gPair c z * (g z.1 * g z.2) ∂(PlaneWave.freqVol d).prod (PlaneWave.freqVol d) ≤
          ∫ (x : PlaneWave.E d), g x ^ 2 ∂PlaneWave.freqVol d
```

## [Freeze.lean](formal/Freeze.lean)

### 916 · `PlaneWave.static_cont`

```lean
PlaneWave.static_cont : ∀ (d : ℕ) (y : ℝ), Continuous (PlaneWave.staticMode y)
```

### 917 · `PlaneWave.raw_cont`

```lean
PlaneWave.raw_cont : ∀ (d : ℕ) (y : ℝ), Continuous (PlaneWave.rawMode y)
```

### 918 · `PlaneWave.static_pos`

```lean
@PlaneWave.static_pos : ∀ {d : ℕ} {y : ℝ}, 0 < y → ∀ (z : PlaneWave.EP d), 0 < d → 0 ≤ PlaneWave.staticMode y z
```

### 919 · `PlaneWave.freeze_point`

```lean
@PlaneWave.freeze_point : ∀ {d : ℕ},
  0 < d →
    ∀ {y : ℝ},
      0 < y →
        ∀ (z : PlaneWave.EP d),
          PlaneWave.staticMode y z ≤
            PlaneWave.rawMode y z +
              PlaneWave.lossK y * PlaneWave.tiltStep d *
                PlaneWave.gPair ((1 + PlaneWave.tiltStep d) * PlaneWave.shellRate d y) z
```

### 920 · `PlaneWave.freeze_cost`

```lean
@PlaneWave.freeze_cost : ∀ {d : ℕ},
  0 < d →
    ∀ {y : ℝ},
      0 < y →
        ∀ {g : PlaneWave.E d → ℝ},
          Continuous g →
            (∀ (x : PlaneWave.E d), 0 ≤ g x) →
              PlaneWave.pairCost g (PlaneWave.staticMode y) ≤
                PlaneWave.pairCost g (PlaneWave.rawMode y) +
                  PlaneWave.lossK y * PlaneWave.tiltStep d * ∫ (x : PlaneWave.E d), g x ^ 2 ∂PlaneWave.freqVol d
```

## [RawEnergy.lean](formal/RawEnergy.lean)

### 921 · `PlaneWave.heat_prefactor`

```lean
PlaneWave.heat_prefactor : ∀ (d : ℕ) {a : ℝ},
  0 < a → PlaneWave.covScale d * (Real.pi / a) ^ (↑d / 2) = PlaneWave.ballVol d * (1 / (4 * a) / Real.pi) ^ (↑d / 2)
```

### 922 · `PlaneWave.raw_modes`

```lean
@PlaneWave.raw_modes : ∀ {d : ℕ} [NeZero d] (z : PlaneWave.EP d),
  PlaneWave.modeSum z =
    ∑ j ∈ Finset.range 3, PlaneWave.stripeWeight j * PlaneWave.ballVol d * PlaneWave.rawMode (Coercive.Y (↑j + 1)) z
```

### 923 · `PlaneWave.density_split`

```lean
@PlaneWave.density_split : ∀ {d : ℕ} [NeZero d] {g : PlaneWave.E d → ℝ},
  Continuous g →
    PlaneWave.densityModes g = PlaneWave.weightedCost g 1 + PlaneWave.weightedCost g 2 + PlaneWave.weightedCost g 3
```

### 924 · `PlaneWave.density_positive`

```lean
@PlaneWave.density_positive : ∀ {d : ℕ} [NeZero d] {g : PlaneWave.E d → ℝ},
  (∀ (x : PlaneWave.E d), 0 ≤ g x) → 0 ≤ PlaneWave.densityModes g
```

## [BallDepth.lean](formal/BallDepth.lean)

### 925 · `PlaneWave.ball_truncated`

```lean
@PlaneWave.ball_truncated : ∀ {d : ℕ},
  32 < d →
    ∀ {F : PlaneWave.E d → ℝ},
      Continuous F →
        ∫ (x : PlaneWave.E d), F x ∂PlaneWave.freqVol d =
          ∫ (s : ℝ) in Set.Icc 0 (↑d / 2),
            PlaneWave.depthJac d s * ∫ (u : ↑(Metric.sphere 0 1)), F (PlaneWave.shellPoint (s, u)) ∂PlaneWave.surface d
```

### 926 · `PlaneWave.ball_depth`

```lean
@PlaneWave.ball_depth : ∀ {d : ℕ},
  32 < d →
    ∀ {F : PlaneWave.E d → ℝ},
      Continuous F →
        ∫ (x : PlaneWave.E d), F x ∂PlaneWave.freqVol d =
          ∫ (s : ℝ),
            PlaneWave.depthJac d s *
              ∫ (u : ↑(Metric.sphere 0 1)), F (PlaneWave.shellPoint (s, u)) ∂PlaneWave.surface d ∂Upper.halfLine
```

### 927 · `PlaneWave.shell_cut`

```lean
@PlaneWave.shell_cut : ∀ {d : ℕ},
  32 < d →
    ∀ {F : PlaneWave.E d → ℝ},
      Continuous F →
        (∀ (x : PlaneWave.E d), 0 ≤ F x) →
          ∫ (z : ℝ × ↑(Metric.sphere 0 1)),
              PlaneWave.depthJac d z.1 * F (PlaneWave.shellPoint z) ∂PlaneWave.shellMeasure d ≤
            ∫ (x : PlaneWave.E d), F x ∂PlaneWave.freqVol d
```

## [DepthPair.lean](formal/DepthPair.lean)

### 928 · `PlaneWave.shell_point_cont`

```lean
PlaneWave.shell_point_cont : ∀ (d : ℕ), Continuous PlaneWave.shellPoint
```

### 929 · `PlaneWave.shell_double`

```lean
@PlaneWave.shell_double : ∀ {d : ℕ} {H : (ℝ × ↑(PlaneWave.Dir d)) × ℝ × ↑(PlaneWave.Dir d) → ℝ},
  Continuous H → MeasureTheory.Integrable H ((PlaneWave.shellMeasure d).prod (PlaneWave.shellMeasure d))
```

### 930 · `PlaneWave.cut_pair`

```lean
@PlaneWave.cut_pair : ∀ {d : ℕ},
  32 < d →
    ∀ {F : PlaneWave.EP d → ℝ},
      Continuous F →
        (∀ (z : PlaneWave.EP d), 0 ≤ F z) →
          ∫ (z : (ℝ × ↑(Metric.sphere 0 1)) × ℝ × ↑(Metric.sphere 0 1)),
              PlaneWave.depthJac d z.1.1 * PlaneWave.depthJac d z.2.1 *
                F
                  (PlaneWave.shellPoint z.1,
                    PlaneWave.shellPoint z.2) ∂(PlaneWave.shellMeasure d).prod (PlaneWave.shellMeasure d) ≤
            ∫ (z : PlaneWave.E d × PlaneWave.E d), F z ∂(PlaneWave.freqVol d).prod (PlaneWave.freqVol d)
```

## [LiftDensity.lean](formal/LiftDensity.lean)

### 931 · `PlaneWave.field_cont`

```lean
@PlaneWave.field_cont : ∀ {d : ℕ},
  32 < d → ∀ {g : PlaneWave.E d → ℝ}, Continuous g → Continuous (PlaneWave.depthField g)
```

### 932 · `PlaneWave.field_pos`

```lean
@PlaneWave.field_pos : ∀ {d : ℕ} {g : PlaneWave.E d → ℝ},
  (∀ (x : PlaneWave.E d), 0 ≤ g x) → ∀ (z : ℝ × ↑(PlaneWave.Dir d)), 0 ≤ PlaneWave.depthField g z
```

### 933 · `PlaneWave.field_scale`

```lean
@PlaneWave.field_scale : ∀ {d : ℕ} [NeZero d],
  √((PlaneWave.surface d).real Set.univ) * √(PlaneWave.ballVol d / ↑d) / (PlaneWave.surface d).real Set.univ = 1 / ↑d
```

### 934 · `PlaneWave.field_mass`

```lean
@PlaneWave.field_mass : ∀ {d : ℕ},
  32 < d →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g →
        ∫ (s : ℝ), Upper.depthRoot d s * PlaneWave.shellProfile (PlaneWave.depthField g) s ∂Upper.halfLine =
          ∫ (x : PlaneWave.E d), g x ∂PlaneWave.freqVol d
```

### 935 · `PlaneWave.field_norm`

```lean
@PlaneWave.field_norm : ∀ {d : ℕ},
  32 < d →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g →
        ∫ (s : ℝ), PlaneWave.shellSize (PlaneWave.depthField g) s ^ 2 ∂Upper.halfLine =
          PlaneWave.ballVol d * ∫ (x : PlaneWave.E d), g x ^ 2 ∂PlaneWave.freqVol d
```

### 936 · `PlaneWave.field_mem`

```lean
@PlaneWave.field_mem : ∀ {d : ℕ},
  32 < d →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g → MeasureTheory.MemLp (PlaneWave.shellSize (PlaneWave.depthField g)) 2 Upper.halfLine
```

## [ShellProduct.lean](formal/ShellProduct.lean)

### 937 · `PlaneWave.mode_product`

```lean
@PlaneWave.mode_product : ∀ {d : ℕ},
  32 < d →
    ∀ (j : ℝ) {f : ℝ × ↑(PlaneWave.Dir d) → ℝ},
      Continuous f →
        PlaneWave.shellMode j f =
          ∫ (z : (ℝ × ↑(Metric.sphere 0 1)) × ℝ × ↑(Metric.sphere 0 1)),
            PlaneWave.productMode j f z ∂(PlaneWave.shellMeasure d).prod (PlaneWave.shellMeasure d)
```

### 938 · `PlaneWave.side_shell`

```lean
@PlaneWave.side_shell : ∀ {d : ℕ},
  32 < d → ∀ s ∈ Upper.window, ∀ (u : ↑(PlaneWave.Dir d)), PlaneWave.side (PlaneWave.shellPoint (s, u)) = s
```

## [ModeTransfer.lean](formal/ModeTransfer.lean)

### 939 · `PlaneWave.mode_identity`

```lean
@PlaneWave.mode_identity : ∀ {d : ℕ},
  32 < d →
    ∀ (g : PlaneWave.E d → ℝ) (j : ℝ) (x y : ℝ × ↑(PlaneWave.Dir d)),
      x.1 ∈ Upper.window →
        y.1 ∈ Upper.window →
          PlaneWave.productMode j (PlaneWave.depthField g) (x, y) =
            Coercive.weight j * PlaneWave.ballVol d *
              (PlaneWave.depthJac d x.1 * PlaneWave.depthJac d y.1 *
                (PlaneWave.staticMode (Coercive.Y j) (PlaneWave.shellPoint x, PlaneWave.shellPoint y) *
                  (g (PlaneWave.shellPoint x) * g (PlaneWave.shellPoint y))))
```

### 940 · `PlaneWave.transfer_mode`

```lean
@PlaneWave.transfer_mode : ∀ {d : ℕ},
  32 < d →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g →
        (∀ (x : PlaneWave.E d), 0 ≤ g x) →
          ∀ {j : ℝ},
            0 < j →
              PlaneWave.shellMode j (PlaneWave.depthField g) ≤
                Coercive.weight j * PlaneWave.ballVol d * PlaneWave.pairCost g (PlaneWave.staticMode (Coercive.Y j))
```

## [FreezeEnergy.lean](formal/FreezeEnergy.lean)

### 941 · `PlaneWave.mode_bound`

```lean
@PlaneWave.mode_bound : ∀ {d : ℕ},
  32 < d →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g →
        (∀ (x : PlaneWave.E d), 0 ≤ g x) →
          ∀ {j : ℝ},
            0 < j →
              PlaneWave.shellMode j (PlaneWave.depthField g) ≤
                PlaneWave.weightedCost g j +
                  PlaneWave.modeError j * PlaneWave.tiltStep d *
                    (PlaneWave.ballVol d * ∫ (x : PlaneWave.E d), g x ^ 2 ∂PlaneWave.freqVol d)
```

### 942 · `PlaneWave.split_diagonal`

```lean
@PlaneWave.split_diagonal : ∀ {d : ℕ} {f : PlaneWave.ShellField d},
  MeasureTheory.MemLp (PlaneWave.shellSize f) 2 Upper.halfLine →
    PlaneWave.frozenEnergy f =
      12 / 25 * ∫ (s : ℝ), PlaneWave.shellSize f s ^ 2 ∂Upper.halfLine +
        (PlaneWave.shellMode 1 f + PlaneWave.shellMode 2 f + PlaneWave.shellMode 3 f)
```

### 943 · `PlaneWave.freeze_energy`

```lean
@PlaneWave.freeze_energy : ∀ {d : ℕ},
  32 < d →
    ∀ {g : PlaneWave.E d → ℝ},
      Continuous g →
        (∀ (x : PlaneWave.E d), 0 ≤ g x) →
          PlaneWave.frozenEnergy (PlaneWave.depthField g) ≤
            PlaneWave.densityEnergy g +
              PlaneWave.freezeConstant * PlaneWave.tiltStep d *
                (PlaneWave.ballVol d * ∫ (x : PlaneWave.E d), g x ^ 2 ∂PlaneWave.freqVol d)
```

### 944 · `PlaneWave.freeze_limit`

```lean
PlaneWave.freeze_limit : Filter.Tendsto (fun d => PlaneWave.freezeConstant * PlaneWave.tiltStep d * 9) Filter.atTop
  (nhds 0)
```

## [RadialClosed.lean](formal/RadialClosed.lean)

### 945 · `PlaneWave.density_projection`

```lean
@PlaneWave.density_projection : ∀ {ε : ℝ},
  0 < ε →
    ∀ᶠ (d : ℕ) in Filter.atTop,
      ∀ (g : PlaneWave.E d → ℝ),
        Continuous g →
          (∀ (x : PlaneWave.E d), 0 ≤ g x) →
            ∫ (x : PlaneWave.E d), g x ∂PlaneWave.freqVol d = 1 →
              PlaneWave.densityEnergy g ≤ 4 →
                have f := PlaneWave.shellProfile (PlaneWave.depthField g);
                MeasureTheory.MemLp f 2 Upper.halfLine ∧
                  (∀ᵐ (s : ℝ) ∂Upper.halfLine, 0 ≤ f s) ∧
                    |1 - Upper.totalMass f| ≤ ε ∧ Upper.totalEnergy f ≤ PlaneWave.densityEnergy g + ε
```

### 946 · `PlaneWave.density_radial`

```lean
PlaneWave.density_radial : PlaneWave.DensityRadial
```

### 947 · `PlaneWave.trace_of_stripes`

```lean
PlaneWave.trace_of_stripes : (∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)) →
  Upper.witnessBound → PlaneWave.TraceClaim
```

## [LabelChoice.lean](formal/LabelChoice.lean)

### 948 · `Mosaic.law_le`

```lean
@Mosaic.law_le : ∀ {A : Type} [inst : Fintype A] {p : A → ℝ}, Mosaic.Law p → ∀ (a : A), p a ≤ 1
```

### 949 · `Mosaic.pick`

```lean
@Mosaic.pick : ∀ {A : Type} [inst : Fintype A] {p : A → ℝ}, Mosaic.Law p → ∀ (f : A → ℝ), ∃ a, f a ≤ ∑ b, p b * f b
```

### 950 · `Mosaic.step_exp`

```lean
@Mosaic.step_exp : ∀ {A : Type} [inst : Fintype A] {p : A → ℝ},
  Mosaic.Law p →
    ∀ {v : A → ℝ} {m t : ℝ},
      ∑ b, p b * v b = m →
        (∀ (x : A), |v x - m| ≤ 2) →
          |t| ≤ 1 / 2 → ∑ x, p x * Real.exp (t * v x) ≤ Real.exp (4 * t ^ 2) * Real.exp (t * m)
```

### 951 · `Mosaic.simultaneous_step`

```lean
@Mosaic.simultaneous_step : ∀ {A T : Type} [inst : Fintype A] [inst_1 : Fintype T] {p : A → ℝ},
  Mosaic.Law p →
    ∀ {v : A → T → ℝ} {m : T → ℝ} {t : ℝ},
      (∀ (j : T), ∑ b, p b * v b j = m j) →
        (∀ (x : A) (j : T), |v x j - m j| ≤ 2) →
          |t| ≤ 1 / 2 → ∃ x, Mosaic.potential t (v x) ≤ Real.exp (4 * t ^ 2) * Mosaic.potential t m
```

## [RoundLabels.lean](formal/RoundLabels.lean)

### 952 · `Mosaic.atom_law`

```lean
@Mosaic.atom_law : ∀ {A : Type} [inst : DecidableEq A] [inst_1 : Fintype A] (a : A), Mosaic.Law (Mosaic.atom a)
```

### 953 · `Mosaic.round_set`

```lean
@Mosaic.round_set : ∀ {I A T : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : Fintype T] {p : A → ℝ},
  Mosaic.Law p →
    ∀ (f : (I → A → ℝ) → T → ℝ),
      (∀ (q : I → A → ℝ),
          (∀ (i : I), Mosaic.Law (q i)) → ∀ (i : I) (j : T), ∑ a, q i a * f (Mosaic.pin q i a) j = f q j) →
        (∀ (q : I → A → ℝ),
            (∀ (i : I), Mosaic.Law (q i)) → ∀ (i : I) (a : A) (j : T), |f (Mosaic.pin q i a) j - f q j| ≤ 2) →
          ∀ {t : ℝ},
            |t| ≤ 1 / 2 →
              ∀ (S : Finset I),
                ∃ q,
                  (∀ (i : I), Mosaic.Law (q i)) ∧
                    (∀ i ∈ S, ∃ a, q i = Mosaic.atom a) ∧
                      (Mosaic.potential t fun j => f q j - f (fun x => p) j) ≤
                        Real.exp (4 * t ^ 2 * ↑S.card) * (2 * ↑(Fintype.card T))
```

### 954 · `Mosaic.round_labels`

```lean
@Mosaic.round_labels : ∀ {I A T : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : Fintype T] [inst_4 : Fintype I] {p : A → ℝ},
  Mosaic.Law p →
    ∀ (f : (I → A → ℝ) → T → ℝ),
      (∀ (q : I → A → ℝ),
          (∀ (i : I), Mosaic.Law (q i)) → ∀ (i : I) (j : T), ∑ a, q i a * f (Mosaic.pin q i a) j = f q j) →
        (∀ (q : I → A → ℝ),
            (∀ (i : I), Mosaic.Law (q i)) → ∀ (i : I) (a : A) (j : T), |f (Mosaic.pin q i a) j - f q j| ≤ 2) →
          ∀ {t r : ℝ},
            0 < t →
              t ≤ 1 / 2 →
                Real.exp (4 * t ^ 2 * ↑(Fintype.card I)) * (2 * ↑(Fintype.card T)) ≤ Real.exp (t * r) →
                  ∃ l, ∀ (j : T), |f (fun i => Mosaic.atom (l i)) j - f (fun x => p) j| ≤ r
```

## [PairCounts.lean](formal/PairCounts.lean)

### 955 · `Mosaic.pair_range`

```lean
@Mosaic.pair_range : ∀ {I A : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  {q : I → A → ℝ},
  (∀ (i : I), Mosaic.Law (q i)) → ∀ (e : I × I) (l : A × A), 0 ≤ Mosaic.pairProb q e l ∧ Mosaic.pairProb q e l ≤ 1
```

### 956 · `Mosaic.pin_avg`

```lean
@Mosaic.pin_avg : ∀ {I A : Type} [inst : DecidableEq A] [inst_1 : Fintype A] {q : I → A → ℝ} (i : I) (a : A),
  ∑ x, q i x * Mosaic.atom x a = q i a
```

### 957 · `Mosaic.pair_avg`

```lean
@Mosaic.pair_avg : ∀ {I A : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A] {q : I → A → ℝ},
  (∀ (i : I), Mosaic.Law (q i)) →
    ∀ (i : I) (e : I × I) (l : A × A), ∑ x, q i x * Mosaic.pairProb (Mosaic.pin q i x) e l = Mosaic.pairProb q e l
```

### 958 · `Mosaic.tally_avg`

```lean
@Mosaic.tally_avg : ∀ {I A X : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : AddCommGroup X] [inst_4 : DecidableEq X] [inst_5 : Fintype I] (p : I → X) {q : I → A → ℝ},
  (∀ (i : I), Mosaic.Law (q i)) →
    ∀ (i : I) (z : X) (l : A × A), ∑ x, q i x * Mosaic.tally p (Mosaic.pin q i x) z l = Mosaic.tally p q z l
```

### 959 · `Mosaic.slot_bound`

```lean
@Mosaic.slot_bound : ∀ {I : Type} [inst : DecidableEq I] {s : Finset (I × I)} {f : I × I → I},
  Set.InjOn f ↑s → ∀ (i : I), (∑ e ∈ s, if f e = i then 1 else 0) ≤ 1
```

### 960 · `Mosaic.tally_osc`

```lean
@Mosaic.tally_osc : ∀ {I A X : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : AddCommGroup X] [inst_4 : DecidableEq X] [inst_5 : Fintype I] {p : I → X},
  Function.Injective p →
    ∀ {q : I → A → ℝ},
      (∀ (i : I), Mosaic.Law (q i)) →
        ∀ (i : I) (x : A) (z : X) (l : A × A), |Mosaic.tally p (Mosaic.pin q i x) z l - Mosaic.tally p q z l| ≤ 2
```

## [AllOffsets.lean](formal/AllOffsets.lean)

### 961 · `Mosaic.label_threshold`

```lean
Mosaic.label_threshold : ∀ (m : ℕ) {ε : ℝ},
  0 < ε →
    ∃ N t,
      0 < t ∧
        t ≤ 1 / 2 ∧ ∀ (n : ℕ), N ≤ n → Real.exp (4 * t ^ 2 * ↑n) * (2 * (↑n ^ 2 * ↑m ^ 2)) ≤ Real.exp (t * (ε * ↑n))
```

### 962 · `Mosaic.all_offsets`

```lean
@Mosaic.all_offsets : ∀ {A X : Type} [inst : DecidableEq A] [inst_1 : Fintype A] [inst_2 : AddCommGroup X]
  [inst_3 : DecidableEq X] {w : A → ℝ},
  Mosaic.Law w →
    ∀ {ε : ℝ},
      0 < ε →
        ∃ N,
          ∀ {J : Type} [inst_4 : Fintype J] [inst_5 : DecidableEq J] (p : J → X),
            Function.Injective p →
              N ≤ Fintype.card J →
                ∃ l,
                  ∀ (z : X) (k : A × A),
                    |Mosaic.tally p (fun i => Mosaic.atom (l i)) z k - Mosaic.tally p (fun x => w) z k| ≤
                      ε * ↑(Fintype.card J)
```

## [Discrepancy.lean](formal/Discrepancy.lean)

### 963 · `Mosaic.regroup`

```lean
@Mosaic.regroup : ∀ {I A X : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : Fintype I] [inst_4 : AddCommGroup X] [inst_5 : DecidableEq X] (p : I → X) (q : I → A → ℝ)
  (H : X → A × A → ℝ), Mosaic.score p q H = ∑ z ∈ Mosaic.offsets p, ∑ k, Mosaic.tally p q z k * H z k
```

### 964 · `Mosaic.fixed_pair`

```lean
@Mosaic.fixed_pair : ∀ {I A : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] (l : I → A) (e : I × I) (k : A × A),
  Mosaic.pairProb (fun i => Mosaic.atom (l i)) e k = if k = (l e.1, l e.2) then 1 else 0
```

### 965 · `Mosaic.fixed_score`

```lean
@Mosaic.fixed_score : ∀ {I A X : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : Fintype I] [inst_4 : AddCommGroup X] (p : I → X) (l : I → A) (H : X → A × A → ℝ),
  Mosaic.score p (fun i => Mosaic.atom (l i)) H = ∑ e, H (Mosaic.delta p e) (l e.1, l e.2)
```

### 966 · `Mosaic.discrepancy`

```lean
@Mosaic.discrepancy : ∀ {I A X : Type} [inst : DecidableEq I] [inst_1 : DecidableEq A] [inst_2 : Fintype A]
  [inst_3 : Fintype I] [inst_4 : AddCommGroup X] [inst_5 : DecidableEq X] {p : I → X} {w : A → ℝ} {l : I → A} {r M : ℝ},
  0 ≤ r →
    Mosaic.Balanced p w l r →
      ∀ {H : X → A × A → ℝ} {B : X → ℝ},
        (∀ (z : X) (k : A × A), |H z k| ≤ B z) →
          ∑ z ∈ Mosaic.offsets p, B z ≤ M →
            |∑ e, H (Mosaic.delta p e) (l e.1, l e.2) - Mosaic.score p (fun x => w) H| ≤
              ↑(Fintype.card (A × A)) * (r * M)
```

## [TileOverlap.lean](formal/TileOverlap.lean)

### 967 · `Mosaic.mark_nonneg`

```lean
@Mosaic.mark_nonneg : ∀ {d : ℕ} (U : Set (PlaneWave.E d)) (x : PlaneWave.E d), 0 ≤ Mosaic.mark U x
```

### 968 · `Mosaic.mark_mono`

```lean
@Mosaic.mark_mono : ∀ {d : ℕ} {U Q : Set (PlaneWave.E d)},
  U ⊆ Q → ∀ (x : PlaneWave.E d), Mosaic.mark U x ≤ Mosaic.mark Q x
```

### 969 · `Mosaic.mark_int`

```lean
@Mosaic.mark_int : ∀ {d : ℕ} {U : Set (PlaneWave.E d)},
  MeasurableSet U → MeasureTheory.volume U ≠ ⊤ → MeasureTheory.Integrable (Mosaic.mark U) MeasureTheory.volume
```

### 970 · `Mosaic.cross_int`

```lean
@Mosaic.cross_int : ∀ {d : ℕ} {U V : Set (PlaneWave.E d)},
  MeasurableSet U →
    MeasurableSet V →
      MeasureTheory.volume U ≠ ⊤ →
        ∀ (x : PlaneWave.E d),
          MeasureTheory.Integrable (fun r => Mosaic.mark U r * Mosaic.mark V (r + x)) MeasureTheory.volume
```

### 971 · `Mosaic.cross_mono`

```lean
@Mosaic.cross_mono : ∀ {d : ℕ} {U V Q : Set (PlaneWave.E d)},
  U ⊆ Q →
    V ⊆ Q →
      MeasurableSet Q → MeasureTheory.volume Q ≠ ⊤ → ∀ (x : PlaneWave.E d), |Mosaic.cross U V x| ≤ Mosaic.cross Q Q x
```

### 972 · `Mosaic.cross_zero`

```lean
@Mosaic.cross_zero : ∀ {d : ℕ} {U : Set (PlaneWave.E d)},
  MeasurableSet U → Mosaic.cross U U 0 = MeasureTheory.volume.real U
```

### 973 · `Mosaic.cross_cov`

```lean
@Mosaic.cross_cov : ∀ {d : ℕ} {U : Set (PlaneWave.E d)},
  MeasurableSet U → ∀ (x : PlaneWave.E d), PlaneWave.covariogram U x = Mosaic.cross U U x / MeasureTheory.volume.real U
```

### 974 · `Mosaic.joined_open`

```lean
@Mosaic.joined_open : ∀ {d : ℕ} {I : Type} {p : I → PlaneWave.E d} {S : I → Set (PlaneWave.E d)},
  (∀ (i : I), IsOpen (S i)) → IsOpen (Mosaic.joined p S)
```

### 975 · `Mosaic.joined_mark`

```lean
@Mosaic.joined_mark : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [inst : Fintype I] {p : I → PlaneWave.E d}
  {S : I → Set (PlaneWave.E d)},
  Mosaic.separate p Q →
    (∀ (i : I), S i ⊆ Q) → ∀ (x : PlaneWave.E d), Mosaic.mark (Mosaic.joined p S) x = ∑ i, Mosaic.mark (S i) (x - p i)
```

### 976 · `Mosaic.joined_volume`

```lean
@Mosaic.joined_volume : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [inst : Fintype I] {p : I → PlaneWave.E d}
  {S : I → Set (PlaneWave.E d)},
  Mosaic.separate p Q →
    (∀ (i : I), S i ⊆ Q) →
      (∀ (i : I), IsOpen (S i)) →
        MeasureTheory.volume Q ≠ ⊤ →
          MeasureTheory.volume.real (Mosaic.joined p S) = ∑ i, MeasureTheory.volume.real (S i)
```

## [TileShift.lean](formal/TileShift.lean)

### 977 · `Mosaic.joined_cross`

```lean
@Mosaic.joined_cross : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [inst : Fintype I] {p : I → PlaneWave.E d}
  {S : I → Set (PlaneWave.E d)},
  Mosaic.separate p Q →
    (∀ (i : I), S i ⊆ Q) →
      (∀ (i : I), IsOpen (S i)) →
        MeasureTheory.volume Q ≠ ⊤ →
          ∀ (x : PlaneWave.E d),
            Mosaic.cross (Mosaic.joined p S) (Mosaic.joined p S) x =
              ∑ e, Mosaic.cross (S e.1) (S e.2) (x - Mosaic.delta p e)
```

### 978 · `Mosaic.offset_envelope`

```lean
@Mosaic.offset_envelope : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [inst : Fintype I] {p : I → PlaneWave.E d},
  Mosaic.Packing p Q →
    IsOpen Q →
      MeasureTheory.volume Q ≠ ⊤ →
        ∀ (x : PlaneWave.E d), ∑ z ∈ Mosaic.offsets p, Mosaic.cross Q Q (x - z) ≤ MeasureTheory.volume.real Q
```

### 979 · `Mosaic.spatial_error`

```lean
@Mosaic.spatial_error : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [inst : Fintype I] {p : I → PlaneWave.E d}
  {A : Type} [inst_1 : Fintype A] [inst_2 : DecidableEq A] [inst_3 : DecidableEq I],
  Mosaic.Packing p Q →
    IsOpen Q →
      MeasureTheory.volume Q ≠ ⊤ →
        ∀ {S : A → Set (PlaneWave.E d)},
          (∀ (b : A), S b ⊆ Q) →
            (∀ (b : A), IsOpen (S b)) →
              ∀ {w : A → ℝ} {l : I → A} {r : ℝ},
                0 ≤ r →
                  Mosaic.Balanced p w l r →
                    ∀ (x : PlaneWave.E d),
                      |Mosaic.cross (Mosaic.joined p (S ∘ l)) (Mosaic.joined p (S ∘ l)) x -
                            Mosaic.score p (fun x => w) (Mosaic.table S x)| ≤
                        ↑(Fintype.card (A × A)) * (r * MeasureTheory.volume.real Q)
```

## [TileMean.lean](formal/TileMean.lean)

### 980 · `Mosaic.same_zero`

```lean
@Mosaic.same_zero : ∀ {d : ℕ} {A : Type} [inst : Fintype A] {Q : Set (PlaneWave.E d)} {S : A → Set (PlaneWave.E d)}
  {w : A → ℝ}, Mosaic.Tiles Q S w → Mosaic.sameTile w S 0 = Mosaic.fill * MeasureTheory.volume.real Q
```

### 981 · `Mosaic.distinct_tiles`

```lean
@Mosaic.distinct_tiles : ∀ {d : ℕ} {A : Type} [inst : Fintype A] {Q : Set (PlaneWave.E d)} {S : A → Set (PlaneWave.E d)}
  {w : A → ℝ},
  Mosaic.Tiles Q S w →
    ∀ (x : PlaneWave.E d), ∑ a, ∑ b, w a * w b * Mosaic.cross (S a) (S b) x = Mosaic.fill ^ 2 * Mosaic.cross Q Q x
```

### 982 · `Mosaic.outer_volume`

```lean
@Mosaic.outer_volume : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [inst : Fintype I] {p : I → PlaneWave.E d},
  Mosaic.separate p Q →
    IsOpen Q →
      MeasureTheory.volume Q ≠ ⊤ →
        MeasureTheory.volume.real (Mosaic.outerBox p Q) = ↑(Fintype.card I) * MeasureTheory.volume.real Q
```

### 983 · `Mosaic.mean_score`

```lean
@Mosaic.mean_score : ∀ {d : ℕ} {A : Type} [inst : Fintype A] {Q : Set (PlaneWave.E d)} {S : A → Set (PlaneWave.E d)}
  {w : A → ℝ} {I : Type} [inst_1 : Fintype I] {p : I → PlaneWave.E d} [inst_2 : DecidableEq I] [inst_3 : DecidableEq A],
  Mosaic.separate p Q →
    Mosaic.Tiles Q S w →
      ∀ (x : PlaneWave.E d),
        Mosaic.score p (fun x => w) (Mosaic.table S x) =
          Mosaic.fill ^ 2 * Mosaic.cross (Mosaic.outerBox p Q) (Mosaic.outerBox p Q) x +
            ↑(Fintype.card I) * (Mosaic.sameTile w S x - Mosaic.fill ^ 2 * Mosaic.cross Q Q x)
```

## [LocalLaw.lean](formal/LocalLaw.lean)

### 984 · `Mosaic.assemble_correlation`

```lean
@Mosaic.assemble_correlation : ∀ {d : ℕ} {A : Type} [inst : Fintype A] {Q : Set (PlaneWave.E d)}
  {S : A → Set (PlaneWave.E d)} {w : A → ℝ} {η : ℝ},
  Mosaic.Tiles Q S w →
    0 < η →
      ∃ N,
        ∀ {J : Type} [inst_1 : Fintype J] (p : J → PlaneWave.E d),
          Mosaic.Packing p Q →
            N ≤ Fintype.card J →
              ∃ l,
                ∀ (x : PlaneWave.E d),
                  |Mosaic.cross (Mosaic.joined p (S ∘ l)) (Mosaic.joined p (S ∘ l)) x -
                        (Mosaic.fill ^ 2 * Mosaic.cross (Mosaic.outerBox p Q) (Mosaic.outerBox p Q) x +
                          ↑(Fintype.card J) * (Mosaic.sameTile w S x - Mosaic.fill ^ 2 * Mosaic.cross Q Q x))| ≤
                    η * MeasureTheory.volume.real (Mosaic.outerBox p Q)
```

### 985 · `Mosaic.cross_le`

```lean
@Mosaic.cross_le : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)},
  IsOpen Q → MeasureTheory.volume Q ≠ ⊤ → ∀ (x : PlaneWave.E d), |Mosaic.cross Q Q x| ≤ MeasureTheory.volume.real Q
```

### 986 · `Mosaic.normalized_gap`

```lean
@Mosaic.normalized_gap : ∀ {η m v C F : ℝ},
  0 < m →
    0 < v →
      |C| ≤ v →
        |v - Mosaic.fill * m| ≤ η * m → |C - Mosaic.fill * m * F| ≤ 2 * η * m → |C / v - F| ≤ 3 * η / Mosaic.fill
```

## [Realization.lean](formal/Realization.lean)

### 987 · `Mosaic.realize`

```lean
@Mosaic.realize : ∀ {d : ℕ} {A : Type} [inst : Fintype A] {Q : Set (PlaneWave.E d)} {S : A → Set (PlaneWave.E d)}
  {w : A → ℝ} {η : ℝ},
  Mosaic.Tiles Q S w →
    0 < MeasureTheory.volume.real Q →
      Mosaic.LocalLaw Q S w η →
        0 < η →
          η ≤ Mosaic.fill / 2 →
            ∃ N,
              ∀ {J : Type} [inst : Fintype J] [Nonempty J] (p : J → PlaneWave.E d),
                Mosaic.Packing p Q →
                  N ≤ Fintype.card J →
                    ∃ l,
                      have D := Mosaic.joined p (S ∘ l);
                      have B := Mosaic.outerBox p Q;
                      Mosaic.fill / 2 * MeasureTheory.volume.real B ≤ MeasureTheory.volume.real D ∧
                        ∀ (x : PlaneWave.E d),
                          |PlaneWave.covariogram D x -
                                (Mosaic.fill * PlaneWave.covariogram B x + PlaneWave.taper Q PlaneWave.stripeCorr x)| ≤
                            3 * η / Mosaic.fill
```

## [CubeTiling.lean](formal/CubeTiling.lean)

### 988 · `Mosaic.cube_open`

```lean
Mosaic.cube_open : ∀ (d : ℕ) (t : ℝ), IsOpen (Mosaic.cube d t)
```

### 989 · `Mosaic.cube_nonempty`

```lean
@Mosaic.cube_nonempty : ∀ {d : ℕ} {t : ℝ}, 0 < t → (Mosaic.cube d t).Nonempty
```

### 990 · `Mosaic.cube_norm`

```lean
@Mosaic.cube_norm : ∀ {d : ℕ} {t : ℝ} {x : PlaneWave.E d}, x ∈ Mosaic.cube d t → 0 < t → ‖x‖ ≤ (↑d + 1) * t
```

### 991 · `Mosaic.cube_bounded`

```lean
@Mosaic.cube_bounded : ∀ {d : ℕ} {t : ℝ}, 0 < t → Bornology.IsBounded (Mosaic.cube d t)
```

### 992 · `Mosaic.cube_mass`

```lean
@Mosaic.cube_mass : ∀ {t : ℝ} (d : ℕ), 0 < t → 0 < MeasureTheory.volume.real (Mosaic.cube d t)
```

### 993 · `Mosaic.cube_scale`

```lean
@Mosaic.cube_scale : ∀ {t : ℝ} (d : ℕ),
  0 < t → MeasureTheory.volume.real (Mosaic.cube d t) = t ^ d * MeasureTheory.volume.real (Mosaic.cube d 1)
```

### 994 · `Mosaic.lattice_unique`

```lean
@Mosaic.lattice_unique : ∀ {d : ℕ} {t : ℝ},
  0 < t →
    ∀ {x y z : PlaneWave.E d},
      Mosaic.lattice t y → Mosaic.lattice t z → x - y ∈ Mosaic.cube d t → x - z ∈ Mosaic.cube d t → y = z
```

### 995 · `Mosaic.grid_pack`

```lean
@Mosaic.grid_pack : ∀ {t : ℝ} (d n : ℕ), 0 < t → Mosaic.Packing (Mosaic.site t) (Mosaic.cube d t)
```

## [BoxLimits.lean](formal/BoxLimits.lean)

### 996 · `Mosaic.retained`

```lean
@Mosaic.retained : ∀ {d : ℕ} {t : ℝ} (x : PlaneWave.E d),
  ‖x‖ < t → ((t - ‖x‖) / t) ^ d ≤ PlaneWave.covariogram (Mosaic.cube d t) x
```

### 997 · `Mosaic.cube_limit`

```lean
@Mosaic.cube_limit : ∀ {d : ℕ} {t : ℕ → ℝ},
  Filter.Tendsto t Filter.atTop Filter.atTop →
    ∀ (x : PlaneWave.E d), Filter.Tendsto (fun n => PlaneWave.covariogram (Mosaic.cube d (t n)) x) Filter.atTop (nhds 1)
```

### 998 · `Mosaic.outer_lower`

```lean
@Mosaic.outer_lower : ∀ {d : ℕ} {Q : Set (PlaneWave.E d)} {I : Type} [Fintype I] [Nonempty I] {p : I → PlaneWave.E d},
  Mosaic.separate p Q →
    IsOpen Q →
      MeasureTheory.volume Q ≠ ⊤ →
        0 < MeasureTheory.volume.real Q →
          ∀ (x : PlaneWave.E d), PlaneWave.covariogram Q x ≤ PlaneWave.covariogram (Mosaic.outerBox p Q) x
```

## [BoxGeometry.lean](formal/BoxGeometry.lean)

### 999 · `Mosaic.cube_in`

```lean
@Mosaic.cube_in : ∀ {d n : ℕ} {t : ℝ} [NeZero n], Mosaic.cube d t ⊆ Mosaic.bigBox d n t
```

### 1000 · `Mosaic.box_in`

```lean
@Mosaic.box_in : ∀ {d n : ℕ} {t : ℝ}, 0 < n → 0 < t → Mosaic.bigBox d n t ⊆ Mosaic.cube d (3 * ↑n * t)
```

### 1001 · `Mosaic.box_fits`

```lean
@Mosaic.box_fits : ∀ {d n : ℕ} {t : ℝ}, 0 < n → 0 < t → PlaneWave.fits (Mosaic.bigBox d n t) (Mosaic.spanR d n t)
```

### 1002 · `Mosaic.ball_ratio`

```lean
@Mosaic.ball_ratio : ∀ {d n : ℕ} {t : ℝ} {D : Set (PlaneWave.E d)},
  0 < n →
    0 < t →
      Mosaic.fill / 2 * MeasureTheory.volume.real (Mosaic.bigBox d n t) ≤ MeasureTheory.volume.real D →
        MeasureTheory.volume.real (Metric.ball 0 (2 * Mosaic.spanR d n t)) ≤
          Mosaic.ratioBound d * MeasureTheory.volume.real D
```

## [PieceCover.lean](formal/PieceCover.lean)

### 1003 · `Mosaic.cube_pieces`

```lean
Mosaic.cube_pieces : ∀ (d : ℕ) (t : ℝ), Mosaic.Pieces (Mosaic.cube d t)
```

### 1004 · `Mosaic.joined_pieces`

```lean
@Mosaic.joined_pieces : ∀ {d : ℕ} {I : Type} [Fintype I] (p : I → PlaneWave.E d) {S : I → Set (PlaneWave.E d)},
  (∀ (i : I), Mosaic.Pieces (S i)) → Mosaic.Pieces (Mosaic.joined p S)
```

## [StripeStage.lean](formal/StripeStage.lean)

### 1005 · `Mosaic.stage`

```lean
@Mosaic.stage : ∀ {d : ℕ},
  2 ≤ d →
    Mosaic.LocalPatterns d →
      Mosaic.RellichPieces d →
        ∀ {t η : ℝ},
          0 < t →
            0 < η →
              η ≤ Mosaic.fill / 2 →
                ∃ n D,
                  0 < n ∧
                    PlaneWave.Admissible D ∧
                      PlaneWave.Admissible (Mosaic.bigBox d n t) ∧
                        D ⊆ Mosaic.bigBox d n t ∧
                          Mosaic.fill / 2 * MeasureTheory.volume.real (Mosaic.bigBox d n t) ≤
                              MeasureTheory.volume.real D ∧
                            ∀ (x : PlaneWave.E d),
                              |PlaneWave.covariogram D x -
                                    (Mosaic.fill * PlaneWave.covariogram (Mosaic.bigBox d n t) x +
                                      PlaneWave.taper (Mosaic.cube d t) PlaneWave.stripeCorr x)| ≤
                                3 * η / Mosaic.fill
```

## [StripeAssembly.lean](formal/StripeAssembly.lean)

### 1006 · `Mosaic.stripes_of_local`

```lean
@Mosaic.stripes_of_local : ∀ {d : ℕ},
  2 ≤ d → Mosaic.LocalPatterns d → Mosaic.RellichPieces d → Nonempty (PlaneWave.Stripes d)
```

### 1007 · `Mosaic.trace_of_local`

```lean
Mosaic.trace_of_local : (∀ (d : ℕ), 2 ≤ d → Mosaic.LocalPatterns d) →
  (∀ (d : ℕ), 2 ≤ d → Mosaic.RellichPieces d) → Upper.witnessBound → PlaneWave.TraceClaim
```

## [Subcubes.lean](formal/Subcubes.lean)

### 1008 · `Mosaic.centers_sep`

```lean
@Mosaic.centers_sep : ∀ {u : ℝ} (d n : ℕ), 0 < u → Mosaic.separate (Mosaic.centers u) (Mosaic.cube d u)
```

### 1009 · `Mosaic.part_inside`

```lean
@Mosaic.part_inside : ∀ {d n : ℕ} {t u : ℝ},
  0 < u → ↑n * u = t → Mosaic.outerBox (Mosaic.centers u) (Mosaic.cube d u) ⊆ Mosaic.cube d t
```

### 1010 · `Mosaic.partition_ae`

```lean
@Mosaic.partition_ae : ∀ {n : ℕ} {t u : ℝ} (d : ℕ),
  0 < u →
    0 < t → ↑n * u = t → Mosaic.outerBox (Mosaic.centers u) (Mosaic.cube d u) =ᵐ[MeasureTheory.volume] Mosaic.cube d t
```

## [FieldKernel.lean](formal/FieldKernel.lean)

### 1011 · `Mosaic.joint_continuous`

```lean
Mosaic.joint_continuous : ∀ (d : ℕ), Continuous Mosaic.joint
```

### 1012 · `Mosaic.law_by_pairs`

```lean
@Mosaic.law_by_pairs : ∀ {d : ℕ} {A : Type} [inst : Fintype A] {Q : Set (PlaneWave.E d)} {S : A → Set (PlaneWave.E d)}
  {w : A → ℝ} {η : ℝ},
  Mosaic.Tiles Q S w →
    (∀ (x : PlaneWave.E d),
        ∀ᵐ (r : PlaneWave.E d),
          |∑ a, w a * (Mosaic.mark (S a) r * Mosaic.mark (S a) (r + x)) -
                Mosaic.joint x * (Mosaic.mark Q r * Mosaic.mark Q (r + x))| ≤
            η * Mosaic.mark Q r) →
      Mosaic.LocalLaw Q S w η
```

## [FieldSamples.lean](formal/FieldSamples.lean)

### 1013 · `Mosaic.cell_sub`

```lean
@Mosaic.cell_sub : ∀ {d : ℕ} {A I : Type} {u : ℝ} (bit : A → I → Prop) (a : A) (i : I),
  Mosaic.cells u bit a i ⊆ Mosaic.cube d u
```

### 1014 · `Mosaic.cell_mark`

```lean
@Mosaic.cell_mark : ∀ {d : ℕ} {A I : Type} {u : ℝ} {p : I → PlaneWave.E d},
  Mosaic.separate p (Mosaic.cube d u) →
    ∀ (bit : A → I → Prop) {r : PlaneWave.E d} {i : I},
      r - p i ∈ Mosaic.cube d u →
        ∀ (a : A), Mosaic.mark (Mosaic.joined p (Mosaic.cells u bit a)) r = if bit a i then 1 else 0
```

### 1015 · `Mosaic.sample_patterns`

```lean
@Mosaic.sample_patterns : ∀ {d : ℕ} {I : Type} {Q : Set (PlaneWave.E d)} {η u : ℝ} {p : I → PlaneWave.E d} [Fintype I],
  Mosaic.BinaryField d →
    0 < η →
      IsOpen Q →
        MeasureTheory.volume Q ≠ ⊤ →
          Mosaic.separate p (Mosaic.cube d u) →
            Mosaic.outerBox p (Mosaic.cube d u) ⊆ Q →
              Mosaic.outerBox p (Mosaic.cube d u) =ᵐ[MeasureTheory.volume] Q →
                (∀ (r x : PlaneWave.E d) (i j : I),
                    r - p i ∈ Mosaic.cube d u →
                      r + x - p j ∈ Mosaic.cube d u → |Mosaic.joint (p j - p i) - Mosaic.joint x| ≤ η) →
                  ∃ A x S w, Mosaic.Tiles Q S w ∧ Mosaic.LocalLaw Q S w η ∧ ∀ (a : A), Mosaic.Pieces (S a)
```

## [FieldTransfer.lean](formal/FieldTransfer.lean)

### 1016 · `Mosaic.local_of_field`

```lean
@Mosaic.local_of_field : ∀ {d : ℕ}, Mosaic.BinaryField d → Mosaic.LocalPatterns d
```

### 1017 · `Mosaic.stripes_of_field`

```lean
@Mosaic.stripes_of_field : ∀ {d : ℕ},
  2 ≤ d → Mosaic.BinaryField d → Mosaic.RellichPieces d → Nonempty (PlaneWave.Stripes d)
```

### 1018 · `Mosaic.trace_of_field`

```lean
Mosaic.trace_of_field : (∀ (d : ℕ), 2 ≤ d → Mosaic.BinaryField d) →
  (∀ (d : ℕ), 2 ≤ d → Mosaic.RellichPieces d) → Upper.witnessBound → PlaneWave.TraceClaim
```

## [FiniteBits.lean](formal/FiniteBits.lean)

### 1019 · `Mosaic.finite_push`

```lean
@Mosaic.finite_push : ∀ {Ω A : Type} [inst : MeasurableSpace Ω] [inst_1 : Fintype A] [inst_2 : MeasurableSpace A]
  [MeasurableSingletonClass A] {f : Ω → A},
  Measurable f →
    ∀ (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
      ∃ w, Mosaic.Law w ∧ ∀ (g : A → ℝ), ∑ a, w a * g a = ∫ (x : Ω), g (f x) ∂μ
```

### 1020 · `Mosaic.binary_push`

```lean
@Mosaic.binary_push : ∀ {Ω : Type} [inst : MeasurableSpace Ω] {I : Type} [inst_1 : Fintype I] {S : I → Set Ω},
  (∀ (i : I), MeasurableSet (S i)) →
    ∀ (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
      ∃ w,
        Mosaic.Law w ∧
          (∀ (i : I), (∑ a, w a * if a i = true then 1 else 0) = ∫ (x : Ω), (S i).indicator 1 x ∂μ) ∧
            ∀ (i j : I),
              ∑ a, w a * ((if a i = true then 1 else 0) * if a j = true then 1 else 0) =
                ∫ (x : Ω), (S i).indicator 1 x * (S j).indicator 1 x ∂μ
```

## [StripeSlope.lean](formal/StripeSlope.lean)

### 1021 · `Mosaic.slope_mode`

```lean
@Mosaic.slope_mode : ∀ {d : ℕ} (j : ℕ) (x : PlaneWave.E d),
  ∫ (h : PlaneWave.E d), Mosaic.mode j (PlaneWave.angle x h) ∂Mosaic.slope d = Mosaic.fill * PlaneWave.harmonic j x
```

### 1022 · `Mosaic.mode_bound`

```lean
Mosaic.mode_bound : ∀ (j : ℕ) (t : ℝ), ‖Mosaic.mode j t‖ ≤ Mosaic.fill * PlaneWave.stripeWeight j
```

### 1023 · `Mosaic.mode_integral`

```lean
@Mosaic.mode_integral : ∀ {d : ℕ} (x : PlaneWave.E d) {f : PlaneWave.E d → ℝ},
  MeasureTheory.Integrable f (Mosaic.slope d) →
    (∀ (z : PlaneWave.E d), HasSum (fun j => Mosaic.mode j (PlaneWave.angle x z)) (f z - Mosaic.fill ^ 2)) →
      ∫ (z : PlaneWave.E d), f z ∂Mosaic.slope d = Mosaic.joint x
```

## [PhaseSample.lean](formal/PhaseSample.lean)

### 1024 · `Mosaic.sample_field`

```lean
@Mosaic.sample_field : ∀ {Ω : Type} [inst : MeasurableSpace Ω] (d : ℕ) {U : Set (ℝ × Ω)},
  MeasurableSet U →
    ∀ (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
      (∀ (t : ℝ), ∫ (θ : Ω), Mosaic.lit U t θ ∂μ = Mosaic.fill) →
        (∀ (r s : ℝ),
            HasSum (fun j => Mosaic.mode j (s - r))
              (∫ (θ : Ω), Mosaic.lit U r θ * Mosaic.lit U s θ ∂μ - Mosaic.fill ^ 2)) →
          Mosaic.BinaryField d
```

## [ArcEnergy.lean](formal/ArcEnergy.lean)

### 1025 · `Mosaic.chord`

```lean
Mosaic.chord : ∀ (t : ℝ), Complex.normSq (Complex.exp (↑(2 * t) * Complex.I) - 1) = 4 * Real.sin t ^ 2
```

### 1026 · `Mosaic.primitive_energy`

```lean
Mosaic.primitive_energy : ∀ (j : ℕ),
  2 * Complex.normSq (Mosaic.primitive (↑j + 1)) = Mosaic.fill * PlaneWave.stripeWeight j
```

### 1027 · `Mosaic.pair_series`

```lean
@Mosaic.pair_series : ∀ {f : ℤ → ℝ} {m t : ℝ},
  HasSum f m →
    f 0 = Mosaic.fill ^ 2 →
      (∀ (j : ℕ), f (↑j + 1) + f (-(↑j + 1)) = Mosaic.mode j t) →
        HasSum (fun j => Mosaic.mode j t) (m - Mosaic.fill ^ 2)
```

### 1028 · `Mosaic.mode_series`

```lean
@Mosaic.mode_series : ∀ {c : ℤ → ℂ} {m t : ℝ},
  c 0 = ↑Mosaic.fill →
    (∀ (n : ℤ), c (-n) = (starRingEnd ℂ) (c n)) →
      (∀ (n : ℤ), n ≠ 0 → c n = Mosaic.primitive n) →
        HasSum (fun n => Complex.normSq (c n) * Real.cos (↑n * t)) m →
          HasSum (fun j => Mosaic.mode j t) (m - Mosaic.fill ^ 2)
```

### 1029 · `Mosaic.shifted_real`

```lean
Mosaic.shifted_real : ∀ (c a b : ℂ),
  ((starRingEnd ℂ) (a * c) * (b * c)).re = Complex.normSq c * ((starRingEnd ℂ) a * b).re
```

## [ArcIndicator.lean](formal/ArcIndicator.lean)

### 1030 · `Mosaic.arc_meas`

```lean
Mosaic.arc_meas : MeasurableSet Mosaic.arc
```

### 1031 · `Mosaic.pulse_coe`

```lean
@Mosaic.pulse_coe : ∀ {x : ℝ}, x ∈ Set.Ioc 0 1 → Mosaic.pulse ↑x = if x ≤ Mosaic.fill then 1 else 0
```

### 1032 · `Mosaic.coeff_interval`

```lean
Mosaic.coeff_interval : ∀ (n : ℤ), Mosaic.coeff n = ∫ (x : ℝ) in 0..Mosaic.fill, (fourier (-n)) ↑x
```

### 1033 · `Mosaic.coeff_zero`

```lean
Mosaic.coeff_zero : Mosaic.coeff 0 = ↑Mosaic.fill
```

### 1034 · `Mosaic.coeff_neg`

```lean
Mosaic.coeff_neg : ∀ (n : ℤ), Mosaic.coeff (-n) = (starRingEnd ℂ) (Mosaic.coeff n)
```

### 1035 · `Mosaic.coeff_nonzero`

```lean
Mosaic.coeff_nonzero : ∀ (n : ℤ), n ≠ 0 → Mosaic.coeff n = Mosaic.primitive n
```

## [PhaseFourier.lean](formal/PhaseFourier.lean)

### 1036 · `Mosaic.phase_add`

```lean
Mosaic.phase_add : ∀ (n : ℤ) (x y : Mosaic.Phase), (fourier n) (x + y) = (fourier n) x * (fourier n) y
```

### 1037 · `Mosaic.shift_char`

```lean
Mosaic.shift_char : ∀ (n : ℤ) (r s : ℝ),
  ((starRingEnd ℂ) ((fourier n) (Mosaic.shift r)) * (fourier n) (Mosaic.shift s)).re = Real.cos (↑n * (s - r))
```

### 1038 · `Mosaic.shift_coeff`

```lean
Mosaic.shift_coeff : ∀ (n : ℤ) (r : ℝ),
  fourierCoeff (Mosaic.translated r) n = (fourier n) (Mosaic.shift r) * Mosaic.coeff n
```

### 1039 · `Mosaic.translated_mem`

```lean
Mosaic.translated_mem : ∀ (r : ℝ), MeasureTheory.MemLp (Mosaic.translated r) 2 Mosaic.uniform
```

### 1040 · `Mosaic.sample_repr`

```lean
Mosaic.sample_repr : ∀ (r : ℝ) (n : ℤ),
  inner ℂ (fourierBasis n) (Mosaic.sample r) = (fourier n) (Mosaic.shift r) * Mosaic.coeff n
```

### 1041 · `Mosaic.sample_inner`

```lean
Mosaic.sample_inner : ∀ (r s : ℝ),
  inner ℂ (Mosaic.sample r) (Mosaic.sample s) =
    ↑(∫ (x : Mosaic.Phase), Mosaic.gate (x + Mosaic.shift r) * Mosaic.gate (x + Mosaic.shift s) ∂Mosaic.uniform)
```

### 1042 · `Mosaic.phase_series`

```lean
Mosaic.phase_series : ∀ (r s : ℝ),
  HasSum (fun j => Mosaic.mode j (s - r))
    (∫ (x : Mosaic.Phase), Mosaic.gate (x + Mosaic.shift r) * Mosaic.gate (x + Mosaic.shift s) ∂Mosaic.uniform -
      Mosaic.fill ^ 2)
```

## [FieldClosed.lean](formal/FieldClosed.lean)

### 1043 · `Mosaic.phase_mean`

```lean
Mosaic.phase_mean : ∀ (t : ℝ), ∫ (x : Mosaic.Phase), Mosaic.gate (x + Mosaic.shift t) ∂Mosaic.uniform = Mosaic.fill
```

### 1044 · `Mosaic.binary_field`

```lean
Mosaic.binary_field : ∀ (d : ℕ), Mosaic.BinaryField d
```

### 1045 · `Mosaic.joint_zero`

```lean
Mosaic.joint_zero : ∀ (d : ℕ), Mosaic.joint 0 = Mosaic.fill
```

### 1046 · `Mosaic.stripe_mass`

```lean
Mosaic.stripe_mass : ∑' (n : ℕ), PlaneWave.stripeWeight n = 1 - Mosaic.fill
```

### 1047 · `Mosaic.stripes_of_compact`

```lean
@Mosaic.stripes_of_compact : ∀ {d : ℕ}, 2 ≤ d → Mosaic.RellichPieces d → Nonempty (PlaneWave.Stripes d)
```

### 1048 · `Mosaic.trace_of_compact`

```lean
Mosaic.trace_of_compact : (∀ (d : ℕ), 2 ≤ d → Mosaic.RellichPieces d) → Upper.witnessBound → PlaneWave.TraceClaim
```

## [WeakCut.lean](formal/WeakCut.lean)

### 1049 · `Mosaic.part_ae`

```lean
@Mosaic.part_ae : ∀ {d : ℕ} {U V : Set (PlaneWave.E d)} (h : V ⊆ U) (u : ↥(PlaneWave.State U)),
  ↑↑(Mosaic.part h u) =ᵐ[MeasureTheory.volume.restrict V] ↑↑u
```

### 1050 · `Mosaic.part_norm`

```lean
@Mosaic.part_norm : ∀ {d : ℕ} {U V : Set (PlaneWave.E d)} (h : V ⊆ U) (u : ↥(PlaneWave.State U)),
  ‖Mosaic.part h u‖ ^ 2 ≤ ‖u‖ ^ 2
```

### 1051 · `Mosaic.part_weak`

```lean
@Mosaic.part_weak : ∀ {d : ℕ} {U V : Set (PlaneWave.E d)} (h : V ⊆ U) {u : ↥(PlaneWave.State U)}
  {g : Fin d → ↥(PlaneWave.State U)},
  PlaneWave.WeakGradient U u g → PlaneWave.WeakGradient V (Mosaic.part h u) fun j => Mosaic.part h (g j)
```

### 1052 · `Mosaic.part_ball`

```lean
@Mosaic.part_ball : ∀ {d : ℕ} {U V : Set (PlaneWave.E d)} (h : V ⊆ U) {M : ℝ} {u : ↥(PlaneWave.State U)},
  u ∈ Mosaic.energyBall U M → Mosaic.part h u ∈ Mosaic.energyBall V M
```

## [L2Patch.lean](formal/L2Patch.lean)

### 1053 · `Mosaic.patch_ae`

```lean
@Mosaic.patch_ae : ∀ {d : ℕ} {U V D : Set (PlaneWave.E d)} (m : MeasurableSet D) (h : D ⊆ V) (u : ↥(PlaneWave.State V)),
  ↑↑(Mosaic.patch U m h u) =ᵐ[MeasureTheory.volume.restrict U] D.indicator ↑↑u
```

### 1054 · `Mosaic.patch_cont`

```lean
@Mosaic.patch_cont : ∀ {d : ℕ} {V D : Set (PlaneWave.E d)} (U : Set (PlaneWave.E d)) (m : MeasurableSet D) (h : D ⊆ V),
  Continuous (Mosaic.patch U m h)
```

## [CompactUnion.lean](formal/CompactUnion.lean)

### 1055 · `Mosaic.restore`

```lean
@Mosaic.restore : ∀ {d : ℕ} {V W : Set (PlaneWave.E d)} (v : MeasurableSet V) (w : MeasurableSet W)
  (u : ↥(PlaneWave.State (V ∪ W))),
  Mosaic.patch (V ∪ W) v ⋯ (Mosaic.part ⋯ u) + Mosaic.patch (V ∪ W) ⋯ ⋯ (Mosaic.part ⋯ u) = u
```

### 1056 · `Mosaic.compact_union`

```lean
@Mosaic.compact_union : ∀ {d : ℕ} {V W : Set (PlaneWave.E d)},
  MeasurableSet V → MeasurableSet W → PlaneWave.CompactH1 V → PlaneWave.CompactH1 W → PlaneWave.CompactH1 (V ∪ W)
```

## [ConvexTransfer.lean](formal/ConvexTransfer.lean)

### 1057 · `Mosaic.rellich_pieces`

```lean
@Mosaic.rellich_pieces : ∀ {d : ℕ}, Mosaic.ConvexRellich d → Mosaic.RellichPieces d
```

### 1058 · `Mosaic.stripes_of_convex`

```lean
@Mosaic.stripes_of_convex : ∀ {d : ℕ}, 2 ≤ d → Mosaic.ConvexRellich d → Nonempty (PlaneWave.Stripes d)
```

### 1059 · `Mosaic.trace_of_convex`

```lean
Mosaic.trace_of_convex : (∀ (d : ℕ), 2 ≤ d → Mosaic.ConvexRellich d) → Upper.witnessBound → PlaneWave.TraceClaim
```

## [HalfChord.lean](formal/HalfChord.lean)

### 1060 · `Rellich.moment`

```lean
@Rellich.moment : ∀ {X : Type} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → ℂ} {w : X → ℝ},
  MeasureTheory.Integrable w μ →
    (∀ (x : X), 0 ≤ w x) →
      ∫ (x : X), w x ∂μ ≤ 1 →
        MeasureTheory.Integrable (fun x => w x • f x) μ →
          MeasureTheory.Integrable (fun x => w x * ‖f x‖ ^ 2) μ →
            ‖∫ (x : X), w x • f x ∂μ‖ ^ 2 ≤ ∫ (x : X), w x * ‖f x‖ ^ 2 ∂μ
```

### 1061 · `Rellich.path_eq`

```lean
@Rellich.path_eq : ∀ {d : ℕ} (x y : PlaneWave.E d) (t : ℝ), Rellich.path x y t = (1 - t / 2) • x + (t / 2) • y
```

### 1062 · `Rellich.path_end`

```lean
@Rellich.path_end : ∀ {d : ℕ} (x y : PlaneWave.E d), Rellich.path x y 1 = Rellich.path y x 1
```

### 1063 · `Rellich.step_norm`

```lean
@Rellich.step_norm : ∀ {d : ℕ} (x y : PlaneWave.E d), ‖Rellich.step x y‖ ≤ ‖x - y‖
```

### 1064 · `Rellich.half_estimate`

```lean
@Rellich.half_estimate : ∀ {d : ℕ} {x y : PlaneWave.E d} {F : PlaneWave.E d → ℂ} {G : PlaneWave.E d → ℝ} {δ : ℝ},
  Continuous G →
    ContDiff ℝ 1 F →
      (∀ t ∈ Set.Icc 0 1, ‖(fderiv ℝ F (Rellich.path x y t)) (Rellich.step x y)‖ ^ 2 ≤ δ ^ 2 * G (Rellich.path x y t)) →
        ‖F (Rellich.path x y 1) - F x‖ ^ 2 ≤ δ ^ 2 * Rellich.cost G x y
```

## [Sweep.lean](formal/Sweep.lean)

### 1065 · `Rellich.on_bounded`

```lean
@Rellich.on_bounded : ∀ {X : Type} [inst : NormedAddCommGroup X] [ProperSpace X] [inst_2 : MeasurableSpace X]
  [BorelSpace X] {μ : MeasureTheory.Measure X} [MeasureTheory.IsLocallyFiniteMeasure μ] {S : Set X},
  Bornology.IsBounded S → ∀ {f : X → ℝ}, Continuous f → MeasureTheory.Integrable f (μ.restrict S)
```

### 1066 · `Rellich.cost_cont`

```lean
@Rellich.cost_cont : ∀ {d : ℕ} {G : PlaneWave.E d → ℝ}, Continuous G → Continuous (Function.uncurry (Rellich.cost G))
```

### 1067 · `Rellich.cost_pos`

```lean
@Rellich.cost_pos : ∀ {d : ℕ} {G : PlaneWave.E d → ℝ},
  (∀ (x : PlaneWave.E d), 0 ≤ G x) → ∀ (x y : PlaneWave.E d), 0 ≤ Rellich.cost G x y
```

### 1068 · `Rellich.slice_le`

```lean
@Rellich.slice_le : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {G : PlaneWave.E d → ℝ},
  (∀ (x : PlaneWave.E d), 0 ≤ G x) →
    MeasureTheory.Integrable G MeasureTheory.volume →
      ∀ (y : PlaneWave.E d) {t : ℝ},
        t ∈ Set.Icc 0 1 → ∫ (x : PlaneWave.E d) in V, G (Rellich.path x y t) ≤ 2 ^ d * ∫ (x : PlaneWave.E d), G x
```

### 1069 · `Rellich.sweep`

```lean
@Rellich.sweep : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {G : PlaneWave.E d → ℝ},
  Bornology.IsBounded V →
    Continuous G →
      (∀ (x : PlaneWave.E d), 0 ≤ G x) →
        MeasureTheory.Integrable G MeasureTheory.volume →
          ∀ (y : PlaneWave.E d), ∫ (x : PlaneWave.E d) in V, Rellich.cost G x y ≤ 2 ^ d * ∫ (x : PlaneWave.E d), G x
```

### 1070 · `Rellich.cost_total`

```lean
@Rellich.cost_total : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {G : PlaneWave.E d → ℝ},
  Bornology.IsBounded V →
    Continuous G →
      (∀ (x : PlaneWave.E d), 0 ≤ G x) →
        MeasureTheory.Integrable G MeasureTheory.volume →
          ∫ (z : PlaneWave.E d × PlaneWave.E d),
              Rellich.cost G z.1 z.2 ∂(MeasureTheory.volume.restrict V).prod (MeasureTheory.volume.restrict V) ≤
            MeasureTheory.volume.real V * (2 ^ d * ∫ (x : PlaneWave.E d), G x)
```

## [PairFatou.lean](formal/PairFatou.lean)

### 1071 · `Rellich.eventual_bound`

```lean
@Rellich.eventual_bound : ∀ {X : Type} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X} {f : X → ℝ}
  {a b : ℕ → X → ℝ} {C : ℝ},
  MeasureTheory.Integrable f μ →
    (∀ (x : X), 0 ≤ f x) →
      (∀ (j : ℕ), MeasureTheory.Integrable (b j) μ) →
        (∀ (j : ℕ) (x : X), 0 ≤ b j x) →
          (∀ᵐ (x : X) ∂μ, Filter.Tendsto (fun j => a j x) Filter.atTop (nhds (f x))) →
            (∀ᵐ (x : X) ∂μ, ∀ᶠ (j : ℕ) in Filter.atTop, a j x ≤ b j x) →
              (∀ (j : ℕ), ∫ (x : X), b j x ∂μ ≤ C) → ∫ (x : X), f x ∂μ ≤ C
```

### 1072 · `Rellich.osc_int`

```lean
@Rellich.osc_int : ∀ {X : Type} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure μ] {f : X → ℂ},
  MeasureTheory.MemLp f 2 μ → MeasureTheory.Integrable (Rellich.oscillation f) (μ.prod μ)
```

### 1073 · `Rellich.select_constant`

```lean
@Rellich.select_constant : ∀ {X : Type} [inst : MeasurableSpace X] {μ : MeasureTheory.Measure X}
  [MeasureTheory.IsFiniteMeasure μ] {f : X → ℂ} {C : ℝ},
  MeasureTheory.MemLp f 2 μ →
    0 ≤ C →
      ∫ (z : X × X), Rellich.oscillation f z ∂μ.prod μ ≤ μ.real Set.univ * C → ∃ c, ∫ (x : X), ‖f x - c‖ ^ 2 ∂μ ≤ C
```

## [ChordLimit.lean](formal/ChordLimit.lean)

### 1074 · `Rellich.one_side`

```lean
@Rellich.one_side : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {u : ↥(PlaneWave.State V)} {M δ : ℝ}
  (a : Rellich.Regular V u M),
  PlaneWave.fits V δ →
    ∀ {x y : PlaneWave.E d},
      x ∈ V →
        y ∈ V →
          ∀ᶠ (n : ℕ) in Filter.atTop, ‖a.F n (Rellich.path x y 1) - a.F n x‖ ^ 2 ≤ δ ^ 2 * Rellich.cost (a.G n) x y
```

### 1075 · `Rellich.both_sides`

```lean
@Rellich.both_sides : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {u : ↥(PlaneWave.State V)} {M δ : ℝ}
  (a : Rellich.Regular V u M),
  PlaneWave.fits V δ →
    ∀ {x y : PlaneWave.E d},
      x ∈ V →
        y ∈ V →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            Rellich.oscillation (a.F n) (x, y) ≤ 2 * δ ^ 2 * (Rellich.cost (a.G n) x y + Rellich.cost (a.G n) y x)
```

### 1076 · `Rellich.approximation`

```lean
@Rellich.approximation : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {u : ↥(PlaneWave.State V)} {M δ : ℝ}
  (a : Rellich.Regular V u M),
  PlaneWave.fits V δ →
    Bornology.IsBounded V → MeasurableSet V → ∃ c, ∫ (x : PlaneWave.E d) in V, ‖↑↑u x - c‖ ^ 2 ≤ 4 * 2 ^ d * δ ^ 2 * M
```

## [Blur.lean](formal/Blur.lean)

### 1077 · `Rellich.extend_int`

```lean
@Rellich.extend_int : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (u : ↥(PlaneWave.State V)),
  Bornology.IsBounded V → MeasurableSet V → MeasureTheory.Integrable (Rellich.extend u) MeasureTheory.volume
```

### 1078 · `Rellich.square_int`

```lean
@Rellich.square_int : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (u : ↥(PlaneWave.State V)),
  MeasurableSet V → MeasureTheory.Integrable (fun z => ‖Rellich.extend u z‖ ^ 2) MeasureTheory.volume
```

### 1079 · `Rellich.density_int`

```lean
@Rellich.density_int : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0) (u : ↥(PlaneWave.State V)),
  MeasurableSet V → MeasureTheory.Integrable (Rellich.density φ u) MeasureTheory.volume
```

### 1080 · `Rellich.density_cont`

```lean
@Rellich.density_cont : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0) (u : ↥(PlaneWave.State V)),
  MeasurableSet V → Continuous (Rellich.density φ u)
```

### 1081 · `Rellich.density_mass`

```lean
@Rellich.density_mass : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0) (u : ↥(PlaneWave.State V)),
  MeasurableSet V → ∫ (z : PlaneWave.E d), Rellich.density φ u z = ‖u‖ ^ 2
```

### 1082 · `Rellich.blur_smooth`

```lean
@Rellich.blur_smooth : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0) (u : ↥(PlaneWave.State V)),
  Bornology.IsBounded V → MeasurableSet V → ContDiff ℝ 1 (Rellich.blur φ u)
```

### 1083 · `Rellich.blur_estimate`

```lean
@Rellich.blur_estimate : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0) (u : ↥(PlaneWave.State V)),
  Bornology.IsBounded V → MeasurableSet V → ∀ (x : PlaneWave.E d), ‖Rellich.blur φ u x‖ ^ 2 ≤ Rellich.density φ u x
```

## [Interior.lean](formal/Interior.lean)

### 1084 · `Rellich.extended_mul`

```lean
@Rellich.extended_mul : ∀ {d : ℕ} {V : Set (PlaneWave.E d)},
  MeasurableSet V →
    ∀ (u : ↥(PlaneWave.State V)) (w : PlaneWave.E d → ℝ),
      ∫ (z : PlaneWave.E d), w z • Rellich.extend u z = ∫ (z : PlaneWave.E d) in V, ↑↑u z * ↑(w z)
```

### 1085 · `Rellich.blur_deriv`

```lean
@Rellich.blur_deriv : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0),
  Bornology.IsBounded V →
    MeasurableSet V →
      ∀ (u : ↥(PlaneWave.State V)) (x v : PlaneWave.E d),
        (fderiv ℝ (Rellich.blur φ u) x) v =
          ∫ (z : PlaneWave.E d) in V, ↑↑u z * ↑((fderiv ℝ (φ.normed MeasureTheory.volume) (x - z)) v)
```

### 1086 · `Rellich.interior_deriv`

```lean
@Rellich.interior_deriv : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} (φ : ContDiffBump 0) {u : ↥(PlaneWave.State V)}
  {g : Fin d → ↥(PlaneWave.State V)},
  Bornology.IsBounded V →
    MeasurableSet V →
      PlaneWave.WeakGradient V u g →
        ∀ {x : PlaneWave.E d},
          Metric.closedBall x φ.rOut ⊆ V →
            ∀ (j : Fin d), (fderiv ℝ (Rellich.blur φ u) x) (EuclideanSpace.single j 1) = Rellich.blur φ (g j) x
```

## [ChordInterior.lean](formal/ChordInterior.lean)

### 1087 · `Rellich.shrinking`

```lean
Rellich.shrinking : ∀ (d : ℕ), Filter.Tendsto (fun n => (Rellich.kernel d n).rOut) Filter.atTop (nhds 0)
```

### 1088 · `Rellich.blur_limit`

```lean
@Rellich.blur_limit : ∀ {d : ℕ} {V : Set (PlaneWave.E d)},
  Bornology.IsBounded V →
    MeasurableSet V →
      ∀ (u : ↥(PlaneWave.State V)),
        ∀ᵐ (x : PlaneWave.E d) ∂MeasureTheory.volume.restrict V,
          Filter.Tendsto (fun n => Rellich.blur (Rellich.kernel d n) u x) Filter.atTop (nhds (↑↑u x))
```

### 1089 · `Rellich.inner_balls`

```lean
@Rellich.inner_balls : ∀ {d : ℕ} {V : Set (PlaneWave.E d)},
  IsOpen V →
    Convex ℝ V →
      ∀ {x y : PlaneWave.E d},
        x ∈ V →
          y ∈ V →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ t ∈ Set.Icc 0 1, Metric.closedBall (Rellich.path x y t) (Rellich.kernel d n).rOut ⊆ V
```

### 1090 · `Rellich.derivative_sq`

```lean
@Rellich.derivative_sq : ∀ {d : ℕ} (L : PlaneWave.E d →L[ℝ] ℂ) (v : PlaneWave.E d),
  ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ j, ‖L (EuclideanSpace.single j 1)‖ ^ 2
```

## [Poincare.lean](formal/Poincare.lean)

### 1091 · `Rellich.poincare`

```lean
@Rellich.poincare : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {u : ↥(PlaneWave.State V)} {g : Fin d → ↥(PlaneWave.State V)}
  {δ : ℝ},
  Bornology.IsBounded V →
    IsOpen V →
      Convex ℝ V →
        PlaneWave.fits V δ →
          PlaneWave.WeakGradient V u g →
            ∃ z, ∫ (x : PlaneWave.E d) in V, ‖↑↑u x - z‖ ^ 2 ≤ 4 * 2 ^ d * δ ^ 2 * PlaneWave.dirichlet g
```

## [ConvexMesh.lean](formal/ConvexMesh.lean)

### 1092 · `Rellich.convex_cube`

```lean
Rellich.convex_cube : ∀ (d : ℕ) (t : ℝ), Convex ℝ (Mosaic.cube d t)
```

### 1093 · `Rellich.mesh_exists`

```lean
@Rellich.mesh_exists : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {δ : ℝ},
  Bornology.IsBounded V → IsOpen V → Convex ℝ V → 0 < δ → ∃ n, Nonempty (Rellich.Mesh V δ (Mosaic.Grid d n))
```

### 1094 · `Rellich.split_norm`

```lean
@Rellich.split_norm : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {δ : ℝ} {I : Type} [inst : Fintype I] (A : Rellich.Mesh V δ I)
  (u : ↥(PlaneWave.State V)), ‖u‖ ^ 2 = ∑ i, ‖Mosaic.part ⋯ u‖ ^ 2
```

### 1095 · `Rellich.split_energy`

```lean
@Rellich.split_energy : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {δ : ℝ} {I : Type} [inst : Fintype I]
  (A : Rellich.Mesh V δ I) (g : Fin d → ↥(PlaneWave.State V)),
  (∑ i, PlaneWave.dirichlet fun j => Mosaic.part ⋯ (g j)) = PlaneWave.dirichlet g
```

## [CellSpan.lean](formal/CellSpan.lean)

### 1096 · `Rellich.sum_ae`

```lean
@Rellich.sum_ae : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {I : Type} (f : I → ↥(PlaneWave.State V)) (s : Finset I),
  ∀ᵐ (x : PlaneWave.E d) ∂MeasureTheory.volume.restrict V, ↑↑(∑ i ∈ s, f i) x = ∑ i ∈ s, ↑↑(f i) x
```

### 1097 · `Rellich.cell_value`

```lean
@Rellich.cell_value : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {δ : ℝ} {I : Type} [inst : Fintype I] (A : Rellich.Mesh V δ I)
  (h : Bornology.IsBounded V) (c : I → ℂ) (i : I),
  ↑↑(∑ j, c j • Rellich.basisCell A h j) =ᵐ[MeasureTheory.volume.restrict (A.P i)] fun x => c i
```

### 1098 · `Rellich.cell_error`

```lean
@Rellich.cell_error : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {δ : ℝ} {I : Type} [inst : Fintype I] (A : Rellich.Mesh V δ I)
  (h : Bornology.IsBounded V) (c : I → ℂ) (u : ↥(PlaneWave.State V)) (i : I),
  ‖Mosaic.part ⋯ (u - ∑ j, c j • Rellich.basisCell A h j)‖ ^ 2 =
    ∫ (x : PlaneWave.E d) in A.P i, ‖↑↑(Mosaic.part ⋯ u) x - c i‖ ^ 2
```

## [FiniteApprox.lean](formal/FiniteApprox.lean)

### 1099 · `Rellich.approximate`

```lean
@Rellich.approximate : ∀ {d : ℕ} {V : Set (PlaneWave.E d)} {M δ : ℝ} {I : Type} [Fintype I] (A : Rellich.Mesh V δ I)
  (h : Bornology.IsBounded V) {u : ↥(PlaneWave.State V)},
  u ∈ Mosaic.energyBall V M →
    ∃ v ∈ Submodule.span ℂ (Set.range (Rellich.basisCell A h)), ‖u - v‖ ^ 2 ≤ 4 * 2 ^ d * δ ^ 2 * max M 0
```

### 1100 · `Rellich.small_scale`

```lean
Rellich.small_scale : ∀ (d : ℕ) (M : ℝ) {ε : ℝ}, 0 < ε → ∃ δ, 0 < δ ∧ 4 * 2 ^ d * δ ^ 2 * max M 0 < ε ^ 2
```

### 1101 · `Rellich.energy_totallyBounded`

```lean
@Rellich.energy_totallyBounded : ∀ {d : ℕ} {V : Set (PlaneWave.E d)},
  Bornology.IsBounded V → IsOpen V → Convex ℝ V → ∀ (M : ℝ), TotallyBounded (Mosaic.energyBall V M)
```

## [RellichClosed.lean](formal/RellichClosed.lean)

### 1102 · `Rellich.convex_rellich`

```lean
Rellich.convex_rellich : ∀ (d : ℕ), Mosaic.ConvexRellich d
```

### 1103 · `Rellich.stripes`

```lean
Rellich.stripes : ∀ (d : ℕ), 2 ≤ d → Nonempty (PlaneWave.Stripes d)
```

### 1104 · `Rellich.trace_of_witness`

```lean
Rellich.trace_of_witness : Upper.witnessBound → PlaneWave.TraceClaim
```

## [ScaledDual.lean](formal/ScaledDual.lean)

### 1105 · `GlobalDual.floor_cont`

```lean
GlobalDual.floor_cont : Continuous Upper.floorS
```

### 1106 · `GlobalDual.trial_mem`

```lean
@GlobalDual.trial_mem : ∀ {p : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ → MeasureTheory.MemLp (GlobalDual.trial p) 2 Upper.μ₁
```

### 1107 · `GlobalDual.dual_point`

```lean
@GlobalDual.dual_point : ∀ {h p a k v : ℝ},
  3 / 20 ≤ h →
    0 ≤ v →
      p * v = 0 →
        have u := h * p;
        have b := (12 / 25 - 3 / 10) * u + k;
        have r := h * (a - 12 / 25 * u - k);
        b * u + max 0 (a - b) ^ 2 / (3 / 10) ≤ (h * a + r) * p + 150 * (r + v) ^ 2
```

### 1108 · `GlobalDual.scaled_bound`

```lean
@GlobalDual.scaled_bound : ∀ {p v : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ →
    (∀ᵐ (s : ℝ) ∂Upper.μ₁, 0 ≤ v s) →
      (∀ᵐ (s : ℝ) ∂Upper.μ₁, p s * v s = 0) →
        ∀ {L : ℝ → ℝ},
          MeasureTheory.Integrable L Upper.μ₁ →
            (∀ᵐ (s : ℝ) ∂Upper.μ₁,
                (Upper.floorS s * Upper.source s + GlobalDual.gap p s) * p s + 150 * (GlobalDual.gap p s + v s) ^ 2 ≤
                  L s) →
              Upper.windowDual (3 / 10) (GlobalDual.trial p) ≤ ∫ (s : ℝ), L s ∂Upper.μ₁
```

### 1109 · `GlobalDual.trace_by_trial`

```lean
@GlobalDual.trace_by_trial : ∀ {p : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ →
    Upper.windowDual (3 / 10) (GlobalDual.trial p) ≤ 73255 / 100000 → PlaneWave.TraceClaim
```

## [ScoreBound.lean](formal/ScoreBound.lean)

### 1110 · `GlobalDual.l1_bound`

```lean
@GlobalDual.l1_bound : ∀ {p : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ → Upper.massSq p ≤ 2 → ∫ (s : ℝ), |p s| ∂Upper.μ₁ ≤ 6
```

### 1111 · `GlobalDual.score_point`

```lean
@GlobalDual.score_point : ∀ {a b r t p v : ℝ},
  |a - b| ≤ 1 / 10 ^ 7 →
    |r - t| ≤ 1 / 10 ^ 5 →
      (a + r) * p + 150 * (r + v) ^ 2 ≤ (b + t) * p + 300 * (t + v) ^ 2 + 11 / 10 ^ 6 * |p| + 3 / 10 ^ 8
```

### 1112 · `GlobalDual.trace_of_score`

```lean
@GlobalDual.trace_of_score : ∀ {p S R v : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ →
    Upper.massSq p ≤ 2 →
      (∀ᵐ (s : ℝ) ∂Upper.μ₁, 0 ≤ v s) →
        (∀ᵐ (s : ℝ) ∂Upper.μ₁, p s * v s = 0) →
          MeasureTheory.Integrable (GlobalDual.score p S R) Upper.μ₁ →
            MeasureTheory.Integrable (GlobalDual.fault R v) Upper.μ₁ →
              (∀ s ∈ Upper.window, |Upper.floorS s * Upper.source s - Upper.floorS s * S s| ≤ 1 / 10 ^ 7) →
                (∀ s ∈ Upper.window, |GlobalDual.gap p s - R s| ≤ 1 / 10 ^ 5) →
                  ∫ (s : ℝ), GlobalDual.score p S R s ∂Upper.μ₁ ≤ 73244 / 100000 →
                    ∫ (s : ℝ), GlobalDual.fault R v s ∂Upper.μ₁ ≤ 1 / 10 ^ 7 → PlaneWave.TraceClaim
```

## [ModeFactor.lean](formal/ModeFactor.lean)

### 1113 · `GlobalDual.cos_bounds`

```lean
@GlobalDual.cos_bounds : ∀ {x : ℝ},
  0 ≤ x →
    x ≤ 1 →
      ∑ i ∈ Finset.range 6, (-1) ^ i * GlobalDual.cosine x i ≤ Real.cos x ∧
        Real.cos x ≤ ∑ i ∈ Finset.range 7, (-1) ^ i * GlobalDual.cosine x i
```

### 1114 · `GlobalDual.cos_at`

```lean
@GlobalDual.cos_at : ∀ {j l u : ℝ},
  0 ≤ j →
    j ≤ 3 →
      l ≤ ∑ i ∈ Finset.range 6, (-1) ^ i * GlobalDual.cosine (3.14159265358979323847 * j / 25) i →
        ∑ i ∈ Finset.range 7, (-1) ^ i * GlobalDual.cosine (3.14159265358979323846 * j / 25) i ≤ u →
          l ≤ Real.cos (Real.pi * j / 25) ∧ Real.cos (Real.pi * j / 25) ≤ u
```

### 1115 · `GlobalDual.factor_bound`

```lean
@GlobalDual.factor_bound : ∀ {j s t l u a b w : ℝ},
  0 < j →
    s ≤ 2 * Real.sin (Real.pi * j * (12 / 25)) ^ 2 →
      2 * Real.sin (Real.pi * j * (12 / 25)) ^ 2 ≤ t →
        0 ≤ s →
          0 ≤ l →
            0 ≤ a →
              0 ≤ w - 5 / 10 ^ 11 →
                l ≤ Real.exp (-(Coercive.Y j / 2)) →
                  Real.exp (-(Coercive.Y j / 2)) ≤ u →
                    a ^ 2 ≤ 8 * 3.14159265358979323846 * Coercive.Y j →
                      8 * 3.14159265358979323847 * Coercive.Y j ≤ b ^ 2 →
                        0 ≤ b →
                          (w - 5 / 10 ^ 11) * (3.14159265358979323847 ^ 2 * j ^ 2 * (12 / 25) * b * 4) ≤ s * l →
                            t * u ≤ (w + 5 / 10 ^ 11) * (3.14159265358979323846 ^ 2 * j ^ 2 * (12 / 25) * a * 4) →
                              |GlobalDual.factor j - w| ≤ 5 / 10 ^ 11
```

## [Factors.lean](formal/Factors.lean)

### 1116 · `GlobalDual.exp_at`

```lean
GlobalDual.exp_at : 0.4607037809989 ≤ Real.exp (-(31 / 40)) ∧ Real.exp (-(31 / 40)) ≤ 0.4607037809990
```

### 1117 · `GlobalDual.sine_formula`

```lean
GlobalDual.sine_formula : ∀ (x : ℝ), 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x)
```

### 1118 · `GlobalDual.factor1`

```lean
GlobalDual.factor1 : |GlobalDual.factor 1 - 775977920246 / 10 ^ 14| ≤ 5 / 10 ^ 11
```

### 1119 · `GlobalDual.factor2`

```lean
GlobalDual.factor2 : |GlobalDual.factor 2 - 149579766 / 10 ^ 14| ≤ 5 / 10 ^ 11
```

### 1120 · `GlobalDual.factor3`

```lean
GlobalDual.factor3 : |GlobalDual.factor 3 - 56500525 / 10 ^ 14| ≤ 5 / 10 ^ 11
```

## [KernelTaylor.lean](formal/KernelTaylor.lean)

### 1121 · `GlobalDual.trunc_error`

```lean
@GlobalDual.trunc_error : ∀ {x a : ℝ} (n : ℕ),
  0 ≤ x → x ≤ a → |Real.exp (-x) - PlaneWave.truncExp (2 * n + 1) x| ≤ a ^ (2 * n + 2) / ↑(2 * n + 2).factorial
```

### 1122 · `GlobalDual.floor_bound`

```lean
@GlobalDual.floor_bound : ∀ {s : ℝ}, s ∈ Upper.window → Upper.floorS s ≤ 16
```

### 1123 · `GlobalDual.src_error`

```lean
GlobalDual.src_error : ∀ s ∈ Upper.window,
  |Upper.floorS s * Upper.source s - Upper.floorS s * GlobalDual.src s| ≤ 1 / 10 ^ 7
```

### 1124 · `GlobalDual.exact_factor`

```lean
GlobalDual.exact_factor : ∀ (j s t : ℝ),
  Upper.floorS s * Upper.mode j (s, t) * Upper.floorS t =
    GlobalDual.factor j * Real.exp (-((s - t) ^ 2 / (8 * Coercive.Y j))) *
      (Upper.floorS s + Upper.floorS t + 2 * Coercive.Y j) ^ 2
```

### 1125 · `GlobalDual.piece_error`

```lean
@GlobalDual.piece_error : ∀ {j w : ℝ},
  31 / 20 ≤ Coercive.Y j →
    Coercive.Y j ≤ 14 →
      |w| ≤ 1 →
        |GlobalDual.factor j - w| ≤ 5 / 10 ^ 11 →
          ∀ (s t : ℝ),
            s ∈ Upper.window →
              t ∈ Upper.window →
                |Upper.floorS s * Upper.mode j (s, t) * Upper.floorS t - GlobalDual.piece j w (s, t)| ≤ 36 / 10 ^ 8
```

## [ActionError.lean](formal/ActionError.lean)

### 1126 · `GlobalDual.model_cont`

```lean
GlobalDual.model_cont : Continuous GlobalDual.model
```

### 1127 · `GlobalDual.model_error`

```lean
GlobalDual.model_error : ∀ (s t : ℝ),
  s ∈ Upper.window →
    t ∈ Upper.window → |Upper.floorS s * Upper.limitK (s, t) * Upper.floorS t - GlobalDual.model (s, t)| ≤ 11 / 10 ^ 7
```

### 1128 · `GlobalDual.action_error`

```lean
@GlobalDual.action_error : ∀ {p : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ →
    Upper.massSq p ≤ 2 →
      ∀ s ∈ Upper.window,
        |Upper.floorS s * Upper.action Upper.limitK (GlobalDual.trial p) s - Upper.action GlobalDual.model p s| ≤
          66 / 10 ^ 7
```

### 1129 · `GlobalDual.residual_error`

```lean
@GlobalDual.residual_error : ∀ {p : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ →
    Upper.massSq p ≤ 2 → ∀ s ∈ Upper.window, |GlobalDual.gap p s - GlobalDual.residual p s| ≤ 1 / 10 ^ 5
```

## [MomentTarget.lean](formal/MomentTarget.lean)

### 1130 · `GlobalDual.slack_pos`

```lean
GlobalDual.slack_pos : ∀ᵐ (s : ℝ) ∂Upper.μ₁, 0 ≤ GlobalDual.slack s
```

### 1131 · `GlobalDual.slack_zero`

```lean
GlobalDual.slack_zero : ∀ (P : ℝ → ℝ) (s : ℝ), GlobalDual.active P s * GlobalDual.slack s = 0
```

### 1132 · `GlobalDual.cont_mem`

```lean
@GlobalDual.cont_mem : ∀ {f : ℝ → ℝ}, Continuous f → MeasureTheory.MemLp f 2 Upper.μ₁
```

### 1133 · `GlobalDual.slack_mem`

```lean
GlobalDual.slack_mem : MeasureTheory.MemLp GlobalDual.slack 2 Upper.μ₁
```

### 1134 · `GlobalDual.src_mem`

```lean
GlobalDual.src_mem : MeasureTheory.MemLp (GlobalDual.trial GlobalDual.src) 2 Upper.μ₁
```

### 1135 · `GlobalDual.residual_mem`

```lean
@GlobalDual.residual_mem : ∀ {p : ℝ → ℝ},
  MeasureTheory.MemLp p 2 Upper.μ₁ → MeasureTheory.MemLp (GlobalDual.residual p) 2 Upper.μ₁
```

### 1136 · `GlobalDual.trace_of_moments`

```lean
@GlobalDual.trace_of_moments : ∀ {P : ℝ → ℝ}, Continuous P → GlobalDual.moments P → PlaneWave.TraceClaim
```

## [DigitIntegral.lean](formal/DigitIntegral.lean)

### 1137 · `GlobalDual.read_zero`

```lean
GlobalDual.read_zero : ∀ (n : ℕ) (s : ℝ), GlobalDual.readPoly n 0 s = 0
```

### 1138 · `GlobalDual.read_sound`

```lean
@GlobalDual.read_sound : ∀ {p m : ℕ} {s r : ℝ},
  PlaneWave.Packed.D s p m r →
    m < PlaneWave.Packed.base → ∀ {n : ℕ}, p < PlaneWave.Packed.base ^ n → GlobalDual.readPoly n p s = r
```

### 1139 · `GlobalDual.read_cont`

```lean
GlobalDual.read_cont : ∀ (n p : ℕ), Continuous (GlobalDual.readPoly n p)
```

### 1140 · `GlobalDual.unit_eq`

```lean
@GlobalDual.unit_eq : ∀ {N k : ℕ},
  k + 1 ≤ N → ∀ (x : ℕ), ↑(GlobalDual.unitMoment N k x) = ↑(GlobalDual.common N) * ((↑x / 20) ^ (k + 1) / (↑k + 1))
```

### 1141 · `GlobalDual.prim_eq`

```lean
@GlobalDual.prim_eq : ∀ {N k n : ℕ},
  k + n ≤ N →
    ∀ (p a b : ℕ),
      a ≤ b →
        ↑(GlobalDual.common N) * ∫ (s : ℝ) in Set.Ioc (↑a / 20) (↑b / 20), s ^ k * GlobalDual.readPoly n p s =
          ↑(GlobalDual.prim N b n k p) - ↑(GlobalDual.prim N a n k p)
```

## [PackedIntegral.lean](formal/PackedIntegral.lean)

### 1142 · `GlobalDual.decode`

```lean
@GlobalDual.decode : ∀ {v : PlaneWave.Packed.P} {n : ℕ} {s r : ℝ},
  PlaneWave.Packed.Holds s v r →
    GlobalDual.fitsCode v n → r * ↑v.d = GlobalDual.readPoly n v.p s - GlobalDual.readPoly n v.n s
```

### 1143 · `GlobalDual.integral_eq`

```lean
@GlobalDual.integral_eq : ∀ {v : PlaneWave.Packed.P} {n a b : ℕ} {f : ℝ → ℝ},
  (∀ (s : ℝ), PlaneWave.Packed.Holds s v (f s)) →
    GlobalDual.fitsCode v n →
      a ≤ b →
        ↑(GlobalDual.common n) * ↑v.d * ∫ (s : ℝ) in Set.Ioc (↑a / 20) (↑b / 20), f s =
          ↑(GlobalDual.positive v n a b) - ↑(GlobalDual.negative v n a b)
```

### 1144 · `GlobalDual.integral_le`

```lean
@GlobalDual.integral_le : ∀ {v : PlaneWave.Packed.P} {n a b c d : ℕ} {f : ℝ → ℝ},
  (∀ (s : ℝ), PlaneWave.Packed.Holds s v (f s)) →
    a ≤ b →
      0 < d → GlobalDual.checkIntegral v n a b c d = true → ∫ (s : ℝ) in Set.Ioc (↑a / 20) (↑b / 20), f s ≤ ↑c / ↑d
```

## [TrialCode.lean](formal/TrialCode.lean)

## [TrialNorm.lean](formal/TrialNorm.lean)

### 1145 · `GlobalDual.evaluate_cont`

```lean
GlobalDual.evaluate_cont : ∀ (xs : List (ℕ × ℕ)), Continuous (GlobalDual.evaluate xs)
```

### 1146 · `GlobalDual.candidate_cont`

```lean
GlobalDual.candidate_cont : Continuous GlobalDual.candidate
```

### 1147 · `GlobalDual.encode_sound`

```lean
GlobalDual.encode_sound : ∀ (xs : List (ℕ × ℕ)) (s : ℝ),
  PlaneWave.Packed.Holds s (GlobalDual.encode xs) (GlobalDual.evaluate xs s)
```

### 1148 · `GlobalDual.candidate_sound`

```lean
GlobalDual.candidate_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.trialCode (GlobalDual.candidate s)
```

### 1149 · `GlobalDual.norm_check`

```lean
GlobalDual.norm_check : GlobalDual.checkIntegral GlobalDual.normCode 117 4 320 2 1 = true
```

### 1150 · `GlobalDual.candidate_norm`

```lean
GlobalDual.candidate_norm : Upper.massSq (GlobalDual.active GlobalDual.candidate) ≤ 2
```

## [ActionCode.lean](formal/ActionCode.lean)

## [ScoreCode.lean](formal/ScoreCode.lean)

### 1151 · `GlobalDual.score_check`

```lean
GlobalDual.score_check : GlobalDual.checkIntegral GlobalDual.linearCode 219 4 320 73244 100000 = true
```

### 1152 · `GlobalDual.loss_check`

```lean
GlobalDual.loss_check : GlobalDual.lossTest (GlobalDual.lossCode GlobalDual.lowGap)
    (GlobalDual.lossCode GlobalDual.midGap) (GlobalDual.lossCode GlobalDual.mainGap) 321 =
  true
```

## [ScoreSound.lean](formal/ScoreSound.lean)

### 1153 · `GlobalDual.low_sound`

```lean
GlobalDual.low_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.lowCode (GlobalDual.lowFun s)
```

### 1154 · `GlobalDual.high_sound`

```lean
GlobalDual.high_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.highCode (GlobalDual.highFun s)
```

### 1155 · `GlobalDual.src_sound`

```lean
GlobalDual.src_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.polySrc (GlobalDual.src s)
```

### 1156 · `GlobalDual.main_sound`

```lean
GlobalDual.main_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.mainGap (GlobalDual.mainFun s)
```

### 1157 · `GlobalDual.adjust_sound`

```lean
@GlobalDual.adjust_sound : ∀ {s a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds s v a → PlaneWave.Packed.Holds s (GlobalDual.adjust v) (GlobalDual.correction s a)
```

### 1158 · `GlobalDual.low_gap_sound`

```lean
GlobalDual.low_gap_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.lowGap (GlobalDual.lowFunGap s)
```

### 1159 · `GlobalDual.mid_gap_sound`

```lean
GlobalDual.mid_gap_sound : ∀ (s : ℝ), PlaneWave.Packed.Holds s GlobalDual.midGap (GlobalDual.midFunGap s)
```

### 1160 · `GlobalDual.line_integral`

```lean
GlobalDual.line_integral : ∫ (s : ℝ) in Set.Ioc (1 / 5) 16, GlobalDual.lineFun s ≤ 73244 / 100000
```

## [LossSound.lean](formal/LossSound.lean)

### 1161 · `GlobalDual.loss_sound`

```lean
@GlobalDual.loss_sound : ∀ {v w u : PlaneWave.Packed.P} {f g h : ℝ → ℝ} {n : ℕ},
  (∀ (s : ℝ), PlaneWave.Packed.Holds s v (f s)) →
    (∀ (s : ℝ), PlaneWave.Packed.Holds s w (g s)) →
      (∀ (s : ℝ), PlaneWave.Packed.Holds s u (h s)) →
        GlobalDual.lossTest v w u n = true →
          ((∫ (s : ℝ) in Set.Ioc 0 (3 / 20), f s) + ∫ (s : ℝ) in Set.Ioc (3 / 20) (1 / 5), g s) +
              ∫ (s : ℝ) in Set.Ioc (1 / 5) 16, h s ≤
            1 / 10 ^ 7
```

## [WindowAdd.lean](formal/WindowAdd.lean)

### 1162 · `GlobalDual.join_window`

```lean
@GlobalDual.join_window : ∀ {F : ℝ → ℝ},
  MeasureTheory.IntegrableOn F Upper.window MeasureTheory.volume →
    ∀ {a b c : ℝ},
      0 ≤ a →
        a ≤ b →
          b ≤ c →
            c ≤ 16 → (∫ (s : ℝ) in Set.Ioc a b, F s) + ∫ (s : ℝ) in Set.Ioc b c, F s = ∫ (s : ℝ) in Set.Ioc a c, F s
```

### 1163 · `GlobalDual.split_window`

```lean
@GlobalDual.split_window : ∀ {F : ℝ → ℝ},
  MeasureTheory.Integrable F Upper.μ₁ →
    ∫ (s : ℝ), F s ∂Upper.μ₁ =
      ((∫ (s : ℝ) in Set.Ioc 0 (3 / 20), F s) + ∫ (s : ℝ) in Set.Ioc (3 / 20) (1 / 5), F s) +
        ∫ (s : ℝ) in Set.Ioc (1 / 5) 16, F s
```

## [MomentBridge.lean](formal/MomentBridge.lean)

### 1164 · `GlobalDual.square_integral`

```lean
GlobalDual.square_integral : ((∫ (s : ℝ) in Set.Ioc 0 (3 / 20), GlobalDual.lowFunGap s ^ 2) +
      ∫ (s : ℝ) in Set.Ioc (3 / 20) (1 / 5), GlobalDual.midFunGap s ^ 2) +
    ∫ (s : ℝ) in Set.Ioc (1 / 5) 16, GlobalDual.mainFun s ^ 2 ≤
  1 / 10 ^ 7
```

### 1165 · `GlobalDual.real_moments`

```lean
GlobalDual.real_moments : GlobalDual.actionIdentity → GlobalDual.moments GlobalDual.candidate
```

### 1166 · `GlobalDual.trace_of_action`

```lean
GlobalDual.trace_of_action : GlobalDual.actionIdentity → PlaneWave.TraceClaim
```

## [ConvolutionCode.lean](formal/ConvolutionCode.lean)

## [RawMoments.lean](formal/RawMoments.lean)

### 1167 · `GlobalDual.raw_eq`

```lean
GlobalDual.raw_eq : ∀ k ≤ 160,
  GlobalDual.moment k * ↑(GlobalDual.common 220 * GlobalDual.trialCode.d) =
    ↑(GlobalDual.rawPos k) - ↑(GlobalDual.rawNeg k)
```

### 1168 · `GlobalDual.raw_sound`

```lean
GlobalDual.raw_sound : ∀ (s : ℝ) {k : ℕ}, k ≤ 160 → PlaneWave.Packed.Holds s (GlobalDual.raw k) (GlobalDual.moment k)
```

### 1169 · `GlobalDual.alt_sound`

```lean
@GlobalDual.alt_sound : ∀ {s a : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds s v a → ∀ (i : ℕ), PlaneWave.Packed.Holds s (GlobalDual.alt i v) ((-1) ^ i * a)
```

### 1170 · `GlobalDual.row_sound`

```lean
GlobalDual.row_sound : ∀ (s : ℝ) (n b : ℕ),
  n + b ≤ 160 → ∀ m ≤ n + 1, PlaneWave.Packed.Holds s (GlobalDual.row n b m) (GlobalDual.partRow s n b m)
```

## [PolynomialRow.lean](formal/PolynomialRow.lean)

### 1171 · `GlobalDual.on_trial`

```lean
@GlobalDual.on_trial : ∀ {f : ℝ → ℝ}, Continuous f → MeasureTheory.Integrable f GlobalDual.ν
```

### 1172 · `GlobalDual.translate_moment`

```lean
GlobalDual.translate_moment : ∀ (s : ℝ) (n b : ℕ),
  ∫ (t : ℝ), (s - t) ^ n * t ^ b * GlobalDual.candidate t ∂GlobalDual.ν = GlobalDual.partRow s n b (n + 1)
```

### 1173 · `GlobalDual.term_eq`

```lean
GlobalDual.term_eq : ∀ (s t : ℝ) (j b k : ℕ),
  (-((s - t) ^ 2 / (8 * Coercive.Y ↑j))) ^ k / ↑k.factorial * t ^ b * GlobalDual.candidate t =
    (-1) ^ k *
      (↑(5 ^ k) / ↑((62 * j * j) ^ k * PlaneWave.Packed.fac k) * ((s - t) ^ (2 * k) * t ^ b * GlobalDual.candidate t))
```

### 1174 · `GlobalDual.series_sound`

```lean
GlobalDual.series_sound : ∀ (s : ℝ) {j b n : ℕ},
  0 < j → b ≤ 2 → n ≤ 80 → PlaneWave.Packed.Holds s (GlobalDual.series j b n) (GlobalDual.integralSeries s j b n)
```

## [PolynomialAction.lean](formal/PolynomialAction.lean)

### 1175 · `GlobalDual.bump_cont`

```lean
GlobalDual.bump_cont : ∀ (s : ℝ) (j : ℕ), Continuous (GlobalDual.bump s j)
```

### 1176 · `GlobalDual.eval_component`

```lean
GlobalDual.eval_component : ∀ (s h : ℝ) (j w : ℕ),
  GlobalDual.component s h j w =
    ↑w / 10 ^ 14 *
      ((h + 2 * Coercive.Y ↑j) ^ 2 * GlobalDual.integralSeries s j 0 80 +
          2 * (h + 2 * Coercive.Y ↑j) * GlobalDual.integralSeries s j 1 80 +
        GlobalDual.integralSeries s j 2 80)
```

### 1177 · `GlobalDual.extract_sound`

```lean
@GlobalDual.extract_sound : ∀ {s h : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds s v h →
    ∀ {j : ℕ}, 0 < j → ∀ (w : ℕ), PlaneWave.Packed.Holds s (GlobalDual.extract j w v) (GlobalDual.component s h j w)
```

### 1178 · `GlobalDual.full_sound`

```lean
@GlobalDual.full_sound : ∀ {s h : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds s v h → PlaneWave.Packed.Holds s (GlobalDual.composite v) (GlobalDual.full s h)
```

## [ActionFull.lean](formal/ActionFull.lean)

### 1179 · `GlobalDual.component_int`

```lean
GlobalDual.component_int : ∀ (s : ℝ) (j w : ℕ),
  MeasureTheory.Integrable (fun t => GlobalDual.piece (↑j) (↑w / 10 ^ 14) (s, t) * GlobalDual.candidate t) GlobalDual.ν
```

### 1180 · `GlobalDual.component_eq`

```lean
GlobalDual.component_eq : ∀ (s : ℝ) (j w : ℕ),
  ∫ (t : ℝ), GlobalDual.piece (↑j) (↑w / 10 ^ 14) (s, t) * GlobalDual.candidate t ∂GlobalDual.ν =
    GlobalDual.component s (Upper.floorS s) j w
```

### 1181 · `GlobalDual.action_full`

```lean
GlobalDual.action_full : ∀ (s : ℝ),
  Upper.action GlobalDual.model (GlobalDual.active GlobalDual.candidate) s = GlobalDual.full s (Upper.floorS s)
```

## [KernelBatch0.lean](formal/KernelBatch0.lean)

### 1182 · `GlobalDual.batch0`

```lean
GlobalDual.batch0 : (PlaneWave.Packed.same (GlobalDual.series 1 0 80) GlobalDual.compressed10 &&
      PlaneWave.Packed.same (GlobalDual.series 2 0 80) GlobalDual.compressed20 &&
    PlaneWave.Packed.same (GlobalDual.series 3 0 80) GlobalDual.compressed30) =
  true
```

### 1183 · `GlobalDual.match10`

```lean
GlobalDual.match10 : PlaneWave.Packed.same (GlobalDual.series 1 0 80) GlobalDual.compressed10 = true
```

### 1184 · `GlobalDual.match20`

```lean
GlobalDual.match20 : PlaneWave.Packed.same (GlobalDual.series 2 0 80) GlobalDual.compressed20 = true
```

### 1185 · `GlobalDual.match30`

```lean
GlobalDual.match30 : PlaneWave.Packed.same (GlobalDual.series 3 0 80) GlobalDual.compressed30 = true
```

## [KernelBatch1.lean](formal/KernelBatch1.lean)

### 1186 · `GlobalDual.batch1`

```lean
GlobalDual.batch1 : (PlaneWave.Packed.same (GlobalDual.series 1 1 80) GlobalDual.compressed11 &&
      PlaneWave.Packed.same (GlobalDual.series 2 1 80) GlobalDual.compressed21 &&
    PlaneWave.Packed.same (GlobalDual.series 3 1 80) GlobalDual.compressed31) =
  true
```

### 1187 · `GlobalDual.match11`

```lean
GlobalDual.match11 : PlaneWave.Packed.same (GlobalDual.series 1 1 80) GlobalDual.compressed11 = true
```

### 1188 · `GlobalDual.match21`

```lean
GlobalDual.match21 : PlaneWave.Packed.same (GlobalDual.series 2 1 80) GlobalDual.compressed21 = true
```

### 1189 · `GlobalDual.match31`

```lean
GlobalDual.match31 : PlaneWave.Packed.same (GlobalDual.series 3 1 80) GlobalDual.compressed31 = true
```

## [KernelBatch2.lean](formal/KernelBatch2.lean)

### 1190 · `GlobalDual.batch2`

```lean
GlobalDual.batch2 : (PlaneWave.Packed.same (GlobalDual.series 1 2 80) GlobalDual.compressed12 &&
      PlaneWave.Packed.same (GlobalDual.series 2 2 80) GlobalDual.compressed22 &&
    PlaneWave.Packed.same (GlobalDual.series 3 2 80) GlobalDual.compressed32) =
  true
```

### 1191 · `GlobalDual.match12`

```lean
GlobalDual.match12 : PlaneWave.Packed.same (GlobalDual.series 1 2 80) GlobalDual.compressed12 = true
```

### 1192 · `GlobalDual.match22`

```lean
GlobalDual.match22 : PlaneWave.Packed.same (GlobalDual.series 2 2 80) GlobalDual.compressed22 = true
```

### 1193 · `GlobalDual.match32`

```lean
GlobalDual.match32 : PlaneWave.Packed.same (GlobalDual.series 3 2 80) GlobalDual.compressed32 = true
```

## [ConvolutionCheck.lean](formal/ConvolutionCheck.lean)

### 1194 · `GlobalDual.compress`

```lean
@GlobalDual.compress : ∀ {s t : ℝ} {v : PlaneWave.Packed.P} {d : ℕ} {l : List (ℕ × ℕ)},
  PlaneWave.Packed.Holds s v t →
    0 < d →
      PlaneWave.Packed.same v (GlobalDual.encode l *: PlaneWave.Packed.frac 1 d) = true →
        PlaneWave.Packed.Holds s (GlobalDual.encode l *: PlaneWave.Packed.frac 1 d) t
```

### 1195 · `GlobalDual.combine_sound`

```lean
@GlobalDual.combine_sound : ∀ {s h : ℝ} {v a b d : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds s v h →
    ∀ {j : ℕ} (w : ℕ),
      PlaneWave.Packed.Holds s a (GlobalDual.integralSeries s j 0 80) →
        PlaneWave.Packed.Holds s b (GlobalDual.integralSeries s j 1 80) →
          PlaneWave.Packed.Holds s d (GlobalDual.integralSeries s j 2 80) →
            PlaneWave.Packed.Holds s (GlobalDual.combine j w v a b d) (GlobalDual.component s h j w)
```

### 1196 · `GlobalDual.short_sound`

```lean
@GlobalDual.short_sound : ∀ {s h : ℝ} {v : PlaneWave.Packed.P},
  PlaneWave.Packed.Holds s v h → PlaneWave.Packed.Holds s (GlobalDual.shortCode v) (GlobalDual.full s h)
```

### 1197 · `GlobalDual.low_check`

```lean
GlobalDual.low_check : PlaneWave.Packed.same (GlobalDual.shortCode GlobalDual.cap) GlobalDual.lowCode = true
```

### 1198 · `GlobalDual.high_check`

```lean
GlobalDual.high_check : PlaneWave.Packed.same (GlobalDual.shortCode PlaneWave.Packed.x) GlobalDual.highCode = true
```

## [DualClosed.lean](formal/DualClosed.lean)

### 1199 · `GlobalDual.model_identity`

```lean
GlobalDual.model_identity : GlobalDual.actionIdentity
```

## [TraceClosed.lean](formal/TraceClosed.lean)

### 1200 · `PlaneWave.trace_bounds`

```lean
PlaneWave.trace_bounds : PlaneWave.TraceClaim
```
