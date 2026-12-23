import PlaneWave
noncomputable section
namespace PlaneWave
open Matrix MeasureTheory KernelTrace
open scoped RealInnerProductSpace ComplexConjugate ComplexOrder
set_option maxHeartbeats 390000
variable {d n r : ℕ}

/-- Expansion of a finite squared amplitude with both summation indices retained. -/
theorem amplitude (c w : Fin n → ℂ) :
    (Complex.normSq (∑ i, c i * w i) : ℂ) =
    ∑ i, ∑ j, star (c i) * (conj (w i) * w j) * c j := by
  rw [Complex.normSq_eq_conj_mul_self, map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [map_mul, Complex.star_def]
  ring

theorem pointwise_form (v : Fin n → E d) (c : Fin n → ℂ) (x : E d) :
    ((Complex.normSq (trial v c x) - ∑ j, Complex.normSq (partialD (trial v c) x j) : ℝ) : ℂ)
      = ∑ i, ∑ l, star (c i) * density (v i) (v l) x * c l := by
  simp only [trial_deriv, Complex.ofReal_sub,Complex.ofReal_sum]
  unfold trial
  rw [amplitude c (fun i => wave (v i) x)]
  have each (j : Fin d) := amplitude c (fun i => partialWave (v i) x j)
  simp_rw [each]
  have flip (f : Fin d → Fin n → ℂ) : ∑ j, ∑ i, f j i = ∑ i, ∑ j, f j i := Finset.sum_comm
  rw [flip,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [flip,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [density_gradient,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]

theorem energy_eq (μ : Measure (E d)) [IsFiniteMeasure μ] (v : Fin n → E d) (c : Fin n → ℂ) :
    (energy μ (trial v c) : ℂ) = star c ⬝ᵥ (gram (kernel μ) v *ᵥ c) := by
  let g := fun i l x => star (c i) * density (v i) (v l) x * c l
  have gi (i l) : Integrable (g i l) μ :=
    ((density_integrable μ (v i) (v l)).const_mul _).mul_const _
  have hi (i) : Integrable (fun x => ∑ l, g i l x) μ :=
    integrable_finset_sum _ (fun l _ => gi i l)
  unfold energy
  rw [← integral_complex_ofReal]
  simp_rw [pointwise_form]
  rw [integral_finset_sum _ (f:=fun i x => ∑ l, g i l x) (fun i _ => hi i)]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finset_sum _ (fun l _ => gi i l)]
  simp only [g, integral_mul_const, integral_const_mul, Matrix.mulVec, dotProduct,
    gram, Matrix.of_apply, kernel,Pi.star_apply,Finset.mul_sum,mul_assoc]

/-- Every nonzero coefficient vector gives strictly positive integrated energy. -/
theorem realization (μ : Measure (E d)) [IsFiniteMeasure μ] {v : Fin n → E d}
    {B : Matrix (Fin n) (Fin r) ℂ} (h : (Bᴴ * gram (kernel μ) v * B).PosDef)
    (z : Fin r → ℂ) (hz : z ≠ 0) : 0 < energy μ (trial v (B *ᵥ z)) := by
  have b : 0 < star z ⬝ᵥ ((Bᴴ * gram (kernel μ) v * B) *ᵥ z) := h.2 z hz
  have e := energy_eq μ v (B *ᵥ z)
  simp only [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at e
  rw [Matrix.mul_assoc Bᴴ] at b
  rw [← e] at b
  exact (Complex.pos_iff.mp b).1

/-- A concrete statement with Euclidean plane waves and their coordinate derivatives. -/
def TrialAbove (μ : Measure (E d)) (k : ℕ) : Prop :=
  ∃ (n r : ℕ) (v : Fin n → E d) (B : Matrix (Fin n) (Fin r) ℂ),
    k < r ∧ ∀ z : Fin r → ℂ, z ≠ 0 → 0 < energy μ (trial v (B *ᵥ z))

theorem pull_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Y → Y → ℂ) (hK : Measurable (Function.uncurry K))
    (p : X → Y) (hp : Measurable p) :
    Measurable (Function.uncurry (fun x y => K (p x) (p y))) :=
  hK.comp (hp.prodMap hp)

theorem trial_above {X : Type*} [MeasurableSpace X] (μ : Measure (E d))
    [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (p : X → E d) (hp : Measurable p) (hb : ∀ x, ‖p x‖ ≤ 1)
    (ht : 0 < ∫ x, 1 - ‖p x‖^2 ∂ν) {k : ℕ}
    (hk : (k:ℝ) * (∫ x, ∫ y, Complex.normSq (kernel μ (p x) (p y)) ∂ν ∂ν) <
      (∫ x, 1-‖p x‖^2 ∂ν)^2) :
    TrialAbove μ k := by
  let A := fun x y => kernel μ (p x) (p y)
  have eq : traceMean ν A = ∫ x, 1 - ‖p x‖^2 ∂ν := by
    simp only [traceMean,A,diagonal]
  have hm : Measurable (Function.uncurry A) :=
    pull_measurable (kernel μ) (kernel_measurable μ) p hp
  have hs (x y : X) : star (A y x) = A x y := kernel_symm μ (p x) (p y)
  have hL (x y : X) : ‖A x y‖ ≤ 2 := kernel_bound μ (hb x) (hb y)
  have ha : 0 < traceMean ν A := ht.trans_eq eq.symm
  have hsq : (k:ℝ) * squareMean ν A < (traceMean ν A)^2 := by
    rw [eq]
    exact hk
  obtain ⟨r,hr,n,z,B,hB⟩ := KernelTrace.extract ν (A:=A) (L:=2) (k:=k) hm hs hL ha hsq
  have hg : gram A z = gram (kernel μ) (p ∘ z) := rfl
  rw [hg] at hB
  exact ⟨n,r,p ∘ z,B,hr,realization μ (v:=p ∘ z) (B:=B) hB⟩
end PlaneWave
