import OpenSet

/- Pullback to the original domain, preserving the strict threshold. -/
noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped Pointwise ContDiff
variable {d s : ℕ}
set_option maxHeartbeats 1800000

def pull (R : ℝ) (T : (Fin s → ℂ) →ₗ[ℂ] (E d → ℂ)) :
    (Fin s → ℂ) →ₗ[ℂ] (E d → ℂ) where
  toFun z x := T z (R • x)
  map_add' z w := by ext x; simp
  map_smul' a z := by ext x; simp

def energyAt (Ω : Set (E d)) (R : ℝ) (f : E d → ℂ) :=
  ∫ x in Ω, R^2 * Complex.normSq (f x) - ∑ j, Complex.normSq (partialD f x j)

theorem dilate_partial {f : E d → ℂ} (hf : ContDiff ℝ ∞ f) (R : ℝ) (x : E d) (j : Fin d) :
    partialD (fun y => f (R • y)) x j = R • partialD f (R • x) j := by
  let g := fun t : ℝ => f (R • x + t • EuclideanSpace.single j 1)
  have c : ContDiff ℝ ∞ g := hf.comp (by fun_prop)
  have a : HasDerivAt g (partialD f (R • x) j) (R*0) := by
    rw [mul_zero]
    exact (c.differentiable (by simp) 0).hasDerivAt
  have b : HasDerivAt (fun t : ℝ => R*t) R 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul R
  have h := a.scomp (h:=fun t => R*t) 0 b
  simpa only [partialD,Function.comp_def,g,smul_add,smul_smul] using h.deriv

theorem dilate_energy (Ω : Set (E d)) {R : ℝ} (hr : 0 < R)
    {f : E d → ℂ} (hf : ContDiff ℝ ∞ f) :
    energyAt Ω R (fun x => f (R • x)) =
      R^2 * ((R^d)⁻¹ * energy (volume.restrict (R • Ω)) f) := by
  let g := fun x => Complex.normSq (f x) - ∑ j, Complex.normSq (partialD f x j)
  have h := (volume : Measure (E d)).setIntegral_comp_smul_of_pos g Ω hr
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at h
  change _ = R^2 * ((R^d)⁻¹ * ∫ x in R • Ω, g x)
  rw [← h,← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only [g]
  simp only [dilate_partial hf,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,
    mul_sub,Finset.mul_sum,sq]

/-- Positive trials at arbitrary energy. The heat estimate is for the dilated set.
There is still no assumption about the existence of an eigenbasis. -/
theorem trials_at (hd : 2 ≤ d) (Ω : Set (E d)) (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : volume Ω ≠ ⊤) (R : ℝ) (hr : 0 < R)
    (heat : 8/9 * (heatMoment (R • Ω) 1)^2 ≤
      (1-heatMoment (R • Ω) 0)*heatMoment (R • Ω) 2)
    (inside : ∀ ξ : E d, ‖ξ‖ < 2*radius d →
      lensRatio weight (ballVol d) ξ < 5000/3617 * envelope ξ) :
    ∃ (n : ℕ) (T : (Fin n → ℂ) →ₗ[ℂ] (E d → ℂ)),
      3617/5000 * (weyl Ω * R^d) < n ∧ (∀ z, ContDiff ℝ ∞ (T z)) ∧
      ∀ z, z ≠ 0 → 0 < energyAt Ω R (T z) := by
  have vol : volume (R • Ω) = ENNReal.ofReal (R^d) * volume Ω := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le,finrank_euclideanSpace_fin]
  have fin : volume (R • Ω) ≠ ⊤ := by
    rw [vol]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have W : weyl (R • Ω) = weyl Ω * R^d := by
    unfold weyl scale Measure.real
    rw [vol,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    ring
  obtain ⟨n,h,T,c,p,_⟩ := open_trials hd (R • Ω) (ho.smul₀ hr.ne') hne.smul_set fin heat inside
  rw [W] at h
  refine ⟨n,pull R T,h,fun z => (c z).comp (f:=fun x : E d => R • x) (by fun_prop),?_⟩
  intro z hz
  change 0 < energyAt Ω R (fun x => T z (R • x))
  rw [dilate_energy Ω hr (c z)]
  exact mul_pos (sq_pos_of_pos hr) (mul_pos (by positivity) (p z hz))
end PlaneWave
