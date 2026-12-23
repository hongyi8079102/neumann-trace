import Overlap
import Regularize

/- The spectral probability measure and shifted Plancherel identity for an open set.
No integrability of the squared Fourier transform is assumed. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter Topology SP24
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
variable {d : ℕ}

def width (n : ℕ) : ℝ := 1/(n+1:ℝ)
def cutoff (n : ℕ) := damp (d:=d) ((width n)^2/4)

theorem cutoff_limit (ξ : E d) : Tendsto (fun n => cutoff n ξ) atTop (𝓝 1) := by
  have h : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [cutoff,damp] using (Real.continuous_exp.continuousAt.tendsto.comp
    (((h.pow 2).div_const 4).neg.mul_const (‖ξ‖^2)))

theorem smoothed_limit (Ω : Set (E d)) (ho : IsOpen Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤) (z : E d) :
    Tendsto (fun n => ∫ ξ, cutoff n ξ * cos ⟪ξ,z⟫ ∂law Ω) atTop
      (𝓝 (overlap volume (Ω.indicator 1) (shift z))) := by
  haveI : IsProbabilityMeasure (spatial Ω) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 hf
  let r := fun u => overlap volume (Ω.indicator 1) (shift u)
  have m : Measurable r := by
    have a : Measurable (fun p : E d × E d => Ω.indicator (1 : E d → ℝ) (p.2+p.1)) :=
      (measurable_const.indicator ho.measurableSet).comp (measurable_snd.add measurable_fst)
    unfold r
    simp_rw [overlap_integral Ω ho.measurableSet]
    exact (a.stronglyMeasurable.integral_prod_right (ν:=spatial Ω)).measurable
  have b (u : E d) : ‖r u‖ ≤ 1 := by
    unfold r
    rw [overlap_integral Ω ho.measurableSet]
    refine (norm_integral_le_of_norm_le_const (C:=(1:ℝ)) ?_).trans (by simp)
    exact Eventually.of_forall fun x => by by_cases hx : x+u ∈ Ω <;> simp [hx]
  let F (n : ℕ) (w : E d) := damp 1 w * r (z+width n • w)
  have H : Tendsto (fun n => ∫ w, F n w) atTop (𝓝 (∫ w : E d, damp 1 w * r z)) := by
    refine tendsto_integral_of_dominated_convergence (damp 1)
      (fun n => by unfold F damp; fun_prop) (damp_int zero_lt_one)
      (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · unfold F
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0 < damp 1 w from exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (b _)
    · have v : Tendsto (fun n => width n • w) atTop (𝓝 0) := by
        simpa using (show Tendsto width atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).smul
          (tendsto_const_nhds (x:=w))
      exact (translated_limit Ω ho hf z _ v).const_mul _
  have mass : (∫ w : E d, damp 1 w) = π^((d:ℝ)/2) := by
    simpa [damp,finrank_euclideanSpace_fin] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E d) zero_lt_one
  rw [integral_mul_const,mass] at H
  have p := H.const_mul (π^((d:ℝ)/2))⁻¹
  rw [inv_mul_cancel_left₀ (by positivity)] at p
  exact p.congr' (Eventually.of_forall fun n =>
    (regularized Ω ho.measurableSet h0 hf (t:=width n) (by unfold width; positivity) z).symm)

/-- Fatou at zero first gives finiteness. Dominated convergence then applies at every shift. -/
theorem spectral_finite (Ω : Set (E d)) (ho : IsOpen Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤) : IsFiniteMeasure (law Ω) := by
  have h := smoothed_limit Ω ho h0 hf 0
  have e : overlap volume (Ω.indicator 1) (shift 0) = 1 := by
    unfold overlap
    have iden : (fun x => Ω.indicator (1 : E d → ℝ) x * Ω.indicator 1 (shift 0 x)) =
        Ω.indicator (1 : E d → ℝ) := by
      funext x
      by_cases hx : x ∈ Ω <;> simp [shift,hx]
    rw [iden,integral_indicator_one ho.measurableSet]
    exact div_self (ENNReal.toReal_pos h0 hf).ne'
  simp only [inner_zero_right,Real.cos_zero,mul_one,e] at h
  let f (n : ℕ) (ξ : E d) := ENNReal.ofReal (cutoff n ξ)
  have ht : Tendsto (fun n => ∫⁻ ξ, f n ξ ∂law Ω) atTop (𝓝 1) := by
    have h' := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_one] at h'
    apply h'.congr'
    filter_upwards [h.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    exact ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hn.ne')
      (Eventually.of_forall fun ξ => (exp_pos _).le)
  have g := lintegral_liminf_le (μ:=law Ω) (f:=f) (by intro n; unfold f cutoff damp; fun_prop)
  have q (ξ : E d) : liminf (fun n => f n ξ) atTop = 1 := by
    simpa [f] using (ENNReal.tendsto_ofReal (cutoff_limit ξ)).liminf_eq
  simp_rw [q,lintegral_const,one_mul,ht.liminf_eq] at g
  exact ⟨lt_of_le_of_lt g (by simp)⟩

theorem fourier_overlap (Ω : Set (E d)) (ho : IsOpen Ω)
    (h0 : volume Ω ≠ 0) (hf : volume Ω ≠ ⊤) (z : E d) :
    overlap volume (Ω.indicator 1) (shift z) = ∫ ξ, cos (angle ξ z) ∂law Ω := by
  haveI := spectral_finite Ω ho h0 hf
  apply tendsto_nhds_unique (smoothed_limit Ω ho h0 hf z)
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => by unfold cutoff damp; fun_prop) (integrable_const _)
    (fun n => Eventually.of_forall fun ξ => ?_) (Eventually.of_forall fun ξ => ?_)
  · rw [norm_mul,Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_one₀ ?_ (abs_nonneg _) (abs_cos_le_one _)
    unfold cutoff damp
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  · simpa [angle] using (cutoff_limit ξ).mul_const (cos ⟪ξ,z⟫)
end PlaneWave
