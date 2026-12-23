import RadialForm

noncomputable section
namespace Upper
open MeasureTheory Real Set Filter Topology
set_option maxHeartbeats 1300000

def action (k : Pair → ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ t, k (s,t)*f t ∂μ₁

theorem action_pair {k : Pair → ℝ} (hk : Continuous k) {f g : ℝ → ℝ}
    (hf : Integrable f μ₁) (hg : Integrable g μ₁) :
    (∫ s, action k g s * f s ∂μ₁) = form k f g := by
  unfold form action
  rw [integral_prod _ (form_integrable hk hf hg)]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  simp only [← integral_mul_const,mul_assoc,mul_comm (f s)]

theorem action_mem {k : Pair → ℝ} (hk : Continuous k) {f : ℝ → ℝ} (hf : Integrable f μ₁) :
    MemLp (action k f) 2 μ₁ := by
  obtain ⟨C,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s:=window ×ˢ window) hk.continuousOn
  have j : Integrable (fun z => k z * f z.2) μ₂ := by
    simpa only [one_mul] using form_integrable hk (integrable_const (1:ℝ)) hf
  apply MemLp.of_bound j.integral_prod_left.aestronglyMeasurable (C*∫ t, ‖f t‖ ∂μ₁)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.norm.const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h (s,t) ⟨hs,ht⟩) (norm_nonneg _)

theorem action_sub {k : Pair → ℝ} (hk : Continuous k) {f g : ℝ → ℝ}
    (hf : Integrable f μ₁) (hg : Integrable g μ₁) (s : ℝ) :
    action k (f-g) s = action k f s - action k g s := by
  have c : Continuous (fun t => k (s,t)) := hk.comp (continuous_const.prodMk continuous_id)
  simp only [action,Pi.sub_apply,mul_sub]
  exact integral_sub (bounded_factor c hf) (bounded_factor c hg)

def source (s : ℝ) := exp (-s/2)

theorem source_mem : MemLp source 2 μ₁ := by
  have h : Continuous source := by unfold source; fun_prop
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    ((h.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
end Upper
