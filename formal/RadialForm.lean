import Upper
import Coercive
import GaussTail

noncomputable section
namespace Upper
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 2000000

abbrev window := Icc (0:ℝ) 16
abbrev μ₁ : Measure ℝ := volume.restrict window
abbrev μ₂ := μ₁.prod μ₁
abbrev Pair := ℝ × ℝ

def floorS (s : ℝ) := max (3/20) s
theorem floor_pos (s : ℝ) : 0 < floorS s :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<3/20) (le_max_left _ _)

def form (k : Pair → ℝ) (f g : ℝ → ℝ) :=
  ∫ z, k z * (f z.1 * g z.2) ∂μ₂

def massSq (f : ℝ → ℝ) := ∫ s, f s ^ 2 ∂μ₁

theorem window_ae : ∀ᵐ z ∂μ₂, z ∈ window ×ˢ window := by
  rw [show μ₂ = (volume.prod volume).restrict (window ×ˢ window) from
    Measure.prod_restrict _ _]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

theorem bounded_factor {k f : ℝ → ℝ} (hk : Continuous k) (hf : Integrable f μ₁) :
    Integrable (fun x => k x * f x) μ₁ := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=window) hk.continuousOn
  apply hf.bdd_mul' (c:=C) hk.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using h x hx

theorem kernel_integrable {k : Pair → ℝ} (hk : Continuous k) :
    Integrable k μ₂ := by
  unfold μ₂ μ₁
  rw [Measure.prod_restrict]
  exact hk.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem form_integrable {k : Pair → ℝ} {f g : ℝ → ℝ} (hk : Continuous k)
    (hf : Integrable f μ₁) (hg : Integrable g μ₁) :
    Integrable (fun z => k z * (f z.1 * g z.2)) μ₂ := by
  obtain ⟨C,h⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s:=window ×ˢ window) hk.continuousOn
  apply (hf.mul_prod hg).bdd_mul' (c:=C) hk.aestronglyMeasurable
  filter_upwards [window_ae] with z hz using h z hz

theorem form_symm {k : Pair → ℝ} (h : ∀ z, k z.swap = k z) (f g : ℝ → ℝ) :
    form k f g = form k g f := by
  unfold form
  rw [← integral_prod_swap (μ:=μ₁) (ν:=μ₁) (fun z => k z * (f z.1 * g z.2))]
  simp only [h,Prod.fst_swap,Prod.snd_swap,mul_comm (f _)]

theorem form_rank {k : ℝ → ℝ} (f : ℝ → ℝ) :
    form (fun z => k z.1 * k z.2) f f = (∫ x, k x * f x ∂μ₁)^2 := by
  unfold form
  rw [sq,← integral_prod_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by ring

theorem form_add {k l : Pair → ℝ} {f : ℝ → ℝ} (hk : Continuous k) (hl : Continuous l)
    (hf : Integrable f μ₁) :
    form (k+l) f f = form k f f + form l f f := by
  simp only [form,Pi.add_apply,add_mul]
  exact integral_add (form_integrable hk hf hf) (form_integrable hl hf hf)

theorem form_scale (k : Pair → ℝ) (f : ℝ → ℝ) (a : ℝ) :
    form (fun z => a * k z) f f = a * form k f f := by
  simp only [form,mul_assoc,integral_const_mul]
end Upper
