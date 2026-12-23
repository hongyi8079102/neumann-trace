import Target
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
namespace PlaneWave
open MeasureTheory
open scoped ContDiff InnerProductSpace
variable {d n : ℕ} {Ω : Set (E d)} {f : E d → ℂ}
set_option maxHeartbeats 1400000

theorem partial_eq (h : ContDiff ℝ ∞ f) (x : E d) (j : Fin d) :
    partialD f x j = fderiv ℝ f x (EuclideanSpace.single j 1) :=
  ((h.differentiable (by simp)) x).lineDeriv_eq_fderiv

theorem partial_cont (h : ContDiff ℝ ∞ f) (j : Fin d) :
    Continuous (fun x => partialD f x j) := by
  simp_rw [partial_eq h]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem bounded_sq (hb : Bornology.IsBounded Ω) (h : Continuous f) :
    IntegrableOn (fun x => ‖f x‖^2) Ω :=
  ((h.norm.pow 2).continuousOn.integrableOn_compact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)).mono_set subset_closure

theorem bounded_L2 (hb : Bornology.IsBounded Ω) (h : Continuous f) :
    MemLp f 2 (volume.restrict Ω) :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr (bounded_sq hb h)

theorem smooth_weak (h : ContDiff ℝ ∞ f) (u : State Ω) (g : Fin d → State Ω)
    (hu : u =ᵐ[volume.restrict Ω] f)
    (hg : ∀ j, g j =ᵐ[volume.restrict Ω] fun x => partialD f x j) :
    WeakGradient Ω u g := by
  intro φ hφ hc hs j
  let v : E d := EuclideanSpace.single j 1
  have a : (∫ x in Ω, u x * partialD φ x j) =
      ∫ x in Ω, f x * fderiv ℝ φ x v := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx,partial_eq hφ]
  have b : (∫ x in Ω, g j x * φ x) =
      ∫ x in Ω, fderiv ℝ f x v * φ x := by
    apply integral_congr_ae
    filter_upwards [hg j] with x hx
    rw [hx,partial_eq h]
  rw [a,b,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)];simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),mul_zero])]
  have c : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    (hc.fderiv ℝ).comp_left (g:=fun A : E d →L[ℝ] ℂ => A v) rfl
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable _ _ _
    (h.differentiable (by simp)) (hφ.differentiable (by simp))
  · exact (((h.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (h.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport c.mul_left
  · exact (h.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left

def stateMap (hb : Bornology.IsBounded Ω) (T : Coeff n →ₗ[ℂ] (E d → ℂ))
    (h : ∀ z, Continuous (T z)) : Coeff n →ₗ[ℂ] State Ω where
  toFun z := (bounded_L2 hb (h z)).toLp _
  map_add' x y := by
    exact ((bounded_L2 hb (h (x+y))).toLp_congr ((bounded_L2 hb (h x)).add
      (bounded_L2 hb (h y))) (by rw [map_add])).trans
        (MemLp.toLp_add (bounded_L2 hb (h x)) (bounded_L2 hb (h y)))
  map_smul' c z := by
    exact ((bounded_L2 hb (h (c • z))).toLp_congr ((bounded_L2 hb (h z)).const_smul c)
      (by rw [map_smul])).trans (MemLp.toLp_const_smul c (bounded_L2 hb (h z)))

def partialMap (T : Coeff n →ₗ[ℂ] (E d → ℂ))
    (h : ∀ z, ContDiff ℝ ∞ (T z)) (j : Fin d) : Coeff n →ₗ[ℂ] (E d → ℂ) where
  toFun z x := partialD (T z) x j
  map_add' z w := by
    funext x
    rw [partial_eq (h (z+w))]
    simp only [Pi.add_apply,partial_eq (h _),map_add,
      fderiv_add ((h z).differentiable (by simp) x) ((h w).differentiable (by simp) x),
      ContinuousLinearMap.add_apply]
  map_smul' c z := by
    funext x
    rw [partial_eq (h (c • z))]
    simp only [Pi.smul_apply,partial_eq (h _),map_smul,
      fderiv_const_smul ((h z).differentiable (by simp) x),
      ContinuousLinearMap.smul_apply,RingHom.id_apply]

theorem state_norm (u : State Ω) (hu : u =ᵐ[volume.restrict Ω] f) :
    ‖u‖^2 = ∫ x in Ω, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
end PlaneWave
