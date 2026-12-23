import Blur
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory ContinuousLinearMap Set Filter Metric
open scoped Convolution ContDiff
set_option maxHeartbeats 2200000
variable {d : ℕ} {V : Set (E d)} (φ : ContDiffBump (0 : E d)) {u : State V}
  {g : Fin d → State V}

theorem extended_mul (m : MeasurableSet V) (u : State V) (w : E d → ℝ) :
    (∫ z, w z • extend u z) = ∫ z in V, u z * (w z : ℂ) := by
  rw [← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ V <;> simp [extend,hz,Complex.real_smul,mul_comm]

theorem blur_deriv (h : Bornology.IsBounded V) (m : MeasurableSet V) (u : State V)
    (x v : E d) : fderiv ℝ (blur φ u) x v =
      ∫ z in V, u z * (fderiv ℝ (φ.normed volume) (x-z) v : ℂ) := by
  have i := (extend_int u h m).locallyIntegrable
  have k := φ.hasCompactSupport_normed (μ:=volume)
  have c : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed (n:=1)
  rw [blur,← convolution_flip,(k.hasFDerivAt_convolution_right _ i c x).fderiv,
    convolution_precompR_apply _ i (k.fderiv ℝ) (c.continuous_fderiv le_rfl),convolution_def]
  exact extended_mul m u (fun z => fderiv ℝ (φ.normed volume) (x-z) v)

theorem interior_deriv (h : Bornology.IsBounded V) (m : MeasurableSet V)
    (a : WeakGradient V u g) {x : E d} (b : closedBall x φ.rOut ⊆ V) (j : Fin d) :
    fderiv ℝ (blur φ u) x (EuclideanSpace.single j 1) = blur φ (g j) x := by
  let K := φ.normed volume
  let ψ (y : E d) : ℂ := K (x-y)
  have c : ContDiff ℝ ∞ K := φ.contDiff_normed
  have s : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp
    (c.comp (contDiff_const.sub contDiff_id))
  have q : tsupport ψ ⊆ closedBall x φ.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have z : x-y ∈ Function.support (φ.normed volume) := by
      intro e
      exact hy (by simp [ψ,K,e])
    rw [φ.support_normed_eq,mem_ball,dist_zero_right] at z
    exact mem_closedBall.mpr (by rw [dist_eq_norm_sub'];exact z.le)
  have r := a ψ s ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) q)
    (q.trans b) j
  have e (y : E d) : partialD ψ y j =
      -(fderiv ℝ K (x-y) (EuclideanSpace.single j 1) : ℂ) := by
    have f := (hasFDerivAt_id (𝕜:=ℝ) y).const_sub x
    have l := (c.differentiable (by simp) (x-y)).hasFDerivAt
    have p := Complex.ofRealCLM.hasFDerivAt.comp y (l.comp y f)
    rw [partial_eq s]
    change fderiv ℝ (Complex.ofRealCLM ∘ K ∘ (fun z => x-z)) y _ = _
    rw [p.fderiv]
    simp
  simp_rw [e,mul_neg] at r
  rw [integral_neg,neg_inj] at r
  rw [blur_deriv φ h m,blur,convolution_eq_swap]
  exact r.trans (extended_mul m (g j) (fun z => K (x-z))).symm

end Rellich
