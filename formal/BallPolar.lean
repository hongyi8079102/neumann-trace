import HalfLineProjection
noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Upper Filter Topology Metric
set_option maxHeartbeats 1800000
variable {d : ℕ}

theorem freq_int {F : E d → ℝ} (c : Continuous F) : Integrable F (freqVol d) := by
  haveI := freq_finite d
  exact compact_average (isCompact_closedBall _ _) (freq_support (freq_ae d)) c

theorem pair_int {F : EP d → ℝ} (c : Continuous F) :
    Integrable F ((freqVol d).prod (freqVol d)) := by
  haveI := freq_finite d
  have k := isCompact_closedBall (0:E d) 1
  have s := freq_support (freq_ae d)
  exact compact_average (k.prod k) (pair_support s s) c

theorem polar_ray (F : ℝ → ℝ) (m : ℕ) :
    (∫ t : Ioi (0:ℝ), F t ∂Measure.volumeIoiPow m) =
      ∫ t in Ioi (0:ℝ), t^m * F t := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a^m) • F a]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hx.out.le _),smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem ball_polar [NeZero d] {F : E d → ℝ} (c : Continuous F) :
    (∫ x, F x ∂freqVol d) =
    ∫ r in (0:ℝ)..1, r^(d-1) * ∫ u, F (r • (u:E d)) ∂surface d := by
  let G := (freqBall d).indicator F
  let H := fun z : Dir d × Ioi (0:ℝ) => G (z.2.val • (z.1:E d))
  have t := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at t
  have e : H ∘ (homeomorphUnitSphereProd (E d)) =
      (G ∘ Subtype.val : ({0}ᶜ : Set (E d)) → ℝ) := by
    funext x
    change G (‖x.1‖ • ‖x.1‖⁻¹ • x.1) = G x.1
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr x.property)]
  have i : Integrable H ((surface d).prod (Measure.volumeIoiPow (d-1))) := by
    rw [← t.integrable_comp_emb (Homeomorph.measurableEmbedding _), e,
      ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact ((integrable_indicator_iff measurableSet_ball).mpr (freq_int c)).integrableOn
  have eq := t.integral_comp (Homeomorph.measurableEmbedding _) H
  change (∫ x, (H ∘ homeomorphUnitSphereProd (E d)) x ∂volume.comap Subtype.val) = _ at eq
  rw [e] at eq
  simp only [Function.comp_apply] at eq
  rw [integral_subtype_comap (measurableSet_singleton _).compl G,restrict_compl_singleton,
    integral_prod_symm H i] at eq
  rw [show (∫ x, F x ∂freqVol d) = ∫ x, G x from (integral_indicator measurableSet_ball).symm,
    eq,polar_ray (fun r => ∫ u, G (r • (u:E d)) ∂surface d),intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,← Ioi_inter_Iio,inter_comm,← Measure.restrict_restrict measurableSet_Iio,
    ← integral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have l (u : Dir d) : r • (u:E d) ∈ freqBall d ↔ r < 1 := by
    rw [freqBall,mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp u.property,mul_one]
  by_cases h : r < 1
  · simp [G,indicator,l,h]
  · simp [G,indicator,l,h]

end PlaneWave
