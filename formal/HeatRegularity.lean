import HeatKernel
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace PlaneWave
open MeasureTheory Real ProbabilityTheory Filter GaussianFourier
open scoped NNReal ENNReal RealInnerProductSpace Pointwise
set_option maxHeartbeats 2200000
variable {d : ℕ}

theorem noise_density {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) :
    let k := 1/(2*(a*lam))
    let c := ((π/k)^((d:ℝ)/2))⁻¹
    noise d lam a = volume.withDensity (fun x => ENNReal.ofReal (c * damp k x)) := by
  intro k c
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < c := by unfold c; positivity
  have m : Measurable (fun x : E d => ENNReal.ofReal (c*damp k x)) := by unfold damp; fun_prop
  haveI : IsFiniteMeasure ((volume : Measure (E d)).withDensity
      (fun x => ENNReal.ofReal (c*damp k x))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal ((damp_int hk).const_mul c)
      (Eventually.of_forall fun x => mul_nonneg hc.le (exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  apply Measure.ext_of_charFun
  funext ξ
  have j := charFun_gaussianReal (μ:=0) (v:=(((a*lam).toNNReal:ℝ)*‖ξ‖^2).toNNReal) 1
  rw [← isotropic_projection,charFun_apply_real,
      integral_map (by unfold angle; fun_prop) (by fun_prop),
      Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)] at j
  rw [charFun_apply,charFun_apply,integral_withDensity_eq_integral_toReal_smul m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [real_inner_comm ξ _, fun x : E d => ENNReal.toReal_ofReal (show 0 ≤ c*damp k x from
    mul_nonneg hc.le (exp_pos _).le)]
  simp only [Complex.ofReal_one,one_mul,angle] at j
  unfold noise
  rw [j]
  let f := fun x : E d => Complex.exp (-(k:ℂ)*↑‖x‖^2+Complex.I*↑⟪ξ,x⟫)
  have e (x : E d) : (c*damp k x) • Complex.exp (↑⟪ξ,x⟫ * Complex.I) = (c:ℂ)*f x := by
    unfold damp f
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp,Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [e]
  rw [integral_const_mul]
  unfold f
  rw [integral_cexp_neg_mul_sq_norm_add (show 0 < (k:ℂ).re from hk),
    finrank_euclideanSpace_fin,← mul_assoc]
  have z : (c:ℂ) * ((π:ℂ)/k)^((d:ℂ)/2) = 1 := by
    have j : c * (π/k)^((d:ℝ)/2) = 1 := inv_mul_cancel₀ (by positivity)
    simpa [Complex.ofReal_cpow (show 0 ≤ π/k by positivity)] using congrArg Complex.ofReal j
  rw [z,one_mul]
  congr 1
  unfold k
  simp [Complex.I_sq]
  ring_nf
  simp
  ring

theorem heat_differentiable {Ω : Set (E d)} (m : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) :
    Differentiable ℝ (heatProfile Ω lam a) := by
  let k := 1/(2*(a*lam))
  let c := ((π/k)^((d:ℝ)/2))⁻¹
  let g := fun x : E d => c * damp k x
  have hk : 0 < k := by unfold k; positivity
  have hc : 0 < c := by unfold c; positivity
  have eq (x : E d) : heatProfile Ω lam a x = ∫ y in Ω, g (x-y) := by
    unfold heatProfile blur
    rw [noise_density hl ha]
    change (∫ z, Ω.indicator (1 : E d → ℝ) (x+z) ∂volume.withDensity
      (fun z => ENNReal.ofReal (g z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (by unfold g damp; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_indicator m,
      ← integral_add_left_eq_self (Ω.indicator (fun y => g (x-y))) x]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ g z from mul_nonneg hc.le (exp_pos _).le)]
    by_cases hz : x+z ∈ Ω <;> simp [hz,g,damp]
  have hg : ContDiff ℝ 1 g := by exact contDiff_const.mul (contDiff_const.mul (contDiff_id.norm_sq ℝ)).exp
  have dg := hg.continuous_fderiv le_rfl
  rw [funext eq]
  intro x
  have comp := (Metric.isBounded_ball (x:=x) (r:=1) |>.sub hb).isCompact_closure
  obtain ⟨C,hC⟩ := comp.exists_bound_of_continuousOn dg.continuousOn
  have i : IntegrableOn (fun y => g (x-y)) Ω := by
    have h : Continuous (fun y => g (x-y)) := hg.continuous.comp (continuous_const.sub continuous_id)
    exact (h.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=ℝ)
    (F:=fun x y => g (x-y)) (F':=fun x y => fderiv ℝ g (x-y)) (bound:=fun _ => C)
    (show (0:ℝ) < 1 from zero_lt_one)
    (Eventually.of_forall fun z => (hg.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable) i
    (dg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem m] with y hy
        exact fun u hu => hC (u-y) (subset_closure (Set.sub_mem_sub hu hy)))
    (integrableOn_const hb.measure_lt_top.ne)
    (Eventually.of_forall fun y u _ => by
      simpa using (((hg.differentiable le_rfl) (u-y)).hasFDerivAt.comp u
        ((hasFDerivAt_id u).sub_const y)))
  exact h.differentiableAt
end PlaneWave
