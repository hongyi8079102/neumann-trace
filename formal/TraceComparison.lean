import Counting
import TraceBound

/-! Trace inequality in kernel language, via finite sampling (Ji, Lemma 2.1
and Hexagon 2612.03993v1, Sections 4–5). The frequency law may have mass
outside the unit ball. No spectral coordinates are supplied as inputs. -/
noncomputable section
namespace PlaneWave
open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise
variable {d : ℕ} {Ω : Set (E d)}
set_option maxHeartbeats 1600000

theorem trial_count (a : Admissible Ω) (k : ℕ) (t : TrialAbove (spatial Ω) k) :
    k < neumannCount Ω 1 := by
  obtain ⟨s,T,hs,c,p,_⟩ := on_set volume (a.1.measure_pos volume a.2.1).ne'
    a.2.2.1.measure_lt_top.ne t
  refine hs.trans_le (smooth_count a zero_lt_one (Nat.zero_le k |>.trans_lt hs) T c ?_)
  intro z hz
  simpa only [energyAt,one_pow,one_mul,energy] using p z hz

def squareMass (Ω : Set (E d)) (η : Measure (E d)) :=
  ∫ z, Complex.normSq (kernel (spatial Ω) z.1 z.2) ∂η.prod η

theorem ball_trace (a : Admissible Ω) (ν : Measure (E d)) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ p ∂ν, ‖p‖ < 1) (ht : 0 < ∫ p, deficit p ∂ν) :
    (∫ p, deficit p ∂ν)^2 ≤ neumannCount Ω 1 * squareMass Ω ν := by
  haveI : IsProbabilityMeasure (spatial Ω) :=
    cond_isProbabilityMeasure_of_finite (a.1.measure_pos volume a.2.1).ne'
      a.2.2.1.measure_lt_top.ne
  have hc : ∀ᵐ p ∂ν, cut p = p := hs.mono fun _ h => if_pos h.le
  have tr : (∫ p, 1-‖cut p‖^2 ∂ν) = ∫ p, deficit p ∂ν := by
    apply integral_congr_ae
    filter_upwards [hc] with p hp
    rw [hp,deficit]
  let K := fun p q => kernel (spatial Ω) (cut p) (cut q)
  have hi := sq_integrable ν K (pull_measurable _ (kernel_measurable _) _ cut_measurable)
    (fun p q => kernel_bound _ (cut_norm p) (cut_norm q))
  have e : (∫ p, ∫ q, Complex.normSq (K p q) ∂ν ∂ν) = squareMass Ω ν := by
    refine (integral_prod _ hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae hc] with z hz hw
    simp only [Function.uncurry,K,hz,hw]
  by_contra! bad
  apply (lt_irrefl (neumannCount Ω 1))
  apply trial_count a
  apply trial_above (spatial Ω) ν cut cut_measurable cut_norm (tr.symm ▸ ht)
  rw [tr,show (∫ p, ∫ q, Complex.normSq (kernel (spatial Ω) (cut p) (cut q)) ∂ν ∂ν) =
    squareMass Ω ν from e]
  exact bad

theorem full_trace (a : Admissible Ω) (η : Measure (E d)) (he : traceLaw η) :
    (∫ p, deficit p ∂η)^2 ≤ neumannCount Ω 1 * squareMass Ω η := by
  obtain ⟨hf,hi,ht⟩ := he
  haveI : IsFiniteMeasure η := hf
  haveI : IsProbabilityMeasure (spatial Ω) :=
    cond_isProbabilityMeasure_of_finite (a.1.measure_pos volume a.2.1).ne'
      a.2.2.1.measure_lt_top.ne
  let B := {p : E d | ‖p‖ < 1}
  have mb : MeasurableSet B := measurableSet_lt measurable_norm measurable_const
  have i : Integrable deficit η := (integrable_const _).sub hi
  have rise : (∫ p, deficit p ∂η) ≤ ∫ p in B, deficit p ∂η := by
    rw [← integral_indicator mb]
    apply integral_mono i (i.indicator mb)
    intro p
    by_cases hp : p ∈ B
    · rw [Set.indicator_of_mem hp]
    rw [Set.indicator_of_notMem hp,deficit]
    have hp' : 1 ≤ ‖p‖ := not_lt.mp hp
    nlinarith
  have pos := ht.trans_le rise
  have hB : η B ≠ 0 := by
    intro h
    rw [Measure.restrict_eq_zero.mpr h,integral_zero_measure] at pos
    exact (lt_irrefl _ pos)
  haveI : IsProbabilityMeasure (cond η B) := cond_isProbabilityMeasure hB
  have m : 0 < (η B).toReal⁻¹ :=
    inv_pos.mpr (ENNReal.toReal_pos hB (measure_ne_top η B))
  have mass : (∫ p, deficit p ∂cond η B) = (η B).toReal⁻¹ * ∫ p in B, deficit p ∂η := by
    rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  let F := fun z : E d × E d => Complex.normSq (kernel (spatial Ω) z.1 z.2)
  have fi : Integrable F (η.prod η) := square_integrable _ _ hi
  have cuti : Integrable F ((η.restrict B).prod (η.restrict B)) := by
    rw [Measure.prod_restrict]
    exact fi.integrableOn
  have q : squareMass Ω (cond η B) = ((η B).toReal⁻¹)^2 * ∫ z in B ×ˢ B, F z ∂η.prod η := by
    have ci : Integrable F ((cond η B).prod (cond η B)) := by
      have j : Integrable (fun p => ‖p‖^2) (cond η B) := by
        exact hi.integrableOn.smul_measure (by simp [hB])
      exact square_integrable _ _ j
    change (∫ z, F z ∂(cond η B).prod (cond η B)) = _
    rw [integral_prod F ci,← Measure.prod_restrict,integral_prod F cuti]
    simp_rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,integral_const_mul]
    ring
  have t := ball_trace a (cond η B) (ae_cond_mem mb) (mass.symm ▸ mul_pos m pos)
  rw [q,mass,mul_pow,mul_left_comm] at t
  have u := le_of_mul_le_mul_left t (sq_pos_of_pos m)
  exact (pow_le_pow_left₀ ht.le rise 2).trans (u.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral fi (Filter.Eventually.of_forall fun _ => Complex.normSq_nonneg _))
    (Nat.cast_nonneg _)))

theorem weyl_pos (a : Admissible Ω) : 0 < weyl Ω :=
  mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne)
    (div_pos (ENNReal.toReal_pos (a.1.measure_pos volume a.2.1).ne'
      a.2.2.1.measure_lt_top.ne) (by positivity))

theorem best_le_count (a : Admissible Ω) :
    bestRatio Ω ≤ ENNReal.ofReal ((neumannCount Ω 1 : ℝ) / weyl Ω) := by
  refine iSup_le fun η => iSup_le fun he => ?_
  have h := full_trace a η he
  have hq : 0 < squareMass Ω η := by
    by_contra! hq
    exact (sq_pos_of_pos he.2.2).not_ge
      (h.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hq))
  have hw := weyl_pos a
  unfold squareMass at h hq
  unfold traceRatio
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hw hq)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (mul_pos hw hq) hw,mul_comm (weyl Ω),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h hw.le

theorem trace_lower_of_estimates
    (heat : ∀ (d : ℕ), 2 ≤ d → ∀ Ω : Set (E d), Admissible Ω → HeatEstimate Ω)
    (inside : ∀ d, 2 ≤ d → LensEstimate d) : 3617/5000 ≤ traceConstant := by
  apply trace_lower_of_average
  exact fun d hd Ω a => open_average hd Ω a.1 a.2.1 a.2.2.1.measure_lt_top.ne
    (heat d hd Ω a) (inside d hd)
end PlaneWave
