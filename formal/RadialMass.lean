import RadialLimit
import HalfLineDual

noncomputable section
namespace Upper
open MeasureTheory Real Set Filter Topology
set_option maxHeartbeats 1200000

/-- Square root of the depth density, extended by zero for s ≥ d/2 when d > 2. -/
def depthRoot (d : ℕ) (s : ℝ) := (max (1-2*s/(d:ℝ)) 0)^(((d:ℝ)-2)/4)

theorem depth_pointwise (s : ℝ) :
    Tendsto (fun d => depthRoot d s) atTop (𝓝 (source s)) := by
  have p : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x:=2*s)).div_atTop p
  have b := (tendsto_const_nhds (x:=(1:ℝ))).sub t
  have a := (tendsto_const_nhds (x:=-s/2)).add ((tendsto_const_nhds (x:=s)).div_atTop p)
  rw [add_zero] at a
  rw [sub_zero] at b
  have z := a.div b one_ne_zero
  rw [div_one] at z
  have h : ∀ᶠ d : ℕ in atTop, exp ((-s/2+s/d)/(1-2*s/d)) ≤ depthRoot d s ∧
      depthRoot d s ≤ exp (-s/2+s/d) := by
    filter_upwards [p.eventually (eventually_gt_atTop 2),b.eventually (lt_mem_nhds one_pos)] with d hd hb
    let r := 1-2*s/(d:ℝ)
    have hr : 0 < r := hb
    have hd' : 0 < (d:ℝ) := by linarith
    have k : 0 ≤ ((d:ℝ)-2)/4 := by linarith
    have e : (r-1)*(((d:ℝ)-2)/4) = -s/2+s/d := by
      unfold r
      field_simp
      ring
    unfold depthRoot
    rw [max_eq_left hr.le,rpow_def_of_pos hr,exp_le_exp,exp_le_exp,← e]
    constructor
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos hr) k)
      change _ / r = _
      rw [div_eq_iff hr.ne', mul_right_comm (1-r⁻¹),sub_mul 1 r⁻¹ r,inv_mul_cancel₀ hr.ne']
      ring
    · exact mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hr) k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' z.rexp a.rexp (h.mono fun _ x => x.1)
    (h.mono fun _ x => x.2)

theorem depth_dominated {d : ℕ} (hd : 4 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    ‖(depthRoot d s - source s)^2‖ ≤ exp ((-1/2)*s) := by
  have d4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have k : 0 < ((d:ℝ)-2)/4 := by linarith
  have dp : 0 < (d:ℝ) := by linarith
  have a : depthRoot d s ≤ exp (-s/4) := by
    unfold depthRoot
    by_cases h : 0 < 1-2*s/(d:ℝ)
    · rw [max_eq_left h.le,rpow_def_of_pos h,exp_le_exp]
      refine (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos h) k.le).trans ?_
      rw [sub_right_comm,sub_self,zero_sub,neg_div,neg_mul,neg_le_neg_iff]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) dp]
      nlinarith [mul_nonneg hs (sub_nonneg.mpr d4)]
    · rw [max_eq_right (le_of_not_gt h),zero_rpow k.ne']
      exact (exp_pos _).le
  have b : source s ≤ exp (-s/4) := exp_le_exp.mpr (by linarith)
  have c : 0 ≤ depthRoot d s := rpow_nonneg (le_max_right _ _) _
  have e : 0 ≤ source s := (exp_pos _).le
  rw [Real.norm_of_nonneg (sq_nonneg _),show (-1/2)*s = -s/4 + -s/4 by ring,exp_add,← sq]
  exact sq_le_sq' (by linarith) (by linarith)

theorem depth_L2 :
    Tendsto (fun d => ∫ s, (depthRoot d s - source s)^2 ∂halfLine) atTop (𝓝 0) := by
  have i : Integrable (fun s : ℝ => exp ((-1/2)*s)) halfLine :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) (-1)).mono_set
      (Ici_subset_Ioi.mpr (by norm_num))
  have h : ∀ᶠ d : ℕ in atTop, Continuous (fun s => (depthRoot d s - source s)^2) := by
    filter_upwards [eventually_ge_atTop 4] with d hd
    have e : 0 ≤ ((d:ℝ)-2)/4 := by linarith [show (4:ℝ) ≤ d by exact_mod_cast hd]
    have c : Continuous (depthRoot d) := (continuous_rpow_const e).comp
      (show Continuous (fun s : ℝ => max (1-2*s/(d:ℝ)) 0) by fun_prop)
    unfold source
    fun_prop
  have l : ∀ s : ℝ, Tendsto (fun d => (depthRoot d s - source s)^2) atTop (𝓝 0) := by
    intro s
    simpa using ((depth_pointwise s).sub_const (source s)).pow 2
  simpa using tendsto_integral_filter_of_dominated_convergence (f:=fun _ => (0:ℝ)) _
    (h.mono fun _ c => c.aestronglyMeasurable)
    ((eventually_ge_atTop 4).mono fun _ hd => (ae_restrict_mem measurableSet_Ici).mono
      fun _ hs => depth_dominated hd hs) i (Eventually.of_forall l)

/-- A single dimension threshold works even when the normalized profile varies with d. -/
theorem mass_convergence {B ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f : ℝ → ℝ, MemLp f 2 halfLine →
      (∫ s, f s ^ 2 ∂halfLine) ≤ B → (∫ s, depthRoot d s * f s ∂halfLine) = 1 →
        |1 - totalMass f| ≤ ε := by
  have u : MemLp source 2 halfLine := by
    have c : Continuous source := by unfold source;fun_prop
    apply (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
    simpa only [source,sq,← exp_add,show ∀ s : ℝ, -s/2 + -s/2 = -s by intro;ring]
      using (integrableOn_exp_neg_Ioi (-1)).mono_set (Ici_subset_Ioi.mpr (by norm_num : (-1:ℝ) < 0))
  have v := depth_L2.sqrt.mul_const (√B)
  rw [sqrt_zero,zero_mul] at v
  filter_upwards [eventually_ge_atTop 4,v.eventually (gt_mem_nhds he)] with d d4 hd
  intro f h b e
  have i : Integrable (fun s => depthRoot d s * f s) halfLine := by
    by_contra hn
    rw [integral_undef hn] at e
    exact zero_ne_one e
  have j : Integrable (fun s => source s * f s) halfLine := u.integrable_mul h
  let g := fun s => depthRoot d s - source s
  have m : MemLp g 2 halfLine := by
    have k : 0 ≤ ((d:ℝ)-2)/4 := by linarith [show (4:ℝ) ≤ d by exact_mod_cast d4]
    have w : Continuous (depthRoot d) := (continuous_rpow_const k).comp
      (show Continuous (fun s : ℝ => max (1-2*s/(d:ℝ)) 0) by fun_prop)
    have c : Continuous g := w.sub (by unfold source;fun_prop)
    apply (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
    have t : Integrable (fun s : ℝ => exp ((-1/2)*s)) halfLine :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) (-1)).mono_set
        (Ici_subset_Ioi.mpr (by norm_num))
    exact t.mono' (c.pow 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ici).mono
      fun _ hs => depth_dominated d4 hs)
  have p : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have a := integral_mul_norm_le_Lp_mul_Lq p
    (show MemLp g (ENNReal.ofReal 2) halfLine by simpa using m)
    (show MemLp f (ENNReal.ofReal 2) halfLine by simpa using h)
  simp only [rpow_two,Real.norm_eq_abs,sq_abs,← sqrt_eq_rpow] at a
  have r : (∫ s, g s * f s ∂halfLine) = 1 - totalMass f := by
    simp only [g,sub_mul,integral_sub i j,e,totalMass]
  rw [← r,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,Real.norm_eq_abs]
  exact a.trans ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt b) (sqrt_nonneg _)).trans hd.le)

end Upper
