import RellichClosed
import Alternating
noncomputable section
namespace GlobalDual
open PlaneWave Upper MeasureTheory Real Set Filter
open scoped ENNReal
set_option maxHeartbeats 2000000

def trial (p : ℝ → ℝ) (s : ℝ) := floorS s * p s
def gap (p : ℝ → ℝ) (s : ℝ) :=
  floorS s * (source s - 12/25 * trial p s - action limitK (trial p) s)

theorem floor_cont : Continuous floorS := continuous_const.max continuous_id

theorem trial_mem {p : ℝ → ℝ} (h : MemLp p 2 μ₁) : MemLp (trial p) 2 μ₁ := by
  apply (memLp_two_iff_integrable_sq (floor_cont.aestronglyMeasurable.mul
    h.aestronglyMeasurable)).mpr
  simp only [Pi.mul_apply,mul_pow]
  exact bounded_factor (floor_cont.pow 2) h.integrable_sq

theorem dual_point {h p a k v : ℝ} (l : 3/20 ≤ h) (n : 0 ≤ v) (o : p*v = 0) :
    let u := h*p
    let b := (12/25-3/10)*u+k
    let r := h*(a-12/25*u-k)
    b*u + (max 0 (a-b))^2 / (3/10) ≤ (h*a+r)*p + 150*(r+v)^2 := by
  intro u b r
  have hp : 0 < h := by linarith
  have m : h*max 0 (a-b) ≤ |h*(a-b)+v| := by
    rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
    exact max_le (abs_nonneg _) ((le_add_of_nonneg_right n).trans (le_abs_self _))
  have t := pow_le_pow_left₀ (mul_nonneg hp.le (le_max_left _ _)) m 2
  rw [sq_abs,mul_pow] at t
  have c : 10/3 ≤ 150*h^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have d := mul_le_mul_of_nonneg_right c (sq_nonneg (r+v))
  unfold b u r at *
  nlinarith only [t,d,congrArg (fun z => h^2*z) o]

theorem scaled_bound {p v : ℝ → ℝ} (h : MemLp p 2 μ₁)
    (n : ∀ᵐ s ∂μ₁, 0 ≤ v s) (o : ∀ᵐ s ∂μ₁, p s * v s = 0)
    {L : ℝ → ℝ} (i : Integrable L μ₁)
    (b : ∀ᵐ s ∂μ₁, (floorS s * source s + gap p s)*p s + 150*(gap p s + v s)^2 ≤ L s) :
    windowDual (3/10) (trial p) ≤ ∫ s, L s ∂μ₁ := by
  have a := trial_mem h
  have j := shifted_mem (3/10) a
  have c : Integrable (fun s => max 0 (source s-shifted (3/10) (trial p) s)^2) μ₁ := by
    simpa only [Pi.sub_apply,max_comm (0:ℝ)] using (source_mem.sub j).pos_part.integrable_sq
  rw [windowDual,← integral_div,← integral_add (f:=fun s => shifted (3/10) (trial p) s * trial p s) (j.integrable_mul a) (c.div_const _)]
  apply integral_mono_ae ((j.integrable_mul a).add (c.div_const _)) i
  filter_upwards [b,n,o] with s bs ns os
  exact (dual_point (a:=source s) (k:=action limitK (trial p) s)
    (show 3/20 ≤ floorS s from le_max_left _ _) ns os).trans bs

theorem trace_by_trial {p : ℝ → ℝ} (h : MemLp p 2 μ₁)
    (num : windowDual (3/10) (trial p) ≤ 73255/100000) : TraceClaim := by
  have e : exp (-16) / (12/25) ≤ 1/100000 := by
    have a := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 16 by norm_num) 11
    rw [exp_neg]
    norm_num [Finset.sum_range_succ,Nat.factorial] at a
    rw [div_le_iff₀ (by norm_num),inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  have bound : dualValue (3/10) (trial p) ≤ 73256/100000 := by
    unfold dualValue
    linarith
  refine ⟨trace_lower,?_⟩
  have t : ENNReal.ofReal (73258/100000) < (3663/5000:ℝ≥0∞) := by
    have z : ENNReal.ofReal (3663/5000) = 3663/5000 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [← z,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  by_contra! bad
  obtain ⟨d,hd,Ω,a,next⟩ := transfer_of_models Rellich.stripes (soft_of_density density_radial)
    (1/1000000) (by norm_num)
  obtain ⟨μ,hμ,supp,lo⟩ := bad_at_every_domain (by norm_num) (t.trans_le bad) hd a
  obtain ⟨f,hf,pos,mass,en⟩ := next μ hμ supp (by linarith only [lo])
  have cert := scaled_dual (by norm_num : (0:ℝ)<3/10) (by norm_num) hf
    (trial_mem h) pos (by norm_num : (0:ℝ) ≤ 73258/100000)
  linarith only [cert,bound,lo,mass,en]

end GlobalDual
