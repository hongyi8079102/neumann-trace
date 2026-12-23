import RadialForm

noncomputable section
namespace Upper
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1800000

theorem positive_exponential {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Integrable f μ₁) :
    0 ≤ form (fun z => exp (a*(z.1*z.2))) f f := by
  let P (n : ℕ) (z : Pair) := ∑ i ∈ Finset.range n, (a*(z.1*z.2))^i / i.factorial
  have cont (n) : Continuous (P n) := by unfold P; fun_prop
  have pos (n) : 0 ≤ form (P n) f f := by
    induction n with
    | zero => simp [form,P]
    | succ n ih =>
      let k := fun s : ℝ => s^n
      let R := fun z : Pair => a^n / (n.factorial:ℝ) * (k z.1 * k z.2)
      have e : P (n+1) = P n + R := by
        funext z
        simp only [P,Finset.sum_range_succ,Pi.add_apply,R,k,mul_pow]
        ring
      rw [e,form_add (cont n) (show Continuous R by unfold R k; fun_prop) hf]
      apply add_nonneg ih
      unfold R
      rw [form_scale,form_rank]
      positivity
  let G := fun z : Pair => exp (a*(z.1*z.2))
  have lim : Tendsto (fun n => form (P n) f f) atTop (𝓝 (form G f f)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun z => ‖G z * (f z.1 * f z.2)‖)
      (fun n => (form_integrable (cont n) hf hf).aestronglyMeasurable)
      (form_integrable (show Continuous G by unfold G; fun_prop) hf hf).norm
    · intro n
      filter_upwards [window_ae] with z hz
      have a0 := mul_nonneg ha (mul_nonneg hz.1.1 hz.2.1)
      have p : 0 ≤ P n z := Finset.sum_nonneg fun _ _ => by positivity
      rw [norm_mul,norm_mul (G z),Real.norm_eq_abs,Real.norm_eq_abs (G z),
        abs_of_nonneg p,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (sum_le_exp_of_nonneg a0 _) (norm_nonneg _)
    · refine Eventually.of_forall fun z => ?_
      apply Tendsto.mul_const
      unfold G P
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).tendsto_sum_nat
  exact ge_of_tendsto lim (Eventually.of_forall pos)

def G (y : ℝ) (z : Pair) := exp (-y/2 - (z.1-z.2)^2/(8*y)) / √(8*π*y)
def good (y : ℝ) (z : Pair) :=
  G y z * ((1+y/floorS z.1)*(1+y/floorS z.2))
def remK (y : ℝ) (z : Pair) :=
  G y z * ((floorS z.1-floorS z.2)^2/(4*floorS z.1*floorS z.2))

theorem good_cont (y : ℝ) : Continuous (good y) := by
  unfold good G
  unfold floorS; fun_prop (disch := intros; exact (floor_pos _).ne')

theorem rem_cont (y : ℝ) : Continuous (remK y) := by
  unfold remK G
  unfold floorS; fun_prop (disch := intros; exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) (floor_pos _)) (floor_pos _)).ne')

theorem good_pos {y : ℝ} (hy : 0 < y) {f : ℝ → ℝ} (hf : Integrable f μ₁) :
    0 ≤ form (good y) f f := by
  let p := fun s => exp (-s^2/(8*y)) * (1+y/floorS s)
  have cp : Continuous p := by
    unfold p
    unfold floorS; fun_prop (disch := intros; exact (floor_pos _).ne')
  have h := positive_exponential (show 0 ≤ 1/(4*y) by positivity) (bounded_factor cp hf)
  refine (mul_nonneg (show 0 ≤ exp (-y/2)/√(8*π*y) by positivity) h).trans_eq ?_
  unfold form
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have e : -y/2 - (z.1-z.2)^2/(8*y) =
      -y/2 + 1/(4*y)*(z.1*z.2) + -z.1^2/(8*y) + -z.2^2/(8*y) := by field_simp; ring
  simp only [good,G,p]
  rw [e,exp_add,exp_add,exp_add]
  ring
end Upper
