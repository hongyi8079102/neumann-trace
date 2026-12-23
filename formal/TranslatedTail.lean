import GaussTail

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


def translated (a x : ℝ) (n k : ℕ) :=
  ∫ v in Ioi (0:ℝ), (a-v)^n * tailTerm k x v

variable {x : ℝ}

theorem translated_int (a : ℝ) (hx : 0 ≤ x) (n k : ℕ) :
    IntegrableOn (fun v => (a-v)^n * tailTerm k x v) (Ioi 0) := by
  induction n generalizing k with
  | zero => simpa using tail_integrable k hx
  | succ n ih =>
    have h := ((ih k).const_mul a).sub (ih (k+1))
    unfold IntegrableOn
    convert h using 1
    funext v
    simp only [Pi.sub_apply,tailTerm,pow_succ]
    ring

theorem translated_step (a : ℝ) (hx : 0 ≤ x) (n k : ℕ) :
    translated a x (n+1) k = a * translated a x n k - translated a x n (k+1) := by
  unfold translated
  rw [← integral_const_mul,← integral_sub ((translated_int a hx n k).const_mul a)
    (translated_int a hx n (k+1))]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by simp only [tailTerm,pow_succ]; ring

theorem translated_ibp (a : ℝ) (hx : 0 ≤ x) (n k : ℕ) :
    translated a x n (k+1) = a^n*0^k + k*translated a x n (k-1) -
      n*translated a x (n-1) k - x*translated a x n k := by
  induction n generalizing k with
  | zero =>
    simpa [translated,tailMoment] using tail_recurrence k hx
  | succ n ih =>
    have e : (k:ℝ) * translated a x n (k-1+1) = k * translated a x n k := by
      cases k <;> simp
    rw [translated_step a hx n (k+1),translated_step a hx n (k-1),
      Nat.add_sub_cancel,translated_step a hx n k,ih (k+1),ih k]
    simp only [Nat.cast_add_one,Nat.add_sub_cancel,pow_succ,mul_zero]
    cases n with
    | zero => simp only [Nat.cast_zero,zero_mul]; linarith only [e]
    | succ n =>
      rw [Nat.add_sub_cancel]
      have h := translated_step a hx n k
      linear_combination e + (↑(n+1:ℕ):ℝ)*h

theorem translated_even (a : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ translated a x (2*m) 0 ∧ translated a x (2*m) 0 ≤ translated a 0 (2*m) 0 := by
  have pos (v : ℝ) : 0 ≤ (a-v)^(2*m) := by rw [pow_mul]; positivity
  constructor
  · exact integral_nonneg fun v => mul_nonneg (pos _) (by unfold tailTerm; positivity)
  apply integral_mono_ae (translated_int a hx _ _) (translated_int a le_rfl _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  refine mul_le_mul_of_nonneg_left ?_ (pos v)
  simp only [tailTerm,pow_zero,one_mul,zero_mul,sub_zero,exp_le_exp]
  exact sub_le_self _ (mul_nonneg hx (mem_Ioi.mp hv).le)

end PlaneWave
