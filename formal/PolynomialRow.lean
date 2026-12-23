import RawMoments
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set
set_option maxHeartbeats 1700000

theorem on_trial {f : ℝ → ℝ} (h : Continuous f) : Integrable f ν :=
  IntegrableOn.mono_set (h.continuousOn.integrableOn_compact isCompact_Icc) Ioc_subset_Icc_self

theorem translate_moment (s : ℝ) (n b : ℕ) :
    (∫ t, (s-t)^n * t^b * candidate t ∂ν) = partRow s n b (n+1) := by
  let a (i : ℕ) := s^(n-i)*((-1)^i*(n.choose i:ℝ))
  have e (t : ℝ) : (s-t)^n * t^b * candidate t =
      ∑ i ∈ Finset.range (n+1), a i * (t^(i+b)*candidate t) := by
    rw [sub_eq_neg_add,add_pow,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow,pow_add]; unfold a
    ring
  simp_rw [e]
  rw [integral_finset_sum (f:=fun i t => a i * (t^(i+b)*candidate t)) _ (fun i _ => on_trial
    (continuous_const.mul ((continuous_id.pow _).mul candidate_cont)))]
  unfold partRow
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,Nat.add_sub_cancel]
  unfold a moment
  ring

def integralSeries (s : ℝ) (j b n : ℕ) :=
  ∫ t, (∑ i ∈ Finset.range n, (-((s-t)^2/(8*Coercive.Y j)))^i / i.factorial) *
    t^b * candidate t ∂ν

theorem term_eq (s t : ℝ) (j b k : ℕ) :
    (-((s-t)^2/(8*Coercive.Y j)))^k / k.factorial * t^b * candidate t =
      (-1)^k * ((↑(5^k:ℕ):ℝ) / (↑((62*j*j)^k * fac k:ℕ):ℝ) *
      ((s-t)^(2*k) * t^b * candidate t)) := by
  rw [fac_eq,neg_pow,div_pow,← pow_mul]
  push_cast
  rw [show 8*Coercive.Y j = 62*(j:ℝ)*j/5 by unfold Coercive.Y;ring,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem series_sound (s : ℝ) {j b n : ℕ} (hj : 0 < j) (hb : b ≤ 2) (hn : n ≤ 80) :
    Holds s (series j b n) (integralSeries s j b n) := by
  induction n with
  | zero => simpa [series,integralSeries] using hc s 0
  | succ k ih =>
    have r := row_sound s (2*k) b (by omega) (2*k+1) le_rfl
    have w := hf s (5^k) ((62*j*j)^k * fac k) (by rw [fac_eq];positivity)
    have h := (ih (by omega)).add (alt_sound (w.mul r) k)
    rw [series]
    convert h using 1
    unfold integralSeries
    simp_rw [Finset.sum_range_succ,add_mul,term_eq]
    rw [integral_add,integral_const_mul,integral_const_mul,translate_moment]
    · apply on_trial
      have := candidate_cont
      fun_prop
    · apply on_trial
      have := candidate_cont
      fun_prop

end GlobalDual
