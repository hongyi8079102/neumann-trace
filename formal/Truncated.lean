import Alternating
import FiniteCover

noncomputable section
namespace PlaneWave
open Real Metric MeasureTheory Set Filter
set_option maxHeartbeats 2000000
variable {d : ℕ}

def coeffExp (c : ℝ) (j : ℕ) := (-c)^j/j.factorial
def polyIntegral (S : Set (E d)) (T P : E d → ℝ) (c : ℝ) (n : ℕ) :=
  ∫ x in S, P x * truncExp n (c*T x)

theorem on_bounded {S : Set (E d)} (b : Bornology.IsBounded S) {f : E d → ℝ}
    (hf : Continuous f) : IntegrableOn f S :=
  (hf.continuousOn.integrableOn_compact b.isCompact_closure).mono_set subset_closure

theorem trunc_continuous (n : ℕ) : Continuous (truncExp n) := by
  unfold truncExp
  fun_prop

theorem poly_integral_sum {S : Set (E d)} (b : Bornology.IsBounded S)
    {T P : E d → ℝ} (ht : Continuous T) (hp : Continuous P) (c : ℝ) (n : ℕ) :
    polyIntegral S T P c n = ∑ j ∈ Finset.range (n+1), coeffExp c j *
      (∫ x in S, P x * T x ^ j) := by
  have e (x : E d) : P x * truncExp n (c*T x) =
      ∑ j ∈ Finset.range (n+1), coeffExp c j * (P x * T x ^ j) := by
    unfold truncExp coeffExp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_mul,mul_pow]; ring
  have k (j : ℕ) : IntegrableOn (fun x => coeffExp c j * (P x * T x ^ j)) S :=
    on_bounded b (by fun_prop)
  unfold polyIntegral
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _ => k i)]
  simp_rw [integral_const_mul]

variable [NeZero d]

theorem cap_bounded (d : ℕ) [NeZero d] {y : ℝ} (hy : 0 ≤ y) :
    Bornology.IsBounded (cap d y) := by
  apply (isBounded_ball (x:=(0:E d)) (r:=1)).subset
  intro x hx
  rw [mem_ball,dist_zero_right,← level_pos]
  have h := (abs_nonneg _).trans_lt (show |tilt y x| < sliceDepth y x from hx)
  unfold sliceDepth at h
  linarith

theorem mass_truncated (hd : d ≤ 41) (n : ℕ) :
    polyIntegral (ball (0:E d) 1) level (fun x => offset d+level x) (decay d) (2*n+1) ≤
    unitMass d := by
  let f := fun x : E d => (offset d+level x)*exp (-(decay d*level x))
  have e (x : E d) : (offset d+level x)*unitWeight x = (ball (0:E d) 1).indicator f x := by
    by_cases h : ‖x‖ < 1 <;>
      simp [f,decay,unitWeight,window,level_pos,indicator,mem_ball,h,profile,hd,neg_mul]
  unfold unitMass polyIntegral
  simp_rw [e]
  rw [integral_indicator measurableSet_ball]
  have m := trunc_continuous (2*n+1)
  have i : IntegrableOn (fun x : E d => (offset d+level x)*truncExp (2*n+1) (decay d*level x))
      (ball 0 1) := on_bounded isBounded_ball (by unfold level; fun_prop)
  have k : IntegrableOn f (ball 0 1) := on_bounded isBounded_ball (by unfold f level; fun_prop)
  apply integral_mono_ae i k
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have p := (level_pos x).mpr (by simpa [mem_ball] using hx)
  have h : 0 < offset d := by unfold offset; split_ifs <;> positivity
  have c : 0 < decay d := by unfold decay; split_ifs <;> positivity
  exact mul_le_mul_of_nonneg_left (trunc_odd n (mul_pos c p).le) (add_pos h p).le

theorem lens_truncated (hd : d ≤ 41) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    midIntegral (axis d y) ≤ polyIntegral (cap d y) (sliceDepth y)
      (fun x => (offset d+y+sliceDepth y x)^2) (2*decay d) (2*n) := by
  unfold midIntegral polyIntegral
  simp_rw [finite_shape hd hy]
  rw [integral_indicator (cap_meas _ _)]
  have m := trunc_continuous (2*n)
  have b := cap_bounded d hy
  have i : IntegrableOn (fun x => (offset d+y+sliceDepth y x)^2*exp (-2*decay d*sliceDepth y x))
      (cap d y) := on_bounded b (by unfold sliceDepth level; fun_prop)
  have k : IntegrableOn (fun x => (offset d+y+sliceDepth y x)^2*truncExp (2*n) (2*decay d*sliceDepth y x))
      (cap d y) := on_bounded b (by unfold sliceDepth level; fun_prop)
  apply integral_mono_ae i k
  filter_upwards [ae_restrict_mem (cap_meas d y)] with x hx
  have p := (abs_nonneg _).trans_lt (show |tilt y x| < sliceDepth y x from hx)
  have c : 0 < decay d := by unfold decay; split_ifs <;> positivity
  simp only [neg_mul]
  exact mul_le_mul_of_nonneg_left (trunc_even n (by positivity)) (sq_nonneg _)
end PlaneWave
