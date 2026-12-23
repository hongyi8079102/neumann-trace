import ScoreBound
import KernelTaylor
import Factors
noncomputable section
namespace GlobalDual
open Upper Coercive Real MeasureTheory Filter Set
set_option maxHeartbeats 2100000

def model (z : Upper.Pair) :=
  piece 1 (775977920246/10^14) z + piece 2 (149579766/10^14) z +
  piece 3 (56500525/10^14) z

theorem model_cont : Continuous model := by
  unfold model piece floorS PlaneWave.truncExp
  fun_prop

theorem model_error (s t : ℝ) (a : s ∈ window) (b : t ∈ window) :
    |floorS s * limitK (s,t) * floorS t - model (s,t)| ≤ 11/10^7 := by
  have i := piece_error (by norm_num [Y]) (by norm_num [Y]) (by rw [abs_of_pos (by positivity)];norm_num) factor1 s t a b
  have j := piece_error (by norm_num [Y]) (by norm_num [Y]) (by rw [abs_of_pos (by positivity)];norm_num) factor2 s t a b
  have k := piece_error (by norm_num [Y]) (by norm_num [Y]) (by rw [abs_of_pos (by positivity)];norm_num) factor3 s t a b
  simp only [limitK,Pi.add_apply,model,mul_add,add_mul]
  rw [abs_le] at *
  constructor <;> linarith only [i.1,i.2,j.1,j.2,k.1,k.2]

def residual (p : ℝ → ℝ) (s : ℝ) :=
  floorS s * src s - 12/25*floorS s^2*p s - action model p s

theorem action_error {p : ℝ → ℝ} (h : MemLp p 2 μ₁) (m : massSq p ≤ 2)
    (s : ℝ) (hs : s ∈ window) :
    |floorS s * action limitK (trial p) s - action model p s| ≤ 66/10^7 := by
  have c : Continuous (fun t => limitK (s,t)) := limit_cont.comp (continuous_const.prodMk continuous_id)
  have d : Continuous (fun t => model (s,t)) := model_cont.comp (continuous_const.prodMk continuous_id)
  have j := h.integrable (by norm_num)
  have i := bounded_factor c ((trial_mem h).integrable (by norm_num))
  rw [action,action,← integral_const_mul,← integral_sub (i.const_mul _) (bounded_factor d j),
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (j.abs.const_mul (11/10^7)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,trial,show floorS s * (limitK (s,t) * (floorS t * p t)) -
      model (s,t) * p t = (floorS s * limitK (s,t) * floorS t - model (s,t)) * p t by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (model_error s t hs ht) (abs_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (l1_bound h m) (by norm_num : (0:ℝ) ≤ 11/10^7)).trans
      (by norm_num)

theorem residual_error {p : ℝ → ℝ} (h : MemLp p 2 μ₁) (m : massSq p ≤ 2)
    (s : ℝ) (hs : s ∈ window) : |gap p s - residual p s| ≤ 1/10^5 := by
  have a := abs_le.mp (action_error h m s hs)
  have b := abs_le.mp (src_error s hs)
  unfold gap residual
  rw [show trial p s = floorS s * p s from rfl,abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

end GlobalDual
