import PolynomialAction
import MomentBridge

noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Upper Set
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem component_int (s : ℝ) (j w : ℕ) :
    Integrable (fun t => piece j (w/10^14) (s,t) * candidate t) ν := by
  apply on_trial
  apply Continuous.mul _ candidate_cont
  unfold piece floorS PlaneWave.truncExp
  fun_prop

theorem component_eq (s : ℝ) (j w : ℕ) :
    (∫ t, piece j (w/10^14) (s,t) * candidate t ∂ν) = component s (floorS s) j w := by
  unfold component ν
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have h : floorS t = t := max_eq_right (by linarith [ht.1])
  simp only [piece,bump,h]

theorem action_full (s : ℝ) :
    action model (active candidate) s = full s (floorS s) := by
  have e (t : ℝ) : model (s,t) * active candidate t =
      (Ioi (1/5:ℝ)).indicator (fun t => model (s,t)*candidate t) t := by
    by_cases h : t ∈ Ioi (1/5:ℝ)
    · rw [active,indicator_of_mem h,indicator_of_mem h]
    · rw [active,indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  unfold action
  simp_rw [e]
  rw [μ₁,setIntegral_indicator measurableSet_Ioi,
    show window ∩ Ioi (1/5:ℝ) = Ioc (1/5) 16 by
      ext t;exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨le_trans (by norm_num : (0:ℝ) ≤ 1/5) h.1.le,h.2⟩,h.1⟩⟩]
  have a := component_int s 1 775977920246
  have b := component_int s 2 149579766
  have c := component_int s 3 56500525
  rw [full,← component_eq,← component_eq,← component_eq,
    ← integral_add' a b,← integral_add' (a.add b) c]
  simp only [ν,model,Pi.add_apply,add_mul,Nat.cast_one,Nat.cast_ofNat]

end GlobalDual
