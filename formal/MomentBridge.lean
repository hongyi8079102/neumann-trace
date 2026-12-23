import WindowAdd
import ScoreSound
import LossSound
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Set Upper
set_option maxHeartbeats 380000
set_option maxRecDepth 6000

def actionIdentity : Prop := ∀ s ∈ window,
  action model (active candidate) s = if s ≤ 3/20 then lowFun s else highFun s

theorem square_integral :
    (∫ s in Ioc (0:ℝ) (3/20), lowFunGap s ^ 2) +
    (∫ s in Ioc (3/20:ℝ) (1/5), midFunGap s ^ 2) +
    (∫ s in Ioc (1/5:ℝ) 16, mainFun s ^ 2) ≤ 1/10^7 := by
  have k {v : P} {f : ℝ → ℝ} (h : ∀ s, Holds s v (f s)) (s : ℝ) :
      Holds s (lossCode v) (f s ^ 2) := by rw [sq];exact (h s).mul (h s)
  exact loss_sound (n:=321) (v:=lossCode lowGap) (w:=lossCode midGap) (u:=lossCode mainGap)
    (f:=fun s => lowFunGap s ^ 2) (g:=fun s => midFunGap s ^ 2) (h:=fun s => mainFun s ^ 2)
    (k low_gap_sound) (k mid_gap_sound) (k main_sound) loss_check

theorem real_moments (a : actionIdentity) : moments candidate := by
  let p := active candidate
  let r := residual p
  have i : MemLp p 2 μ₁ := (cont_mem candidate_cont).indicator measurableSet_Ioi
  have j : MemLp r 2 μ₁ := residual_mem i
  have main (s : ℝ) (hs : s ∈ Ioc (1/5:ℝ) 16) :
      floorS s = s ∧ p s = candidate s ∧ r s = mainFun s ∧ slack s = 0 := by
    have h := hs.1
    have e : ¬ s ≤ 3/20 := by linarith
    have l : floorS s = s := max_eq_right (by linarith)
    have u : p s = candidate s := indicator_of_mem (mem_Ioi.mpr h) _
    refine ⟨l,u,?_,indicator_of_notMem (mt mem_Iic.mp (not_le.mpr h)) _⟩
    unfold r residual mainFun
    rw [l,u,a s ⟨by linarith,hs.2⟩,if_neg e]
  refine ⟨candidate_norm,?_,?_⟩
  · have eq : score p src r = (Ioi (1/5:ℝ)).indicator (fun s =>
        (floorS s * src s + r s) * candidate s) := by
      ext s
      by_cases h : s ∈ Ioi (1/5:ℝ)
      · rw [score,show p s = candidate s from indicator_of_mem h _,indicator_of_mem h]
      · rw [score,show p s = 0 from indicator_of_notMem h _,indicator_of_notMem h,mul_zero]
    change (∫ s, score p src r s ∂μ₁) ≤ _
    rw [eq,μ₁,setIntegral_indicator measurableSet_Ioi,
      show window ∩ Ioi (1/5:ℝ) = Ioc (1/5) 16 by
        ext s;exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨le_trans (by norm_num : (0:ℝ) ≤ 1/5) h.1.le,h.2⟩,h.1⟩⟩]
    refine le_trans (le_of_eq ?_) line_integral
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change (floorS s * src s + r s)*candidate s = lineFun s
    rw [(main s hs).1,(main s hs).2.2.1,lineFun]
  · have I : Integrable (fault r slack) μ₁ := (j.add slack_mem).integrable_sq
    rw [split_window I]
    refine le_trans (le_of_eq ?_) square_integral
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        have l : s ≤ 1/5 := by linarith [hs.2]
        have z : p s = 0 := indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr l)) _
        change (residual p s + slack s)^2 = _
        rw [residual,z,a s ⟨hs.1.le,by linarith⟩,if_pos hs.2,slack,
          indicator_of_mem (mem_Iic.mpr l),floorS,max_eq_left hs.2,mul_zero,sub_zero]
        rfl
      · apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        have z : p s = 0 := indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hs.2)) _
        change (residual p s + slack s)^2 = _
        rw [residual,z,a s ⟨by linarith [hs.1],by linarith [hs.2]⟩,if_neg (not_le.mpr hs.1),
          slack,indicator_of_mem (mem_Iic.mpr hs.2),floorS,max_eq_right hs.1.le,mul_zero,sub_zero]
        rfl
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      change (r s + slack s)^2 = _
      rw [(main s hs).2.2.1,(main s hs).2.2.2,add_zero]

theorem trace_of_action (a : actionIdentity) : PlaneWave.TraceClaim :=
  trace_of_moments candidate_cont (real_moments a)

end GlobalDual
