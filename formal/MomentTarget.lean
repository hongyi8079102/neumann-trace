import ActionError
noncomputable section
namespace GlobalDual
open Upper MeasureTheory Real Set Filter
set_option maxHeartbeats 1900000

def active (P : ℝ → ℝ) := (Ioi (1/5:ℝ)).indicator P

def slack := (Iic (1/5:ℝ)).indicator fun s =>
  25/1000 + 103/1000*s - 83/100*(floorS s-3/20)

theorem slack_pos : ∀ᵐ s ∂μ₁, 0 ≤ slack s := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  by_cases k : s ≤ 1/5
  · rw [slack,indicator_of_mem (mem_Iic.mpr k),floorS]
    rcases le_total s (3/20) with e|e
    · rw [max_eq_left e]
      linarith [hs.1]
    · rw [max_eq_right e]
      linarith
  · rw [slack,indicator_of_notMem (mt mem_Iic.mp k)]

theorem slack_zero (P : ℝ → ℝ) (s : ℝ) : active P s * slack s = 0 := by
  rcases le_or_gt s (1/5) with k|k
  · rw [active,indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr k)),zero_mul]
  · rw [slack,indicator_of_notMem (mt mem_Iic.mp (not_le.mpr k)),mul_zero]

theorem cont_mem {f : ℝ → ℝ} (c : Continuous f) : MemLp f 2 μ₁ :=
  (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
    ((c.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

theorem slack_mem : MemLp slack 2 μ₁ :=
  (cont_mem (f:=fun s : ℝ => 25/1000 + 103/1000*s - 83/100*(floorS s-3/20))
    (by unfold floorS;fun_prop)).indicator measurableSet_Iic

theorem src_mem : MemLp (trial src) 2 μ₁ := trial_mem (cont_mem (by
  unfold src PlaneWave.truncExp
  fun_prop))

theorem residual_mem {p : ℝ → ℝ} (h : MemLp p 2 μ₁) :
    MemLp (residual p) 2 μ₁ := by
  have m := (src_mem.sub ((trial_mem (trial_mem h)).const_mul (12/25))).sub
    (action_mem model_cont (h.integrable (by norm_num)))
  convert m using 1
  ext s
  simp only [Pi.sub_apply,residual,trial]
  ring

def moments (P : ℝ → ℝ) : Prop :=
  massSq (active P) ≤ 2 ∧
  (∫ s, score (active P) src (residual (active P)) s ∂μ₁) ≤ 73244/100000 ∧
  (∫ s, fault (residual (active P)) slack s ∂μ₁) ≤ 1/10^7

theorem trace_of_moments {P : ℝ → ℝ} (c : Continuous P) (m : moments P) :
    PlaneWave.TraceClaim := by
  have h : MemLp (active P) 2 μ₁ := (cont_mem c).indicator measurableSet_Ioi
  have k := residual_mem h
  exact trace_of_score h m.1 slack_pos (Eventually.of_forall (slack_zero P))
    ((src_mem.add k).integrable_mul h) (k.add slack_mem).integrable_sq
    src_error (residual_error h m.1) m.2.1 m.2.2

end GlobalDual
