import RadialBall

noncomputable section
namespace PlaneWave
open Real MeasureTheory Metric
set_option maxHeartbeats 2100000
variable {d : ℕ} [NeZero d]

def unitMoment (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => d * (j+1:ℝ) / (d + 2*(j+1:ℝ)) * unitMoment d j

def levelPower (d j : ℕ) (t : ℝ) := t^(d-1) * (d/2*(1-t^2))^j

theorem level_recurrence (d : ℕ) [NeZero d] (j : ℕ) :
    (d + 2*(j+1:ℝ)) * (∫ t in (0:ℝ)..1, levelPower d (j+1) t) =
      d*(j+1:ℝ) * (∫ t in (0:ℝ)..1, levelPower d j t) := by
  let F := fun t : ℝ => t^d * (d/2*(1-t^2))^(j+1)
  have r (t : ℝ) : HasDerivAt F ((d + 2*(j+1:ℝ))*levelPower d (j+1) t -
      d*(j+1:ℝ)*levelPower d j t) t := by
    have h := hasDerivAt_id' t
    have k := (((h.fun_pow 2).const_sub 1).const_mul ((d:ℝ)/2)).fun_pow (j+1)
    convert (h.fun_pow d).fun_mul k using 1
    unfold levelPower
    have e : t^d = t^(d-1)*t := by rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))]
    rw [e]
    push_cast
    simp only [pow_succ _ j]
    ring
  have i (k : ℕ) : IntervalIntegrable (levelPower d k) volume 0 1 :=
    (show Continuous (levelPower d k) by unfold levelPower; fun_prop).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => r t) (((i (j+1)).const_mul _).sub ((i j).const_mul _))
  rw [intervalIntegral.integral_sub ((i (j+1)).const_mul _) ((i j).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  simpa [F,zero_pow (NeZero.ne d),sub_eq_zero] using h

theorem ball_moment (d : ℕ) [NeZero d] (j : ℕ) :
    (∫ x in ball (0:E d) 1, (level x)^j) = ballVol d * unitMoment d j := by
  have a (n : ℕ) : (∫ x in ball (0:E d) 1, (level x)^n) =
      d * ballVol d * ∫ t in (0:ℝ)..1, levelPower d n t :=
    radial_ball d (fun t => (d/2*(1-t^2))^n) zero_le_one
  induction j with
  | zero => simp [unitMoment,ballVol]
  | succ j ih =>
    rw [a] at ih ⊢
    rw [unitMoment]
    have l := level_recurrence d j
    have e := (eq_div_iff (show (d:ℝ)+2*(j+1) ≠ 0 by positivity)).mpr ((mul_comm _ _).trans l)
    rw [e,mul_left_comm (ballVol d) _ (unitMoment d j),← ih]
    ring
end PlaneWave
