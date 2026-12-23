import ArcVolume

/- Scalar formulas in the order used by the finite interval checker.
No set integrals occur in boundaryValue or momentValue. -/
noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 3200000

def boundaryValue (d : ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => sineCap (√(y/d)) (d-2) / sineCap 0 (d-2)
  | 1 => √(d:ℝ) / (((d-1:ℕ):ℝ)*sineCap 0 (d-2)) * √y * (√(1-y/d))^(d-1) -
      y*boundaryValue d y 0
  | j+2 => y*((j+1:ℝ)*(d-y)*boundaryValue d y j -
      (((d-1:ℕ):ℝ)+2*(j+1:ℝ))*boundaryValue d y (j+1))/(((d-1:ℕ):ℝ)+(j+1:ℝ))

def momentValue (d : ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => ((d-y)*boundaryValue d y 0 - boundaryValue d y 1)/d
  | j+1 => ((d-y)*(boundaryValue d y (j+1)+(j+1:ℝ)*momentValue d y j) -
      boundaryValue d y (j+2))/(d+2*(j+1:ℝ))

variable {m : ℕ} [NeZero m] {y : ℝ}

theorem boundary_formula (hy : 0 ≤ y) (hi : y ≤ ((m+1:ℕ):ℝ)) (j : ℕ) :
    boundaryValue (m+1) y j =
      rawV m (m+1:ℕ) (√(y/(m+1:ℕ))) j / sineCap 0 (m-1) := by
  let d : ℝ := (m+1:ℕ)
  let h := √(y/d)
  have dp : 0 < d := dim_pos (m+1)
  have lo : 0 ≤ h := sqrt_nonneg _
  have sh : h^2 = y/d := sq_sqrt (by positivity)
  have hi' : h ≤ 1 := by
    have p : y/d ≤ 1 := (div_le_one dp).mpr hi
    nlinarith
  have e : d*h^2 = y := by rw [sh,mul_div_cancel₀ _ dp.ne']
  have u : d*h = √d*√y := by
    unfold h
    rw [sqrt_div hy]
    field_simp
    linear_combination -√y * sq_sqrt dp.le
  change _ = rawV m d h j / _
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [boundaryValue, arc_edge_zero m d lo hi']
    rfl
  | one =>
    rw [boundaryValue,arc_edge_first d lo hi',u,e,sin_arccos,sh,Nat.add_sub_cancel]
    rw [boundaryValue,arc_edge_zero m d lo hi']
    change √d / ((m:ℝ)*sineCap 0 (m-1)) * √y * (√(1-y/d))^m -
      y*(sineCap h (m-1)/sineCap 0 (m-1)) = _
    ring
  | more j ih ih' =>
    rw [boundaryValue,arc_edge_step d lo hi' j,e,Nat.add_sub_cancel,ih,ih']
    change y*((j+1:ℝ)*(d-y)*(rawV m d h j / sineCap 0 (m-1)) -
      (m+2*(j+1:ℝ))*(rawV m d h (j+1)/sineCap 0 (m-1)))/(m+(j+1:ℝ)) = _
    ring

theorem cap_recurrence (hy : 0 ≤ y) (hi : y ≤ ((m+1:ℕ):ℝ)) (j : ℕ) :
    capMoment (m+1) y j = momentValue (m+1) y j := by
  let d : ℝ := (m+1:ℕ)
  let h := √(y/d)
  have dp : 0 < d := dim_pos (m+1)
  have lo : 0 ≤ h := sqrt_nonneg _
  have sh : h^2 = y/d := sq_sqrt (by positivity)
  have hi' : h ≤ 1 := by
    have p : y/d ≤ 1 := (div_le_one dp).mpr hi
    nlinarith
  have e : d*h^2 = y := by rw [sh,mul_div_cancel₀ _ dp.ne']
  have k := cap_as_arc (m:=m) (d:=d) rfl lo hi' j
  rw [e] at k
  rw [k]
  clear k
  have b (n : ℕ) : boundaryValue (m+1) y n = rawV m d h n / sineCap 0 (m-1) :=
    boundary_formula hy hi n
  have v (n : ℕ) := arc_balance (m:=m) (d:=d) (by simp [d]) lo hi' n
  induction j with
  | zero =>
    have q := v 0
    rw [e] at q
    simp only [Nat.cast_zero,mul_zero,add_zero,zero_mul] at q
    rw [momentValue,b,b]
    change _ = ((d-y)*_ - _)/d
    rw [eq_div_iff dp.ne',div_mul_eq_mul_div,mul_comm _ d,q]
    ring
  | succ j ih =>
    have q := v (j+1)
    rw [e,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at q
    rw [momentValue,b,b,← ih]
    change _ = ((d-y)*_ - _)/(d+2*(j+1:ℝ))
    rw [eq_div_iff (by positivity),div_mul_eq_mul_div,mul_comm _ (d+2*(j+1:ℝ)),q]
    ring

theorem cap_moment_value {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hy : 0 ≤ y) (hi : y ≤ d) (j : ℕ) :
    capMoment d y j = momentValue d y j := by
  obtain _|m := d
  · omega
  haveI : NeZero m := ⟨by omega⟩
  exact cap_recurrence hy hi j
end PlaneWave
