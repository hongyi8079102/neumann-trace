import Radix
noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 2500000
variable {B d : ℕ} {u a : ℝ} {v : P}

theorem one (B : ℕ) (u : ℝ) : Holds B u (c 1) 1 := by simpa using hc (B:=B) u 1
theorem zero (B : ℕ) (u : ℝ) : Holds B u (c 0) 0 := by simpa using hc (B:=B) u 0
theorem two (B : ℕ) (u : ℝ) : Holds B u (c 2) 2 := by simpa using hc (B:=B) u 2
theorem divide (h : Holds B u v a) (n : ℕ) (hn : 0 < n) :
    Holds B u (v *: frac 1 n) (a/n) := by
  simpa [div_eq_mul_inv] using h.mul (hf u 1 n hn)

variable (hd : 2 ≤ d) (hi : d ≤ 41)
include hd hi in
theorem off_ok (B : ℕ) (u : ℝ) : Holds B u (off d) (offset d) := by
  have p : 0 < d := by omega
  unfold off offset
  rw [if_pos hi]
  split
  · convert hf u (276*d+190) (1000*d) (by positivity) using 1
    push_cast
    norm_num
    field_simp
    ring
  · convert hf u (27515*d+19600) (100000*d) (by positivity) using 1
    push_cast
    norm_num
    field_simp
    ring

include hd in
theorem dec_ok (B : ℕ) (u : ℝ) : Holds B u (dec d) (decay d) := by
  have p : 0 < d := by omega
  unfold dec decay
  split
  · convert hf u (782*d+520) (1000*d) (by positivity) using 1
    push_cast
    norm_num
    field_simp
    ring
  · convert hf u (7814*d+5620) (10000*d) (by positivity) using 1
    push_cast
    norm_num
    field_simp
    ring

include hd hi in
theorem ta_ok (B : ℕ) (u : ℝ) : Holds B u (ta d) (tau d) := by
  have p : 0 < d := by omega
  unfold ta tau
  rw [if_pos hi]
  split
  · convert hf u (45*d+72) (400*d) (by positivity) using 1
    push_cast
    norm_num
    field_simp
    ring
  · simpa using hf (B:=B) u 109 1000 (by decide)

include hi in
theorem mi_ok (B : ℕ) (u : ℝ) : Holds B u (mi d) (mix d) := by
  unfold mi mix
  rw [if_pos hi]
  split
  · simpa using hf (B:=B) u 99 500 (by decide)
  · simpa using hf (B:=B) u 11 50 (by decide)

include hi in
theorem be_ok (B : ℕ) (u : ℝ) : Holds B u (be d) (beta d) := by
  unfold be beta
  rw [if_pos hi]
  split
  · simpa using hf (B:=B) u 1 2 (by decide)
  · simpa using hf (B:=B) u 251 500 (by decide)

include hi in
theorem de_ok (B : ℕ) (u : ℝ) : Holds B u (de d) (delta d) := by
  unfold de delta
  rw [if_pos hi]
  split
  · simpa using hf (B:=B) u 223 2000 (by decide)
  · simpa using hf (B:=B) u 29 250 (by decide)

theorem fac_eq (j : ℕ) : fac j = j.factorial := by
  induction j with
  | zero => rfl
  | succ k ih => rw [fac,ih,Nat.factorial_succ,mul_comm]

theorem coeff_ok (h : Holds B u v a) (j : ℕ) : Holds B u (coeff v j) (coeffExp a j) := by
  rw [coeff,fac_eq]
  exact divide (h.negate.pow j) _ (Nat.factorial_pos _)

include hd in
theorem unit_ok (B : ℕ) (u : ℝ) (j : ℕ) : Holds B u (unitM d j) (unitMoment d j) := by
  induction j with
  | zero => exact one _ _
  | succ j ih =>
    rw [unitM,unitMoment]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      (hf u (d*(j+1)) (d+2*(j+1)) (by omega)).mul ih

include hd hi in
theorem mass_ok (B : ℕ) (u : ℝ) : Holds B u (mass d) (lowerSum d (d+35)) := by
  apply sumP_ok
  intro j
  exact (coeff_ok (dec_ok hd B u) j).mul (((off_ok hd hi B u).mul
    (unit_ok hd B u j)).add (unit_ok hd B u (j+1)))

theorem wall_ok (B : ℕ) (u : ℝ) (n : ℕ) : Holds B u (wall n) (wallisFloor n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [wall,wallisFloor]
    convert hf u 31415926 20000000 (by decide) using 1
    norm_num
  | one => exact one _ _
  | more j ih _ =>
    rw [wall,wallisFloor]
    convert (hf u (j+1) (j+2) (by omega)).mul ih using 1
    push_cast
    ring

theorem factor_ok (B : ℕ) (u : ℝ) (n j : ℕ) : Holds B u (factor n j) (capFactor n j) := by
  induction j with
  | zero => exact one _ _
  | succ j ih =>
    rw [factor,capFactor]
    convert ih.mul (hf u (n+1+j) (n+1+2*j) (by omega)) using 1
    push_cast
    ring

theorem tip_ok (B : ℕ) (u : ℝ) (n j : ℕ) :
    Holds B u (tip n j) (capFactor n j/(n+1+2*j:ℝ)) := by
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    divide (factor_ok B u n j) (n+1+2*j) (by omega)

theorem tail_ok (B : ℕ) (u : ℝ) (d : ℕ) :
    Holds B u (tailF d) (capFactor (d-2) (capLength d)) :=
  factor_ok B u _ _

theorem loss_ok (B : ℕ) (u : ℝ) (hs : capFactor (d-2) (capLength d) < 1) :
    Holds B u (loss d) (capLoss d) := by
  have h : Holds B u (totalP (tip (d-2)) (length d)) (capPoly (d-2) (capLength d) 0) := by
    simp only [capPoly,sub_zero,one_pow,mul_one]
    exact sumP_ok (tip_ok B u _) _
  rw [capLoss,div_eq_mul_inv]
  exact (h.mul (tail_ok B u d)).mul (inverse ((one B B).sub (tail_ok B B d)) (sub_pos.mpr hs) u)

include hd hi in
theorem radius_ok (B : ℕ) (u : ℝ) : Holds B u (radiusSq d) ((1+2*offset d/d)^d) := by
  have h := (hf (B:=B) u 2 d (by omega)).mul (off_ok hd hi B u)
  convert ((one B u).add h).pow d using 1
  push_cast
  ring

end PlaneWave.Projective
