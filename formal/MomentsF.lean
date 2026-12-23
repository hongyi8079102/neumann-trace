import Constants
noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 3000000
variable {B d : ℕ} {u h : ℝ} {f : F}

theorem y_ok (e : Eval B u f h) (d : ℕ) : Eval B u (yF d f) (d*h^2) :=
  (hc u d).fix.mul (e.pow 2)

theorem divF {z : F} {a : ℝ} (e : Eval B u z a) (n : ℕ) (hn : 0 < n) :
    Eval B u (mulF z (fixed (frac 1 n))) (a/n) := by
  simpa only [Nat.cast_one,div_eq_mul_inv,one_mul] using e.mul (hf u 1 n hn).fix

theorem edge_ok (hd : 2 ≤ d) (e : Eval B u f h) (a : Bool) (j : ℕ) :
    Eval B u (edge B d f a j) (capLine d h a j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    cases a
    · exact (zero B u).fix
    · exact (one B u).fix
  | one =>
    cases a
    · rw [edge,capLine,if_neg (by decide),if_neg (by decide)]
      convert (hf u d (d-1) (by omega)).fix.mul e using 1
      ring
    · simpa only [edge,capLine,if_true,zero_sub] using (zero B u).fix.sub (y_ok e d)
  | more j i l =>
    rw [edge,capLine]
    have p := (hc u (j+1)).fix.mul ((hc u d).fix.sub (y_ok e d))
    have q := (hc u (d-1+2*(j+1))).fix.mul l
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      divF ((y_ok e d).mul ((p.mul i).sub q)) (d-1+(j+1)) (by omega)

theorem vol_ok (hd : 2 ≤ d) (e : Eval B u f h) (a : Bool) (j : ℕ) :
    Eval B u (vol B d f a j) (volLine d h a j) := by
  have b := (hc u d).fix.sub (y_ok e d)
  have g := edge_ok hd e a
  induction j with
  | zero => exact divF ((b.mul (g 0)).sub (g 1)) d (by omega)
  | succ j ih =>
    rw [vol,volLine]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      divF ((b.mul ((g (j+1)).add ((hc u (j+1)).fix.mul ih))).sub
        (g (j+1+1))) (d+2*(j+1)) (by omega)

theorem line_ok (hd : 2 ≤ d) (hi : d ≤ 41) (e : Eval B u f h) (a : Bool) :
    Eval B u (line B d f a) (lensLine d h a) := by
  have g := vol_ok hd e a
  have t := (off_ok hd hi B u).fix.add (y_ok e d)
  apply sumF_ok
  intro j
  exact (coeff_ok ((two B u).mul (dec_ok hd B u)) j).fix.mul
    ((((t.pow 2).mul (g j)).add (((two B u).fix.mul t).mul (g (j+1)))).add (g (j+2)))

theorem cap_ok (e : Eval B u f h) (d : ℕ) :
    Eval B u (capF B d f) (capPoly (d-2) (capLength d) h) := by
  apply sumF_ok
  intro j
  exact (tip_ok B u _ _).fix.mul (((one B u).fix.sub e).pow j)

theorem rt_ok (e : Eval B u f h) (n : ℕ) : Eval B u (rt B f n) (sqrtTop h n) := by
  induction n with
  | zero => exact (one B u).fix
  | succ j ih =>
    rw [rt,sqrtTop]
    simpa only [Nat.cast_ofNat] using ih.add (divF ((((one B u).fix.sub (e.pow 2))).sub
      (ih.pow 2)) 2 (by decide))

theorem sine_ok (e : Eval B u f h) (m : ℕ) : Eval B u (sine B m f) (sinTop m h) := by
  unfold sine sinTop
  apply Eval.mul (((one B u).fix.sub (e.pow 2)).pow _)
  split
  · exact (one B u).fix
  · exact rt_ok e 6

theorem trunc_ok (n : ℕ) (e : Eval B u f h) : Eval B u (trunc B n f) (truncExp n h) := by
  apply sumF_ok
  intro j
  simpa only [fac_eq,zero_sub] using divF (((zero B u).fix.sub e).pow j)
    (fac j) (by rw [fac_eq];exact Nat.factorial_pos _)

theorem floor_ok (hd : 2 ≤ d) (hi : d ≤ 41) (e : Eval B u f h) :
    Eval B u (floorF B d f) (finiteFloor d h) := by
  have t := ta_ok hd hi B u
  have b := (be_ok hi B u).fix
  have z := (t.add (de_ok hi B u)).fix.mul e
  have four : Holds B u (c 4) 4 := by simpa using hc (B:=B) u 4
  have r : Holds B u (frac 5000 3617) (5000/3617) := by simpa using hf (B:=B) u 5000 3617 (by decide)
  have w : Holds B u (frac 16 9) (16/9) := by simpa using hf (B:=B) u 16 9 (by decide)
  have p : Holds B u (frac 8 9) (8/9) := by simpa using hf (B:=B) u 8 9 (by decide)
  have l := ((one B u).sub (mi_ok hi B u)).fix.mul
    (((two B u).fix.mul (trunc_ok 75 (t.fix.mul e))).sub (trunc_ok 88 ((four.fix.mul t.fix).mul e)))
  have m := ((one B u).fix.add ((w.fix.mul b).mul e)).mul (trunc_ok 75 z)
  have n := ((p.fix.mul (b.pow 2)).mul (e.pow 2)).mul (trunc_ok 76 z)
  convert r.fix.mul (l.add ((mi_ok hi B u).fix.mul (m.sub n))) using 1
  unfold finiteFloor
  ring

end PlaneWave.Projective
