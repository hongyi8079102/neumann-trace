import MomentsF
import Positive
noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 2500000
variable {d B : ℕ} {i : Input}

def rootValue (i : Input) : ℝ := i.top/i.bot
def ceilingValue (i : Input) : ℝ := (2^i.mag:ℕ)

theorem gap_ok (hd : 2 ≤ d) (hi : d ≤ 41) (hb : 0 < i.bot)
    (hs : capFactor (d-2) (capLength d) < 1) {f : F} {u h : ℝ} (e : Eval B u f h) :
    Eval B u (gap B d i.root i.ceiling f) (polyGap d (rootValue i) (ceilingValue i) h) := by
  haveI : NeZero d := ⟨by omega⟩
  have m := inverse (mass_ok hd hi B B) (lower_positive hd hi) u
  have w := inverse (wall_ok B B (d-2)) (wallis_floor _).1 u
  have l := line_ok hd hi e
  have z := (((l true).mul (cap_ok e d)).add (l false)).add
    (((hc u (2^i.mag)).mul (loss_ok B u hs)).fix)
  have t := ((hf u i.top i.bot hb).mul (m.pow 2)).fix
  convert (floor_ok hd hi (y_ok e d)).sub (t.mul (((sine_ok e (d-1)).mul w.fix).mul z)) using 1
  simp only [polyGap,polyNumerator,rootValue,ceilingValue,div_eq_mul_inv,inv_pow]

theorem at_ok (hd : 2 ≤ d) (hi : d ≤ 41) (hb : 0 < i.bot)
    (hs : capFactor (d-2) (capLength d) < 1)
    {f : F} {u h : ℝ} (hu : 0 ≤ u) (e : Eval i.radix u f h) (t : checkAt i d f = true) :
    lensLine d h true ≤ ceilingValue i ∧ 0 < polyGap d (rootValue i) (ceilingValue i) h := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp t
  have l := (hc u (2^i.mag)).fix.sub (line_ok hd hi e true)
  exact ⟨(sub_pos.mp (eval_pos hu l i.depth p)).le,eval_pos hu (gap_ok hd hi hb hs e) i.depth q⟩

theorem sound (hd : 2 ≤ d) (hi : d ≤ 41) (t : check d i = true) : finiteAlgebra d := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨hb,hr⟩,hs⟩,ep⟩,main⟩ := t
  have s := small_sound (tail_ok i.radix i.radix d) hs
  have r := below_sound (radius_ok hd hi i.radix i.radix) ((hf _ i.top i.bot hb).pow 2) hr
  refine ⟨rootValue i,ceilingValue i,by unfold rootValue;positivity,r,
    by unfold ceilingValue;positivity,s,?_⟩
  intro h lo ht
  rcases ht.eq_or_lt with eq|lt
  · subst h
    exact at_ok hd hi hb s le_rfl (one i.radix 0).fix ep
  have p := sub_pos.mpr lt
  have q : 0 ≤ h/(1-h) := by positivity
  have e := coord_ok i.radix q
  rw [show h/(1-h)/(1+h/(1-h)) = h by field_simp] at e
  exact at_ok hd hi hb s q e main

end PlaneWave.Projective
