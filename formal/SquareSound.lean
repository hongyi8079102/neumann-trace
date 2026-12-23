import Widen
noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 3000000

theorem valid_ok {B : ℕ} {u a : ℝ} {v : P} {p : Pivot} {w : Witness}
    (hu : 0 ≤ u) (h : Holds B u v a) (k : ℕ) (e : valid B k p v w = true) : 0 < a := by
  simp only [valid,decide_eq_true_eq] at e
  obtain ⟨hr,hd,ha,hz,bound,eq⟩ := e
  obtain ⟨d,i,j,x,y,l,r,t,f⟩ := h
  obtain ⟨s,lo,g⟩ := weight_ok hu B k (w.z/B)
  let z := ((w.z%B:ℕ):ℝ)+u*s
  have Z : D B u w.z (weight B k (w.z/B) + w.z%B) z := by
    rw [Nat.add_comm (weight _ _ _)]
    simpa only [Nat.mod_add_div,z] using
      D.cons (w.z%B) g
  have x0 : D B u B 1 u := by simpa using D.cons 0 (D.num (B:=B) u 1)
  have cross := ((D.num u (2*p.q*p.r)).mul x0).mul Z
  have sq := ((((D.num u p.q).mul x0).pow 2).add ((D.num u p.r).pow 2)).mul Z
  have rest := ((D.num u w.a).add (x0.mul (D.num u w.b))).mul (x0.pow p.j)
  have A := (l.scale w.scale).add cross
  have C := ((r.scale w.scale).add sq).add rest
  have E := A.eq C (by
    simp only [mul_one]
    apply lt_of_le_of_lt _ bound
    have L : 2*p.q*p.r ≤ (p.q+p.r)^2 := by nlinarith
    apply le_trans _ (Nat.le_add_right _ _)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) t))
      (Nat.mul_le_mul_right _ L)) (by
    simp only [one_mul,one_pow,mul_one]
    apply lt_of_le_of_lt _ bound
    gcongr
    · exact le_trans (Nat.le_add_left _ _) t
    · nlinarith) eq
  push_cast at E
  have H : a*v.d*w.scale = (p.q*u-p.r)^2*z + (w.a+u*w.b)*u^p.j := by
    rw [f]
    linear_combination E
  have zz : 0 < z := by unfold z;positivity
  have pp : 0 < (p.q*u-p.r)^2*z + (w.a+u*w.b)*u^p.j := by
    rcases hu.eq_or_lt with e|h
    · subst u
      simp only [mul_zero,zero_sub,neg_sq]
      positivity
    · positivity
  exact pos_of_mul_pos_left (pos_of_mul_pos_left (H.symm ▸ pp : 0 < a*v.d*w.scale)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem square_sound {d bits : ℕ} {i : Input} {p : Pivot}
    (hd : 2 ≤ d) (hi : d ≤ 41) (t : squareCheck d bits i p = true) : finiteAlgebra d := by
  simp only [squareCheck,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨hb,hr⟩,hs⟩,ep⟩,b⟩,main⟩ := t
  have s := small_sound (tail_ok i.radix i.radix d) hs
  have r := below_sound (radius_ok hd hi i.radix i.radix) ((hf _ i.top i.bot hb).pow 2) hr
  refine ⟨rootValue i,ceilingValue i,by unfold rootValue;positivity,r,
    by unfold ceilingValue;positivity,s,?_⟩
  intro h lo ht
  rcases ht.eq_or_lt with eq|lt
  · subst h
    exact at_ok hd hi hb s le_rfl (one i.radix 0).fix ep
  have pos := sub_pos.mpr lt
  have q : 0 ≤ h/(1-h) := by positivity
  let S := Nat.shiftLeft 1 bits
  have l := (hc _ (2^i.mag)).fix.sub (line_ok hd hi (coord_ok S q) true)
  have z := wide_ok (B:=i.radix) (S:=S) hd hi hb s q
  have E : h/(1-h)/(1+h/(1-h)) = h := by field_simp
  rw [E] at l z
  exact ⟨(sub_pos.mp (eval_pos q l 9 b)).le,
    pos_of_mul_pos_right (valid_ok q z i.depth main) (by positivity)⟩

end PlaneWave.Projective
