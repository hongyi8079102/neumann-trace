import Projective
import FiniteAnalytic

noncomputable section
namespace PlaneWave.Projective
open Packed
set_option maxHeartbeats 2000000
inductive D (B : ℕ) (u : ℝ) : ℕ → ℕ → ℝ → Prop where
  | nil : D B u 0 0 0
  | cons {n m : ℕ} {a : ℝ} (k : ℕ) : D B u n m a → D B u (k+B*n) (k+m) (k+u*a)
variable {B : ℕ} {u a b : ℝ} {p q m n : ℕ}

theorem D.num (u : ℝ) (k : ℕ) : D B u k k k := by
  simpa using D.cons k (D.nil (B:=B) (u:=u))

theorem D.add (h : D B u p m a) (g : D B u q n b) : D B u (p+q) (m+n) (a+b) := by
  induction h generalizing q n b with
  | nil => simpa using g
  | @cons l i v k d ih =>
    cases g with
    | nil => simpa using D.cons k d
    | @cons r j w t e =>
      convert D.cons (k+t) (ih e) using 1 <;> push_cast <;> ring

theorem D.scale (h : D B u p m a) (r : ℕ) : D B u (p*r) (m*r) (a*r) := by
  induction h with
  | nil => simpa using D.nil (B:=B) (u:=u)
  | cons k d ih => convert D.cons (k*r) ih using 1 <;> push_cast <;> ring

theorem D.mul (h : D B u p m a) (g : D B u q n b) : D B u (p*q) (m*n) (a*b) := by
  induction h with
  | nil => simpa using D.nil (B:=B) (u:=u)
  | cons k d ih => convert (g.scale k).add (D.cons 0 ih) using 1 <;> push_cast <;> ring

theorem D.eq (h : D B u p m a) (g : D B u q n b) (hm : m < B) (hn : n < B)
    (he : p = q) : a = b := by
  have bp : 0 < B := Nat.zero_lt_of_lt hm
  have z {r t : ℕ} {v : ℝ} (d : D B u r t v) (hr : r = 0) : v = 0 := by
    induction d with
    | nil => rfl
    | cons k _ ih =>
      obtain ⟨a,b⟩ := Nat.add_eq_zero_iff.mp hr
      simp [a,ih ((Nat.mul_eq_zero.mp b).resolve_left bp.ne')]
  induction h generalizing q n b with
  | nil => exact (z g he.symm).symm
  | @cons r t v k d ih =>
    cases g with
    | nil => exact z (.cons k d) he
    | @cons s i w l e =>
      have kl : k = l := by
        have hh := congrArg (· % B) he
        simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show k < B by omega),
          Nat.mod_eq_of_lt (show l < B by omega)] using hh
      subst l
      rw [ih e (by omega) (by omega) (Nat.eq_of_mul_eq_mul_left bp (Nat.add_left_cancel he))]

def Holds (B : ℕ) (u : ℝ) (v : P) (a : ℝ) : Prop :=
  0 < v.d ∧ ∃ (i j : ℕ) (b c : ℝ), D B u v.p i b ∧ D B u v.n j c ∧ i+j ≤ v.m ∧ a*v.d = b-c

variable {v w : P}
theorem hc (u : ℝ) (k : ℕ) : Holds B u (c k) k :=
  ⟨Nat.one_pos,k,0,k,0,.num _ _,.nil,le_rfl,by simp [c]⟩
theorem hf (u : ℝ) (k l : ℕ) (hl : 0 < l) : Holds B u (frac k l) ((k:ℝ)/l) :=
  ⟨hl,k,0,k,0,.num _ _,.nil,le_rfl,by simp [frac,div_mul_cancel₀ _ (show (l:ℝ) ≠ 0 by positivity)]⟩
theorem Holds.negate (h : Holds B u v a) : Holds B u (neg v) (-a) := by
  obtain ⟨d,i,j,b,c,p,q,t,e⟩ := h
  exact ⟨d,j,i,c,b,q,p,by rw [add_comm];exact t,by simp only [neg,neg_mul,e];ring⟩

theorem Holds.add (h : Holds B u v a) (g : Holds B u w b) : Holds B u (v +: w) (a+b) := by
  obtain ⟨d,i,j,r,s,p,q,t,e⟩ := h
  obtain ⟨f,k,l,x,y,m,n,z,o⟩ := g
  let A := w.d / v.d.gcd w.d
  let B := v.d / v.d.gcd w.d
  have ha : 0 < A := Nat.div_pos (Nat.le_of_dvd f (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_left _ d)
  have eq : v.d * A = w.d * B := by
    unfold A B
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _),
      Nat.mul_comm v.d]
  refine ⟨Nat.mul_pos d ha,_,_,_,_,(p.scale A).add (m.scale B),(q.scale A).add (n.scale B),?_,?_⟩
  · change _ ≤ v.m*A+w.m*B
    convert Nat.add_le_add (Nat.mul_le_mul_right A t) (Nat.mul_le_mul_right B z) using 1
    ring
  · change (a+b)*((v.d*A:ℕ):ℝ) = _
    rw [add_mul, show b*((v.d*A:ℕ):ℝ) = b*((w.d*B:ℕ):ℝ) by rw [eq]]
    push_cast
    linear_combination (A:ℝ)*e + (B:ℝ)*o

theorem Holds.sub (h : Holds B u v a) (g : Holds B u w b) : Holds B u (v -: w) (a-b) :=
  sub_eq_add_neg a b ▸ h.add g.negate

theorem Holds.mul (h : Holds B u v a) (g : Holds B u w b) : Holds B u (v *: w) (a*b) := by
  obtain ⟨d,i,j,r,s,p,q,t,e⟩ := h
  obtain ⟨f,k,l,x,y,m,n,z,o⟩ := g
  refine ⟨Nat.mul_pos d f,_,_,_,_,(p.mul m).add (q.mul n),(q.mul m).add (p.mul n),?_,?_⟩
  · change _ ≤ v.m*w.m
    convert Nat.mul_le_mul t z using 1
    ring
  · simp only [times,Nat.cast_mul]
    linear_combination (b*w.d)*e + (r-s)*o

theorem Holds.pow (h : Holds B u v a) (k : ℕ) : Holds B u (Packed.power v k) (a^k) := by
  induction k with
  | zero => simpa [Packed.power] using hc u 1
  | succ k ih => rw [Packed.power,pow_succ]; exact ih.mul h


theorem D.at_base (h : D B B p m a) : a = p := by
  induction h with
  | nil => simp
  | cons k d ih => simp [ih]

theorem Holds.at_base (h : Holds B B v a) : a*v.d = (v.p:ℝ)-v.n := by
  obtain ⟨_,_,_,_,_,l,r,_,e⟩ := h
  rw [e,l.at_base,r.at_base]

theorem inverse (h : Holds B B v a) (ha : 0 < a) (u : ℝ) : Holds B u (invP v) (a⁻¹) := by
  have d := h.1
  have e := h.at_base
  have lt : v.n < v.p := by
    exact_mod_cast (sub_pos.mp (e ▸ (show 0 < a*v.d by positivity) : 0 < (v.p:ℝ)-v.n))
  convert hf (B:=B) u v.d (v.p-v.n) (Nat.sub_pos_of_lt lt) using 1
  rw [Nat.cast_sub lt.le,← e]
  field_simp

theorem below_sound (h : Holds B B v a) (g : Holds B B w b) (e : below v w = true) : a ≤ b := by
  have d := h.1
  have f := g.1
  have l : (v.p:ℝ)*w.d + w.n*v.d ≤ (w.p:ℝ)*v.d + v.n*w.d := by
    exact_mod_cast of_decide_eq_true e
  apply le_of_mul_le_mul_right _ (show 0 < (v.d:ℝ)*w.d by positivity)
  linear_combination l + (w.d:ℝ)*h.at_base - (v.d:ℝ)*g.at_base

theorem small_sound (h : Holds B B v a) (e : small v = true) : a < 1 := by
  have d := h.1
  have l : (v.p:ℝ) < v.d + (v.n:ℝ) := by exact_mod_cast of_decide_eq_true e
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (v.d:ℝ) by positivity)
  linarith [h.at_base]

theorem D.pow (h : D B u p m a) (k : ℕ) : D B u (p^k) (m^k) (a^k) := by
  induction k with
  | zero => simpa using D.num (B:=B) u 1
  | succ k ih => simp only [pow_succ]; exact ih.mul h

def Eval (B : ℕ) (u : ℝ) (f : F) (a : ℝ) := Holds B u f.v ((1+u)^f.k*a)
variable {f g : F}
theorem lift_ok (B n : ℕ) (u : ℝ) : Holds B u (liftBy B n) ((1+u)^n) := by
  have t : D B u (1+B) 2 (1+u) := by simpa using D.cons 1 (D.num (B:=B) u 1)
  exact ⟨Nat.one_pos,_,_,_,_,t.pow n,.nil,le_rfl,by simp [liftBy]⟩

theorem coord_ok (B : ℕ) {u : ℝ} (hu : 0 ≤ u) : Eval B u (coord B) (u/(1+u)) := by
  have e : D B u B 1 u := by simpa using D.cons 0 (D.num (B:=B) u 1)
  refine ⟨Nat.one_pos,_,_,_,_,e,.nil,le_rfl,?_⟩
  simp [coord,mul_div_cancel₀ _ (show 1+u ≠ 0 by positivity)]

theorem Holds.fix (h : Holds B u v a) : Eval B u (fixed v) a := by simpa [Eval,fixed]
theorem Eval.add (h : Eval B u f a) (i : Eval B u g b) : Eval B u (addF B f g) (a+b) := by
  unfold Eval at *
  let k := max f.k g.k
  convert (h.mul (lift_ok B (k-f.k) u)).add (i.mul (lift_ok B (k-g.k) u)) using 1
  change (1+u)^k*(a+b) = _
  rw [mul_add,mul_right_comm _ a,mul_right_comm _ b,← pow_add,← pow_add,
    Nat.add_sub_of_le (le_max_left _ _), Nat.add_sub_of_le (le_max_right _ _)]

theorem Eval.sub (h : Eval B u f a) (i : Eval B u g b) : Eval B u (subF B f g) (a-b) := by
  rw [sub_eq_add_neg]
  apply h.add
  unfold Eval at *
  simpa only [mul_neg] using i.negate

theorem Eval.mul (h : Eval B u f a) (i : Eval B u g b) : Eval B u (mulF f g) (a*b) := by
  unfold Eval at *
  convert h.mul i using 1
  simp only [mulF,pow_add]
  ring

theorem Eval.pow (h : Eval B u f a) (n : ℕ) : Eval B u (powF f n) (a^n) := by
  unfold Eval at *
  simpa only [powF,pow_mul,mul_pow] using h.pow n

theorem sumF_ok {z : ℕ → F} {t : ℕ → ℝ} (h : ∀ i, Eval B u (z i) (t i)) (n : ℕ) :
    Eval B u (totalF B z n) (∑ i ∈ Finset.range n, t i) := by
  induction n with
  | zero => simpa [totalF] using (hc (B:=B) u 0).fix
  | succ k ih => rw [totalF,Finset.sum_range_succ]; exact ih.add (h _)

theorem sumP_ok {z : ℕ → P} {t : ℕ → ℝ} (h : ∀ i, Holds B u (z i) (t i)) (n : ℕ) :
    Holds B u (totalP z n) (∑ i ∈ Finset.range n, t i) := by
  induction n with
  | zero => simpa [totalP] using hc (B:=B) u 0
  | succ k ih => rw [totalP,Finset.sum_range_succ]; exact ih.add (h _)

end PlaneWave.Projective
