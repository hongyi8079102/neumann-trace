import PackCode
import GlobalRows

noncomputable section
namespace PlaneWave.Packed
set_option maxHeartbeats 2000000
inductive D (u : ℝ) : ℕ → ℕ → ℝ → Prop where
  | nil : D u 0 0 0
  | cons {n m : ℕ} {a : ℝ} (k : ℕ) : D u n m a → D u (k+base*n) (k+m) (k+u*a)
variable {u a b : ℝ} {p q m n : ℕ}

theorem D.num (u : ℝ) (k : ℕ) : D u k k k := by
  simpa using D.cons k (D.nil (u:=u))

theorem D.add (h : D u p m a) (g : D u q n b) : D u (p+q) (m+n) (a+b) := by
  induction h generalizing q n b with
  | nil => simpa using g
  | @cons l i v k d ih =>
    cases g with
    | nil => simpa using D.cons k d
    | @cons r j w t e =>
      convert D.cons (k+t) (ih e) using 1 <;> push_cast <;> ring

theorem D.scale (h : D u p m a) (r : ℕ) : D u (p*r) (m*r) (a*r) := by
  induction h with
  | nil => simpa using D.nil (u:=u)
  | cons k d ih => convert D.cons (k*r) ih using 1 <;> push_cast <;> ring

theorem D.mul (h : D u p m a) (g : D u q n b) : D u (p*q) (m*n) (a*b) := by
  induction h with
  | nil => simpa using D.nil (u:=u)
  | cons k d ih => convert (g.scale k).add (D.cons 0 ih) using 1 <;> push_cast <;> ring

theorem D.eq (h : D u p m a) (g : D u q n b) (hm : m < base) (hn : n < base)
    (he : p = q) : a = b := by
  have bp : 0 < base := by decide +kernel
  have z {r t : ℕ} {v : ℝ} (d : D u r t v) (hr : r = 0) : v = 0 := by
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
        have hh := congrArg (· % base) he
        simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show k < base by omega),
          Nat.mod_eq_of_lt (show l < base by omega)] using hh
      subst l
      rw [ih e (by omega) (by omega) (Nat.eq_of_mul_eq_mul_left bp (Nat.add_left_cancel he))]

def Holds (u : ℝ) (v : P) (a : ℝ) : Prop :=
  0 < v.d ∧ ∃ (i j : ℕ) (b c : ℝ), D u v.p i b ∧ D u v.n j c ∧ i+j ≤ v.m ∧ a*v.d = b-c

variable {v w : P}
theorem hc (u : ℝ) (k : ℕ) : Holds u (c k) k :=
  ⟨Nat.one_pos,k,0,k,0,.num _ _,.nil,le_rfl,by simp [c]⟩
theorem hf (u : ℝ) (k l : ℕ) (hl : 0 < l) : Holds u (frac k l) ((k:ℝ)/l) :=
  ⟨hl,k,0,k,0,.num _ _,.nil,le_rfl,by simp [frac,div_mul_cancel₀ _ (show (l:ℝ) ≠ 0 by positivity)]⟩
theorem hx (u : ℝ) : Holds u x u := by
  refine ⟨Nat.one_pos,1,0,u,0,?_,.nil,le_rfl,by simp [x]⟩
  simpa [x] using D.cons 0 (D.num u 1)

theorem Holds.negate (h : Holds u v a) : Holds u (neg v) (-a) := by
  obtain ⟨d,i,j,b,c,p,q,t,e⟩ := h
  exact ⟨d,j,i,c,b,q,p,by rw [add_comm];exact t,by simp only [neg,neg_mul,e];ring⟩

theorem Holds.add (h : Holds u v a) (g : Holds u w b) : Holds u (v +: w) (a+b) := by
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

theorem Holds.sub (h : Holds u v a) (g : Holds u w b) : Holds u (v -: w) (a-b) :=
  sub_eq_add_neg a b ▸ h.add g.negate

theorem Holds.mul (h : Holds u v a) (g : Holds u w b) : Holds u (v *: w) (a*b) := by
  obtain ⟨d,i,j,r,s,p,q,t,e⟩ := h
  obtain ⟨f,k,l,x,y,m,n,z,o⟩ := g
  refine ⟨Nat.mul_pos d f,_,_,_,_,(p.mul m).add (q.mul n),(q.mul m).add (p.mul n),?_,?_⟩
  · change _ ≤ v.m*w.m
    convert Nat.mul_le_mul t z using 1
    ring
  · simp only [times,Nat.cast_mul]
    linear_combination (b*w.d)*e + (r-s)*o

theorem Holds.pow (h : Holds u v a) (k : ℕ) : Holds u (power v k) (a^k) := by
  induction k with
  | zero => simpa [power] using hc u 1
  | succ k ih => rw [power,pow_succ]; exact ih.mul h

end PlaneWave.Packed
