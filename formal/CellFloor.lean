import OpenSet

noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 1500000

def bump (b t : ℝ) := 1+16*b*t/9-8*b^2*t^2/9
def floorH (d : ℕ) (l r : ℝ) :=
  let q := min (bump (beta d) l) (bump (beta d) r)
  (1-mix d)*(2-exp (-3*tau d*l)) +
    mix d * min (q*exp (-delta d*l)) (q*exp (-delta d*r))

theorem bump_min (b : ℝ) {l r x : ℝ} (a : l ≤ x) (c : x ≤ r) :
    min (bump b l) (bump b r) ≤ bump b x := by
  rcases le_total (b^2*(l+x)) (2*b) with h|h
  · refine (min_le_left _ _).trans ?_
    unfold bump
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr a)]
  · refine (min_le_right _ _).trans ?_
    unfold bump
    have j := h.trans (mul_le_mul_of_nonneg_left
      (show l+x ≤ x+r by linarith) (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right j (sub_nonneg.mpr c)]

theorem floor_valid (d : ℕ) {l r x : ℝ} (a : l ≤ x) (c : x ≤ r) :
    floorH d l r ≤ Envelope.H (mix d) (beta d) (delta d) (tau d) x := by
  have m : 0 ≤ mix d ∧ mix d ≤ 1 := by unfold mix; split_ifs <;> norm_num
  have t : 0 ≤ tau d := by unfold tau; split_ifs <;> positivity
  have p : 0 ≤ delta d := by unfold delta; split_ifs <;> positivity
  unfold floorH Envelope.H
  rw [mul_assoc (mix d) _ (exp _)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr m.2)
    apply sub_le_sub_left
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left a (by linarith))
  apply mul_le_mul_of_nonneg_left _ m.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bump_min (beta d) a c)
    (exp_pos (-delta d*x)).le)
  rcases le_total (min (bump (beta d) l) (bump (beta d) r)) 0 with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left a (neg_nonpos.mpr p))) h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left c (neg_nonpos.mpr p))) h)

/-- An accepted leaf covers both endpoints. Nodes can only join at a shared endpoint. -/
inductive Covered (test : ℝ → ℝ → Prop) : ℝ → ℝ → Prop where
  | leaf {l r} : test l r → Covered test l r
  | join {l s r} : Covered test l s → Covered test s r → Covered test l r

theorem cover_elim {test : ℝ → ℝ → Prop} {l r x : ℝ} (k : Covered test l r)
    (a : l ≤ x) (c : x ≤ r) : ∃ v w, v ≤ x ∧ x ≤ w ∧ test v w := by
  induction k with
  | leaf h => exact ⟨_,_,a,c,h⟩
  | @join l s r _ _ h j =>
    rcases le_total x s with u|u
    · exact h a u
    · exact j u c
end PlaneWave
