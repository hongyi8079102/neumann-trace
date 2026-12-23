import RoundLabels
noncomputable section
namespace Mosaic
open Real Finset
set_option maxHeartbeats 1300000
variable {I A X : Type} [DecidableEq I] [DecidableEq A] [Fintype A]
  [AddCommGroup X] [DecidableEq X]

def pairProb (q : I → A → ℝ) (e : I × I) (l : A × A) : ℝ :=
  if e.1 = e.2 then if l.1 = l.2 then q e.1 l.1 else 0
  else q e.1 l.1 * q e.2 l.2

theorem pair_range {q : I → A → ℝ} (h : ∀ i, Law (q i)) (e : I × I) (l : A × A) :
    0 ≤ pairProb q e l ∧ pairProb q e l ≤ 1 := by
  unfold pairProb
  split
  · split
    · exact ⟨(h _).1 _,law_le (h _) _⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨mul_nonneg ((h _).1 _) ((h _).1 _),
      (mul_le_of_le_one_right ((h _).1 _) (law_le (h _) _)).trans (law_le (h _) _)⟩

omit [DecidableEq I] in
theorem pin_avg {q : I → A → ℝ} (i : I) (a : A) :
    ∑ x, q i x * atom x a = q i a := by simp [atom]

theorem pair_avg {q : I → A → ℝ} (h : ∀ i, Law (q i)) (i : I) (e : I × I) (l : A × A) :
    ∑ x, q i x * pairProb (pin q i x) e l = pairProb q e l := by
  obtain ⟨u,v⟩ := e
  obtain ⟨a,b⟩ := l
  by_cases r : u = v
  · subst v
    by_cases k : a = b
    · subst b
      by_cases w : u = i
      · subst u;simpa only [pairProb,pin,if_true] using pin_avg (q:=q) i a
      · simp [pairProb,pin,w,← sum_mul,(h i).2]
    · simp [pairProb,k]
  by_cases s : u = i
  · subst u
    simp only [pairProb,pin,if_neg r,if_true,if_neg (Ne.symm r)]
    simp_rw [← mul_assoc,← sum_mul,pin_avg]
  by_cases t : v = i
  · subst v
    simp only [pairProb,pin,if_neg r,if_true]
    simp_rw [mul_left_comm (q i _) (q u _),← mul_sum,pin_avg]
  simp [pairProb,pin,r,s,t,← sum_mul,(h i).2]

variable [Fintype I]
def edges (p : I → X) (z : X) := univ.filter (fun e : I × I => p e.2 - p e.1 = z)
def tally (p : I → X) (q : I → A → ℝ) (z : X) (l : A × A) :=
  ∑ e ∈ edges p z, pairProb q e l

theorem tally_avg (p : I → X) {q : I → A → ℝ} (h : ∀ i, Law (q i)) (i : I)
    (z : X) (l : A × A) :
    ∑ x, q i x * tally p (pin q i x) z l = tally p q z l := by
  unfold tally
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => pair_avg h i e l

omit [Fintype I] in
theorem slot_bound {s : Finset (I × I)} {f : I × I → I} (hf : Set.InjOn f ↑s) (i : I) :
    ∑ e ∈ s, (if f e = i then (1:ℝ) else 0) ≤ 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have u : (s.filter fun e => f e = i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨x,r⟩ := mem_filter.mp ha
    obtain ⟨y,t⟩ := mem_filter.mp hb
    exact hf x y (r.trans t.symm)
  exact_mod_cast u

theorem tally_osc {p : I → X} (hp : Function.Injective p) {q : I → A → ℝ}
    (h : ∀ i, Law (q i)) (i : I) (x : A) (z : X) (l : A × A) :
    |tally p (pin q i x) z l - tally p q z l| ≤ 2 := by
  have r : Set.InjOn Prod.fst (↑(edges p z) : Set (I × I)) := by
    intro a ha b hb e
    apply Prod.ext e
    apply hp
    have v := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [e] at v
    exact sub_left_inj.mp v
  have t : Set.InjOn Prod.snd (↑(edges p z) : Set (I × I)) := by
    intro a ha b hb e
    refine Prod.ext (hp ?_) e
    have v := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    rw [e] at v
    exact sub_right_inj.mp v
  have a (j) : Law (pin q i x j) := by unfold pin;split;exact atom_law _;exact h _
  unfold tally
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply le_trans _ (show (∑ e ∈ edges p z, ((if e.1 = i then (1:ℝ) else 0) +
      (if e.2 = i then (1:ℝ) else 0))) ≤ 2 by
    rw [sum_add_distrib];linarith only [slot_bound r i,slot_bound t i])
  apply sum_le_sum
  intro e _
  have b := pair_range h e l
  have c := pair_range a e l
  have d : |pairProb (pin q i x) e l - pairProb q e l| ≤ 1 :=
    abs_le.mpr ⟨by linarith [b.2,c.1],by linarith [b.1,c.2]⟩
  by_cases h₁ : e.1 = i
  · rw [if_pos h₁];split <;> linarith
  by_cases h₂ : e.2 = i
  · simpa only [if_neg h₁,if_pos h₂,zero_add] using d
  simp [pairProb,pin,h₁,h₂]

end Mosaic
