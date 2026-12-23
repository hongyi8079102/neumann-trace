import LabelChoice
noncomputable section
namespace Mosaic
open Real Finset
set_option maxHeartbeats 1300000
variable {I A T : Type} [DecidableEq I] [DecidableEq A] [Fintype A] [Fintype T]

def atom (a b : A) : ℝ := if b = a then 1 else 0
def pin (q : I → A → ℝ) (i : I) (a : A) (j : I) := if j = i then atom a else q j

theorem atom_law (a : A) : Law (atom a) := by
  constructor
  · intro b; unfold atom;split <;> norm_num
  · simp [atom]

theorem round_set {p : A → ℝ} (hp : Law p) (f : (I → A → ℝ) → T → ℝ)
    (avg : ∀ q, (∀ i, Law (q i)) → ∀ i j, ∑ a, q i a * f (pin q i a) j = f q j)
    (osc : ∀ q, (∀ i, Law (q i)) → ∀ i a j, |f (pin q i a) j - f q j| ≤ 2)
    {t : ℝ} (ht : |t| ≤ 1/2) (S : Finset I) :
    ∃ q : I → A → ℝ, (∀ i, Law (q i)) ∧ (∀ i ∈ S, ∃ a, q i = atom a) ∧
      potential t (fun j => f q j - f (fun _ => p) j) ≤
        exp (4*t^2*S.card) * (2*(Fintype.card T:ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => p,fun _ => hp,by simp,?_⟩
    simp [potential] ; linarith
  | @insert i s hi ih =>
    obtain ⟨q,hq,u,k⟩ := ih
    let m := fun j => f q j - f (fun _ => p) j
    let v := fun a j => f (pin q i a) j - f (fun _ => p) j
    have a (j) : ∑ b, q i b * v b j = m j := by
      simp only [v,m,mul_sub,sum_sub_distrib,avg q hq i j,← sum_mul,(hq i).2,one_mul]
    have b (x j) : |v x j - m j| ≤ 2 := by
      unfold v m
      rw [sub_sub_sub_cancel_right]
      exact osc q hq i x j
    obtain ⟨x,hx⟩ := simultaneous_step (hq i) a b ht
    refine ⟨pin q i x,?_,?_,?_⟩
    · intro l
      unfold pin
      split
      · exact atom_law _
      · exact hq _
    · intro l hl
      by_cases e : l = i
      · exact ⟨x,by simp [pin,e]⟩
      · simpa only [pin,if_neg e] using u l ((mem_insert.mp hl).resolve_left e)
    · refine hx.trans ((mul_le_mul_of_nonneg_left k (exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,← exp_add,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      ring_nf

theorem round_labels [Fintype I] {p : A → ℝ} (hp : Law p)
    (f : (I → A → ℝ) → T → ℝ)
    (avg : ∀ q, (∀ i, Law (q i)) → ∀ i j, ∑ a, q i a * f (pin q i a) j = f q j)
    (osc : ∀ q, (∀ i, Law (q i)) → ∀ i a j, |f (pin q i a) j - f q j| ≤ 2)
    {t r : ℝ} (ht : 0 < t) (h : t ≤ 1/2)
    (size : exp (4*t^2*(Fintype.card I:ℝ)) * (2*(Fintype.card T:ℝ)) ≤ exp (t*r)) :
    ∃ l : I → A, ∀ j, |f (fun i => atom (l i)) j - f (fun _ => p) j| ≤ r := by
  obtain ⟨q,_,point,b⟩ := round_set hp f avg osc ((abs_of_pos ht).trans_le h) univ
  choose l e using fun i => point i (mem_univ i)
  refine ⟨l,?_⟩
  rw [← funext e]
  intro j
  let m := fun j => f q j - f (fun _ => p) j
  have a : exp (t*m j) + exp (-t*m j) ≤ exp (t*r) :=
    (single_le_sum (f:=fun z => exp (t*m z) + exp (-t*m z)) (fun _ _ => by positivity)
      (mem_univ j)).trans (b.trans size)
  have v := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans a)
  have w := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans a)
  change |m j| ≤ r
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [w]
  · exact le_of_mul_le_mul_left v ht

end Mosaic
