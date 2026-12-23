import AllOffsets
noncomputable section
namespace Mosaic
open Real Finset
set_option maxHeartbeats 1300000
variable {I A X : Type} [DecidableEq I] [DecidableEq A] [Fintype A] [Fintype I]
  [AddCommGroup X] [DecidableEq X]

def delta (p : I → X) (e : I × I) := p e.2 - p e.1
def offsets (p : I → X) := univ.image (delta p)

def score (p : I → X) (q : I → A → ℝ) (H : X → A × A → ℝ) :=
  ∑ e : I × I, ∑ k : A × A, pairProb q e k * H (delta p e) k

theorem regroup (p : I → X) (q : I → A → ℝ) (H : X → A × A → ℝ) :
    score p q H = ∑ z ∈ offsets p, ∑ k, tally p q z k * H z k := by
  unfold score
  rw [← sum_fiberwise_of_maps_to (t:=offsets p) (g:=delta p)
    (fun _ => mem_image_of_mem (delta p))]
  refine sum_congr rfl fun z _ => ?_
  simp only [tally,sum_mul]
  rw [sum_comm (s:=univ) (t:=edges p z)]
  apply sum_congr rfl
  intro e he
  rw [show delta p e = z from (mem_filter.mp he).2]

omit [Fintype A] [Fintype I] in
theorem fixed_pair (l : I → A) (e : I × I) (k : A × A) :
    pairProb (fun i => atom (l i)) e k =
      if k = (l e.1,l e.2) then 1 else 0 := by
  obtain ⟨a,b⟩ := k
  obtain ⟨i,j⟩ := e
  by_cases t : i = j
  · subst j
    by_cases s : a = b
    · subst b;simp [pairProb,atom]
    · simp only [pairProb,atom,if_true,if_neg s,Prod.mk.injEq]
      exact (if_neg (fun h => s (h.1.trans h.2.symm))).symm
  by_cases e : a = l i <;> simp [pairProb,t,atom,e]

omit [DecidableEq X] in
theorem fixed_score (p : I → X) (l : I → A) (H : X → A × A → ℝ) :
    score p (fun i => atom (l i)) H =
      ∑ e : I × I, H (delta p e) (l e.1,l e.2) := by
  simp [score,fixed_pair]

def Balanced (p : I → X) (w : A → ℝ) (l : I → A) (r : ℝ) : Prop :=
  ∀ z k, |tally p (fun i => atom (l i)) z k - tally p (fun _ => w) z k| ≤ r

theorem discrepancy {p : I → X} {w : A → ℝ} {l : I → A} {r M : ℝ}
    (hr : 0 ≤ r) (b : Balanced p w l r) {H : X → A × A → ℝ} {B : X → ℝ}
    (h : ∀ z k, |H z k| ≤ B z) (u : ∑ z ∈ offsets p, B z ≤ M) :
    |(∑ e : I × I, H (delta p e) (l e.1,l e.2)) - score p (fun _ => w) H| ≤
      (Fintype.card (A × A):ℝ) * (r*M) := by
  rw [← fixed_score,regroup,regroup,sum_comm,sum_comm (s:=offsets p),← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have d (k : A × A) :
      |(∑ z ∈ offsets p, tally p (fun i => atom (l i)) z k * H z k) -
        ∑ z ∈ offsets p, tally p (fun _ => w) z k * H z k| ≤ r*M := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left u hr)
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sub_mul,abs_mul]
    exact mul_le_mul (b z k) (h z k) (abs_nonneg _) hr
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun k _ => d k

end Mosaic
