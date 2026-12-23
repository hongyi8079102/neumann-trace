import PairCounts
noncomputable section
namespace Mosaic
open Real Finset Filter
set_option maxHeartbeats 1300000

theorem label_threshold (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ ∀ n : ℕ, N ≤ n →
      exp (4*t^2*n) * (2*((n:ℝ)^2*m^2)) ≤ exp (t*(ε*n)) := by
  let t := min ε 1 / 8
  have u : 0 < t := by unfold t;positivity
  have v : t ≤ 1/2 := by unfold t;linarith [min_le_right ε (1:ℝ)]
  let a := t*ε-4*t^2
  have p : 0 < a := by
    have k : 0 < ε-4*t := by unfold t;linarith [min_le_left ε (1:ℝ)]
    unfold a;nlinarith [mul_pos u k]
  have h : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop p tendsto_natCast_atTop_atTop
  obtain ⟨N,H⟩ := eventually_atTop.1 (((tendsto_exp_div_pow_atTop 2).comp h).eventually
    (eventually_ge_atTop (2*(m:ℝ)^2/a^2)))
  refine ⟨N+1,t,u,v,?_⟩
  intro n hn
  have q : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have k := H n (by omega)
  change 2*(m:ℝ)^2/a^2 ≤ exp (a*n)/(a*n)^2 at k
  rw [le_div_iff₀ (by positivity)] at k
  have w : 2*((n:ℝ)^2*m^2) ≤ exp (a*n) := by
    refine le_trans (le_of_eq ?_) k
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left w (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  unfold a
  ring_nf

variable {A X : Type} [DecidableEq A] [Fintype A]
  [AddCommGroup X] [DecidableEq X]

/-- The threshold only depends on the alphabet size and the requested discrepancy. -/
theorem all_offsets {w : A → ℝ} (hw : Law w) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {J : Type} [Fintype J] [DecidableEq J] (p : J → X),
      Function.Injective p → N ≤ Fintype.card J →
      ∃ l : J → A, ∀ z : X, ∀ k : A × A,
        |tally p (fun i => atom (l i)) z k - tally p (fun _ => w) z k| ≤ ε * Fintype.card J := by
  obtain ⟨N,t,u,v,b⟩ := label_threshold (Fintype.card A) he
  refine ⟨N,?_⟩
  intro J _ _ p hp hn
  let f := fun (q : J → A → ℝ) (j : (J × J) × A × A) =>
    tally p q (p j.1.2 - p j.1.1) j.2
  have s : exp (4*t^2*Fintype.card J) * (2*(Fintype.card ((J × J) × A × A):ℝ)) ≤
      exp (t*(ε*Fintype.card J)) := by
    simpa only [Fintype.card_prod,Nat.cast_mul,sq] using b _ hn
  obtain ⟨l,h⟩ := round_labels hw f (fun _ a i _ => tally_avg p a i _ _)
    (fun _ a i x _ => tally_osc hp a i x _ _) u v s
  refine ⟨l,?_⟩
  intro z k
  rcases (edges p z).eq_empty_or_nonempty with a|⟨e,ae⟩
  · simp only [tally,a,sum_empty,sub_self,abs_zero]
    positivity
  · have r := h (e,k)
    simpa only [f,(mem_filter.mp ae).2] using r

end Mosaic
