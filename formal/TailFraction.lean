import TranslatedTail
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


/-- Two consecutive numerator/denominator pairs at a shift of two. -/
def tailPair {R : Type} [CommSemiring R] (x : R) : ℕ → (R × R) × (R × R)
  | 0 => ((0,1),(1,x+2))
  | n+1 =>
    let (u,v) := tailPair x n
    (v,((x+2)*v.1 + (n+1:R)*u.1 + 2^(n+1), (x+2)*v.2 + (n+1:R)*u.2))

def tp (x : ℝ) (n : ℕ) := (tailPair x n).1.1
def tq (x : ℝ) (n : ℕ) := (tailPair x n).1.2

theorem tp_step (x : ℝ) (n : ℕ) :
    tp x (n+2) = (x+2)*tp x (n+1) + (n+1:ℝ)*tp x n + 2^(n+1) := by
  simp only [tp,tailPair]

theorem tq_step (x : ℝ) (n : ℕ) :
    tq x (n+2) = (x+2)*tq x (n+1) + (n+1:ℝ)*tq x n := by
  simp only [tq,tailPair]

theorem tq_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 < tq x n := by
  induction n using Nat.twoStepInduction with
  | zero => exact one_pos
  | one => change 0 < x+2; positivity
  | more n i j => rw [tq_step]; positivity

theorem translated_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    translated 2 x n 0 = tq x n * tailMoment 0 x - tp x n := by
  have base : translated 2 x 0 0 = tailMoment 0 x := by simp [translated,tailMoment]
  induction n using Nat.twoStepInduction with
  | zero => simpa [tp,tq,tailPair] using base
  | one =>
    rw [translated_step 2 hx 0 0, translated_ibp 2 hx 0 0]
    simp [base,tq,tp,tailPair]
    ring
  | more n i j =>
    rw [translated_step 2 hx (n+1) 0,translated_ibp 2 hx (n+1) 0, Nat.add_sub_cancel, i,j,
      tp_step,tq_step]
    push_cast
    ring

theorem zero_pair (n : ℕ) :
    tailPair (0:ℝ) n =
      let f : ℕ × ℕ → ℝ × ℝ := fun p => (p.1,p.2)
      (f (tailPair (0:ℕ) n).1, f (tailPair (0:ℕ) n).2) := by
  induction n with
  | zero => norm_num [tailPair]
  | succ n ih => simp [tailPair,ih]

theorem tail_initial : tailMoment 0 0 ≤ 1.253314137315501 := by
  have e : tailMoment 0 0 = √(π/(1/2))/2 := by
    rw [← integral_gaussian_Ioi]
    apply integral_congr_ae
    exact Eventually.of_forall fun v => by simp [tailTerm]; ring_nf
  rw [e,div_le_iff₀ (by norm_num : (0:ℝ)<2),sqrt_le_iff]
  exact ⟨by norm_num,by linarith only [pi_lt_d20]⟩

theorem tail_error_zero : translated 2 0 24 0 ≤ 8105503 := by
  have p : (tailPair (0:ℕ) 24).1 = (1538845401153536,1227820993510153) := by decide +kernel
  rw [translated_eq le_rfl,tp,tq,zero_pair]
  simp only [p]
  push_cast
  linarith only [tail_initial]

theorem tail_fraction {x : ℝ} (hx : 0 ≤ x) :
    tp x 24 / tq x 24 ≤ tailMoment 0 x ∧
    tailMoment 0 x ≤ (tp x 24 + 8105503) / tq x 24 := by
  obtain ⟨a,b⟩ := translated_even 2 hx 12
  have e := b.trans tail_error_zero
  rw [translated_eq hx] at a e
  rw [div_le_iff₀ (tq_pos hx _), le_div_iff₀ (tq_pos hx _)]
  norm_num at a e
  constructor <;> linarith

end PlaneWave
