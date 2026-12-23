import TailFraction
import ScalarBands

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


def rationalMoment (x e : ℝ) : ℕ → ℝ
  | 0 => (tp x 24 + e) / tq x 24
  | 1 => 1-x*rationalMoment x e 0
  | k+2 => (k+1:ℝ)*rationalMoment x e k - x*rationalMoment x e (k+1)

def budget (e : Fin 4 → ℝ) : Prop := ∀ j, 0 ≤ e j ∧ e j ≤ 8105503

theorem seed_exists {x : ℝ} (hx : 0 ≤ x) :
    ∃ e : ℝ, (0 ≤ e ∧ e ≤ 8105503) ∧ rationalMoment x e = tailValue x := by
  let e := tq x 24 * tailMoment 0 x - tp x 24
  obtain ⟨a,b⟩ := tail_fraction hx
  rw [div_le_iff₀ (tq_pos hx _)] at a
  rw [le_div_iff₀ (tq_pos hx _)] at b
  refine ⟨e,⟨by unfold e; linarith, by unfold e; linarith⟩,?_⟩
  funext k
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [rationalMoment,← tail_value hx,div_eq_iff (tq_pos hx _).ne']
    unfold e
    ring
  | one =>
    rw [rationalMoment,tailValue,rationalMoment,← tail_value hx]
    have v : (tp x 24 + e) / tq x 24 = tailMoment 0 x := by
      rw [div_eq_iff (tq_pos hx _).ne']; unfold e; ring
    rw [v]
  | more k i j => rw [rationalMoment,tailValue,i,j]

def rationalTable (u : ℝ) (e : Fin 4 → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun k l => ∑ j : Fin 4, rationalMoment ((1+2*rate4 j)*u) (e j) k *
      ∑ i : Fin 4, gain4 j * gain4 i * (l.factorial / (1+rate4 j+rate4 i)^(l+1))
  | j+1 => shiftMoment (u^2-3) (2*u) 1 2 (rationalTable u e j)

def rationalGaussian (s u : ℝ) (e : Fin 4 → ℝ) (j : ℕ) :=
  let lift := shiftMoment (s+u^2) u 0 1
  lift (lift (rationalTable u e j)) 0 0

theorem seeds_joint (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ e, budget e ∧ rationalGaussian s u e = gaussianMoment s u := by
  have h (j : Fin 4) : 0 ≤ (1+2*rate4 j)*u := by
    have := rate_nonnegative j
    positivity
  choose e b he using fun j => seed_exists (h j)
  refine ⟨e,b,?_⟩
  have t (n : ℕ) : rationalTable u e n = depthTable u n := by
    induction n with
    | zero =>
      funext k l
      simp only [rationalTable,depthTable,monomialValue,he]
    | succ n ih => rw [rationalTable,depthTable,ih]
  rw [gaussian_value s hu]
  funext j
  simp only [rationalGaussian,gaussianValue,t]

end PlaneWave
