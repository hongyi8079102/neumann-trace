import RationalBands

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 2800000


/-- Nonnegative rational coefficients in increasing degree. -/
def coeffSum (c : List ℚ≥0) (u : ℝ) : ℝ :=
  c.foldr (fun a v => (a:ℝ) + u*v) 0

theorem coeffSum_nonneg (c : List ℚ≥0) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ coeffSum c u := by
  induction c with
  | nil => exact le_rfl
  | cons a c ih =>
    change 0 ≤ (a:ℝ)+u*coeffSum c u
    positivity

structure SquareWitness where
  pivot : ℚ≥0
  a : ℚ≥0
  b : ℚ≥0
  first : ℚ≥0
  rest : List ℚ≥0
  pivot_pos : 0 < pivot
  a_pos : 0 < a
  first_pos : 0 < first

def squareBlock (w : SquareWitness) (j : ℕ) (u : ℝ) :=
  u^j * ((w.a:ℝ) + w.b*u) +
    (u-(w.pivot:ℝ))^2 * ((w.first:ℝ)+u*coeffSum w.rest u)

theorem block_pos (w : SquareWitness) (j : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 < squareBlock w j u := by
  have a : 0 < (w.a:ℝ) := by exact_mod_cast w.a_pos
  have r : 0 < (w.pivot:ℝ) := by exact_mod_cast w.pivot_pos
  have t : 0 < (w.first:ℝ) := by exact_mod_cast w.first_pos
  have b := coeffSum_nonneg w.rest hu
  unfold squareBlock
  rcases eq_or_lt_of_le hu with h|h
  · subst u
    simp only [mul_zero,zero_mul,zero_sub,add_zero,neg_sq]
    positivity
  · positivity

structure RowWitness where
  low : SquareWitness
  high : SquareWitness
  lower : Fin 4 → List ℚ≥0
  upper : Fin 4 → List ℚ≥0

def rowSum (w : RowWitness) (u : ℝ) (e : Fin 4 → ℝ) :=
  squareBlock w.low 62 u + u^80*squareBlock w.high 26 u +
    ∑ j, (e j * coeffSum (w.lower j) u + (8105503-e j) * coeffSum (w.upper j) u)

theorem row_pos (w : RowWitness) {u : ℝ} (hu : 0 ≤ u) {e : Fin 4 → ℝ} (he : budget e) :
    0 < rowSum w u e := by
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (block_pos _ _ hu)
    (mul_nonneg (by positivity) (block_pos _ _ hu).le)) (Finset.sum_nonneg fun j _ => ?_)
  exact add_nonneg (mul_nonneg (he j).1 (coeffSum_nonneg _ hu))
    (mul_nonneg (sub_nonneg.mpr (he j).2) (coeffSum_nonneg _ hu))

def commonDen (u : ℝ) := ∏ j : Fin 4, tq ((1+2*rate4 j)*u) 24

theorem common_pos {u : ℝ} (hu : 0 ≤ u) : 0 < commonDen u := by
  refine Finset.prod_pos fun j _ => tq_pos ?_ 24
  have := rate_nonnegative j
  positivity

end PlaneWave
