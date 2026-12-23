import FiniteMajorants

noncomputable section
namespace PlaneWave
open Real MeasureTheory
set_option maxHeartbeats 3200000

def capLength (d : ℕ) := 5*d+60
def capLoss (d : ℕ) :=
  let k := capLength d
  capPoly (d-2) k 0 * capFactor (d-2) k / (1-capFactor (d-2) k)

def polyNumerator (d : ℕ) (C h : ℝ) :=
  lensLine d h true * capPoly (d-2) (capLength d) h + lensLine d h false + C*capLoss d

def polyGap (d : ℕ) (r C h : ℝ) :=
  finiteFloor d (d*h^2) -
    r / (lowerSum d (d+35))^2 * (sinTop (d-1) h / wallisFloor (d-2) * polyNumerator d C h)

/-- Only rational arithmetic and global polynomial signs. -/
def finiteAlgebra (d : ℕ) : Prop :=
  ∃ r C : ℝ, 0 ≤ r ∧ (1+2*offset d/d)^d ≤ r^2 ∧ 0 ≤ C ∧
    capFactor (d-2) (capLength d) < 1 ∧
    ∀ h : ℝ, 0 ≤ h → h ≤ 1 → lensLine d h true ≤ C ∧ 0 < polyGap d r C h

def middleAlgebra : Prop := ∀ d : ℕ, 4 ≤ d → d ≤ 41 → finiteAlgebra d

variable {d : ℕ} [NeZero d]

theorem scaled_scalar_bound (hd : 2 ≤ d) (hi : d ≤ 41) {y : ℝ} (hy : 0 ≤ y) (ht : y ≤ d) :
    0 ≤ scalarSum d y ∧ scalarLens d y ≤
      √((1+2*offset d/d)^d) / (lowerSum d (d+35))^2 * scalarSum d y := by
  have e : upperSum d y (d+27) = scalarSum d y := by
    unfold upperSum scalarSum
    simp_rw [cap_moment_value hd hy ht,show 2*(d+27)+1 = 2*d+55 by omega]
  constructor
  · rw [← e]
    exact nonneg_of_mul_nonneg_right
      ((show 0 ≤ midIntegral (axis d y) from integral_nonneg (mid_nonneg _)).trans
      (upper_sum_bound hi hy (d+27))) (ball_positive d)
  · refine (finite_endpoint hi hy (lower_positive hd hi) (d+27)).trans_eq ?_
    apply mul_left_cancel₀ (exp_pos (tau d*y)).ne'
    rw [endpoint_exact hd hy ht,endpointValue,mul_comm]

omit [NeZero d] in
theorem scale_bounds {h : ℝ} (lo : 0 ≤ h) (hi : h < 1) :
    0 < capScale d h ∧ capScale d h ≤ sinTop (d-1) h / wallisFloor (d-2) := by
  obtain ⟨p,q⟩ := wallis_floor (d-2)
  have f := p.trans_le q
  have a : 0 < 1-h^2 := by nlinarith
  unfold capScale
  refine ⟨by positivity, (div_le_div_of_nonneg_left (show 0 ≤ (√(1-h^2))^(d-1) by positivity) p q).trans ?_⟩
  exact div_le_div_of_nonneg_right (sin_top lo hi.le (d-1)) p.le

theorem finite_polynomial_scalar (hd : 2 ≤ d) (hi : d ≤ 41) (alg : finiteAlgebra d)
    {h : ℝ} (lo : 0 ≤ h) (ht : h < 1) :
    scalarLens d (d*h^2) < comparison d (d*h^2) := by
  obtain ⟨r,C,pr,rr,pc,small,g⟩ := alg
  obtain ⟨upper,gap⟩ := g h lo ht.le
  obtain ⟨e,pe,be,E⟩ := scalar_approx hd lo ht.le _ small
  have m : lensLine d h true * e ≤ C * capLoss d :=
    mul_le_mul upper be pe pc
  have yn : 0 ≤ (d:ℝ)*h^2 := by positivity
  have yz : (d:ℝ)*h^2 ≤ d := mul_le_of_le_one_right (by positivity) (by nlinarith)
  obtain ⟨non,b⟩ := scaled_scalar_bound hd hi yn yz
  obtain ⟨f,F⟩ := scale_bounds (d:=d) lo ht
  have em : lensLine d h true*(capPoly (d-2) (capLength d) h+e)+lensLine d h false ≤
      polyNumerator d C h := by unfold polyNumerator; linarith only [m]
  have t : 0 ≤ polyNumerator d C h :=
    (nonneg_of_mul_nonneg_right (E ▸ non : 0 ≤ capScale d h * _) f).trans em
  have z : scalarSum d (d*h^2) ≤ sinTop (d-1) h / wallisFloor (d-2) * polyNumerator d C h := by
    rw [E]
    exact (mul_le_mul_of_nonneg_left em f.le).trans (mul_le_mul_of_nonneg_right F t)
  apply lt_of_lt_of_le _ (finite_floor d yn)
  refine lt_of_le_of_lt (b.trans ?_) (sub_pos.mp gap)
  exact mul_le_mul (div_le_div_of_nonneg_right ((sqrt_le_iff).mpr ⟨pr,rr⟩) (sq_nonneg _))
    z non (by positivity)

theorem lens_middle (hd : 2 ≤ d) (hi : d ≤ 41) (alg : finiteAlgebra d) : LensEstimate d := by
  intro ξ hx
  let y := radial (frequencyScale d) ξ
  have hy : 0 ≤ y := mul_nonneg (scale_pos d).le (sq_nonneg _)
  have lt : y < d := (shift_y ξ).symm.trans_lt (shift_inside ξ hx)
  have a := dim_pos d
  have q : √(y/d) < 1 := by
    have j : y/d < 1 := (div_lt_one a).mpr lt
    nlinarith [sq_sqrt (show 0 ≤ y/d by positivity)]
  have v := finite_polynomial_scalar hd hi alg (sqrt_nonneg _) q
  rw [sq_sqrt (show 0 ≤ y/d by positivity),mul_div_cancel₀ _ a.ne'] at v
  rw [lens_radial]
  exact v

end PlaneWave
