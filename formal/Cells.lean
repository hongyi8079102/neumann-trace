import Bands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
noncomputable section
namespace Cells
open Real Set
set_option maxHeartbeats 3000000

-- The removable value of sinh x / x at zero is one.
theorem factorial (n : ℕ) : 6^n*n.factorial ≤ (2*n+1).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega,Nat.factorial_succ (2*n+1+1),
      Nat.factorial_succ (2*n+1),Nat.factorial_succ n,pow_succ]
    have p : 6*(n+1) ≤ (2*n+1+1+1)*(2*n+1+1) := by nlinarith
    calc
      _ = 6*(n+1)*(6^n*n.factorial) := by ring
      _ ≤ (2*n+1+1+1)*(2*n+1+1)*(2*n+1).factorial := Nat.mul_le_mul p ih
      _ = _ := by ring

theorem sinh_estimate {x : ℝ} (hx : 0 ≤ x) : sinh x ≤ x*exp (x^2/6) := by
  rw [exp_eq_exp_ℝ]
  refine hasSum_le ?_ (hasSum_sinh x) ((NormedSpace.expSeries_div_hasSum_exp ℝ (x^2/6)).mul_left x)
  intro n
  have h : (6:ℝ)^n*(n.factorial:ℝ) ≤ ((2*n+1).factorial:ℝ) := by exact_mod_cast factorial n
  have p : 0 < (n.factorial:ℝ) := by positivity
  rw [pow_succ,pow_mul,div_pow]
  convert div_le_div_of_nonneg_left (show 0 ≤ (x^2)^n*x by positivity)
    (show (0:ℝ) < 6^n*(n.factorial:ℝ) by positivity) h using 1
  ring

theorem sinh_ratio (x : ℝ) :
    (if x=0 then 1 else sinh x / x) ≤ exp (x^2/6) := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [if_neg h.ne, div_le_iff_of_neg h]
    have p := sinh_estimate (neg_nonneg.mpr h.le)
    rw [sinh_neg,neg_sq] at p
    linarith
  · simp [h]
  · rw [if_neg h.ne', div_le_iff₀ h, mul_comm]
    exact sinh_estimate h.le

def err (x v : ℝ) := log (x+v) - log x - v/x
theorem log_bounds {x v b : ℝ} (hb : 0 < b) (h : b ≤ x) (hw : b ≤ x+v) :
    -(v^2/(2*b^2)) ≤ err x v ∧ err x v ≤ 0 := by
  have hx := hb.trans_le h
  have hp := hb.trans_le hw
  constructor
  · let f := fun t : ℝ => err x (t*v) + (t*v)^2/(2*b^2)
    let g := fun t : ℝ => t*v^2*(1/b^2-1/(x*(x+t*v)))
    have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : b ≤ x+t*v := by
      nlinarith only [mul_le_mul_of_nonneg_left hw ht.1,
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2)]
    have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
      have p := hb.trans_le (e t ht)
      have a := (hasDerivAt_id' t).mul_const v
      convert ((((a.const_add x).log p.ne').sub_const (log x)).sub
        (a.div_const x)).add ((a.fun_pow 2).div_const (2*b^2)) using 1
      unfold g
      norm_num
      field_simp
      ring
    obtain ⟨t,ht,s⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => der t (Ioo_subset_Icc_self ht))
    have k : b^2 ≤ x*(x+t*v) := by
      rw [sq]
      exact mul_le_mul h (e t (Ioo_subset_Icc_self ht)) hb.le hx.le
    have p : 0 ≤ g t := mul_nonneg (mul_nonneg ht.1.le (sq_nonneg v))
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) k))
    rw [s] at p
    simp [f,err] at p
    unfold err
    linarith
  · have p := add_one_le_exp (log ((x+v)/x))
    rw [exp_log (div_pos hp hx),log_div hp.ne' hx.ne',add_div,div_self hx.ne'] at p
    unfold err
    linarith

-- v' and w' are the changes in the clipped coordinates.
theorem rectangle {v w v' w' S T y b c : ℝ}
    (hy : 0 < y) (hb : 0 < b) (hc : 0 < c)
    (hs : b ≤ S) (hs' : b ≤ S+v') (ht : c ≤ T) (ht' : c ≤ T+w')
    (hv : v'^2 ≤ v^2) (hw : w'^2 ≤ w^2) :
    let R := -((v-w)^2/(8*y))+2*err (S+T+2*y) (v'+w') - err S v' - err T w';
    -(1/(4*y)+1/(2*y^2))*(v^2+w^2) ≤ R ∧ R ≤ v'^2/(2*b^2)+w'^2/(2*c^2) := by
  intro R
  obtain ⟨s₁,s₂⟩ := log_bounds hb hs hs'
  obtain ⟨t₁,t₂⟩ := log_bounds hc ht ht'
  obtain ⟨u₁,u₂⟩ := log_bounds (show 0 < 2*y by positivity)
    (show 2*y ≤ S+T+2*y by linarith) (show 2*y ≤ S+T+2*y+(v'+w') by linarith)
  unfold R
  constructor
  · have p := div_le_div_of_nonneg_right
      (show (v-w)^2 ≤ 2*(v^2+w^2) by nlinarith only [sq_nonneg (v+w)])
      (show 0 ≤ 8*y by positivity)
    have q := div_le_div_of_nonneg_right
      (show (v'+w')^2 ≤ 2*(v^2+w^2) by nlinarith only [hv,hw,sq_nonneg (v'-w')])
      (show 0 ≤ 2*(2*y)^2 by positivity)
    have eq : -(1/(4*y)+1/(2*y^2))*(v^2+w^2) =
        -(2*(v^2+w^2)/(8*y))-2*(2*(v^2+w^2)/(2*(2*y)^2)) := by
      field_simp
      ring
    rw [eq]
    linarith only [p,q,u₁,s₂,t₂]
  · linarith only [s₁,t₁,u₂,show 0 ≤ (v-w)^2/(8*y) by positivity]
end Cells
