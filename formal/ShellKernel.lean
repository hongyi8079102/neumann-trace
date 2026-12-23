import AngularRow
import RadialNorm

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Real Set Upper Filter Topology
set_option maxHeartbeats 2000000

def shellRate (d : ℕ) (y : ℝ) := (d:ℝ)^2/(8*y)

/-- Lebesgue Gaussian, angularly integrated against ordinary surface area.
The factor in front is the geometric mean of the two depth Jacobians. -/
def shellKernel (d : ℕ) (y : ℝ) (p : Dir d) (z : Pair) :=
  (radiusProduct d z)^(((d:ℝ)-2)/2) / d * (shellRate d y/π)^((d:ℝ)/2) *
    ∫ v, shellPair (shellRadius d z.1) (shellRadius d z.2)
      (gaussianDistance (shellRate d y)) (p,v) ∂surface d

theorem shell_normalizer (m : ℕ) {r t y : ℝ} (hr : 0 < r) (ht : 0 < t) (hy : 0 < y) :
    let d : ℝ := ((m+1:ℕ):ℝ)
    let c := shellRate (m+1) y
    (r*t)^((d-2)/2) / d * (c/π)^(d/2) =
      ((2*c*r*t)/(2*π))^((m:ℝ)/2) / √(8*π*y*(r*t)) := by
  intro d c
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c shellRate; positivity
  have a : d/2 = (m:ℝ)/2+1/2 := by unfold d;push_cast;ring
  have b : (d-2)/2 = (m:ℝ)/2-1/2 := by linarith
  have s : √(c/π)*√(8*π*y*(r*t)) = d*√(r*t) := by
    rw [← sqrt_mul (by positivity),← sqrt_sq hd.le,← sqrt_mul (sq_nonneg _)]
    congr 1
    change d^2/(8*y)/π*(8*π*y*(r*t)) = d^2*(r*t)
    field_simp
    ring
  rw [b,a,rpow_sub (by positivity),rpow_add (by positivity),
    ← sqrt_eq_rpow,← sqrt_eq_rpow,show 2*c*r*t/(2*π) = c/π*(r*t) by ring,
    mul_rpow (by positivity : 0 ≤ c/π) (by positivity)]
  rw [div_div,div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (r*t)^((m:ℝ)/2) * (c/π)^((m:ℝ)/2) * s

theorem shell_radius_pos {d : ℕ} (hd : 32 < d) {s : ℝ} (h : s ∈ Upper.window) :
    0 < shellRadius d s := by
  have a : (32:ℝ) < d := by exact_mod_cast hd
  apply sqrt_pos.mpr
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (d:ℝ))]
  linarith [h.2]

theorem shell_exact {m : ℕ} (hd : 32 < m+1) {y : ℝ} (hy : 0 < y) (p : Dir (m+1))
    {z : Pair} (hz : z ∈ Upper.window ×ˢ Upper.window) :
    shellKernel (m+1) y p z = radialG (m+1) y z := by
  let d : ℝ := ((m+1:ℕ):ℝ)
  let r := shellRadius (m+1) z.1
  let t := shellRadius (m+1) z.2
  have dp : 0 < d := by unfold d; positivity
  have hr : 0 < r := shell_radius_pos hd hz.1
  have ht : 0 < t := shell_radius_pos hd hz.2
  have e : d*(r-t) = 2*(z.2-z.1)/(r+t) := by
    have a : r^2 = 1-2*z.1/d := sq_sqrt (sqrt_pos.mp hr).le
    have b : t^2 = 1-2*z.2/d := sq_sqrt (sqrt_pos.mp ht).le
    rw [eq_div_iff (by positivity),mul_assoc,show (r-t)*(r+t) = r^2-t^2 by ring,a,b]
    field_simp
    ring
  have c : 0 < shellRate (m+1) y := by unfold shellRate; positivity
  have w := gaussian_row (by omega : 3 ≤ m) c hr ht p
  have g : 1/(2*(2*shellRate (m+1) y*r*t)) = angularScale (m+1) y z := by
    change 1/(2*(2*(d^2/(8*y))*r*t)) = 2*y/(r*t)/d^2
    field_simp
    ring
  have q : -(shellRate (m+1) y*(r-t)^2) = -((2*(z.2-z.1)/(r+t))^2)/(8*y) := by
    rw [← e]
    change -(d^2/(8*y)*(r-t)^2) = _
    ring
  rw [q,g] at w
  unfold shellKernel radiusProduct radialG
  rw [shell_normalizer m hr ht hy,div_mul_eq_mul_div, w, div_mul_eq_mul_div]
  rfl

theorem shell_operator_limit {W : Pair → ℝ} (hw : Continuous W) {y : ℝ} (hy : 0 < y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (p : Dir d) (f g : ℝ → ℝ), MemLp f 2 μ₁ → MemLp g 2 μ₁ →
      |form (fun z => W z * shellKernel d y p z) f g - form (fun z => W z * G y z) f g| ≤
        ε * (√(massSq f)*√(massSq g)) := by
  filter_upwards [eventually_gt_atTop 32,radial_operator_limit hw hy he] with d hd h
  intro p f g hf hg
  have e : form (fun z => W z * shellKernel d y p z) f g =
      form (fun z => W z * radialG d y z) f g := by
    apply integral_congr_ae
    filter_upwards [window_ae] with z hz
    cases d with
    | zero => omega
    | succ m => simp only [shell_exact hd hy p hz]
  rw [e]
  exact h f g hf hg

end PlaneWave
