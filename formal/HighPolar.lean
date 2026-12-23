import HighSection
import SectionChange

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3500000

theorem section_kernel {d : ℕ} [NeZero d] {y : ℝ} (hy : 0 ≤ y) (a r : ℝ) :
    sectionWeight d (√y) (√(d:ℝ)*a)
      (((d:ℝ)-(√y+√(d:ℝ)*a)^2)/2-d/2*r^2) =
    axialKernel d y a (a^2+r^2) := by
  have dp := dim_pos d
  have e : axialTilt d y a = √y*(√(d:ℝ)*a) := by
    rw [axialTilt, sqrt_div hy]
    have h : 0 < √(d:ℝ) := by positivity
    field_simp
    nlinarith only [congrArg (fun t => t * √y * a) (sq_sqrt dp.le)]
  have k : ((d:ℝ)-(√y+√(d:ℝ)*a)^2)/2-d/2*r^2 =
      axialDepth d y (a^2+r^2)-√y*(√(d:ℝ)*a) := by
    unfold axialDepth
    rw [add_sq,mul_pow,sq_sqrt hy,sq_sqrt dp.le]
    ring
  dsimp [sectionWeight,axialKernel]
  rw [k,sq_sqrt hy,e]
  ring_nf

theorem section_integral {m : ℕ} (hd : 42 ≤ m+1) {y : ℝ} (hy : 0 ≤ y) :
    axialIntegral m (axialKernel (m+1) y) =
      2 * ((m:ℝ)*ballVol m / ((m+1:ℕ):ℝ)) * (√((m+1:ℕ):ℝ))⁻¹ *
        ∫ v in Ioi (0:ℝ), sectionLine (m+1) (√y) v := by
  let d := m+1
  have p : 0 < (d:ℝ) := by unfold d; positivity
  let f := fun a : ℝ => (m:ℝ)*ballVol m *
    ∫ r in Ioi (0:ℝ), r^(m-1)*axialKernel d y a (a^2+r^2)
  have k (a : ℝ) : f a = (m:ℝ)*ballVol m / d * sectionLine d (√y) (√(d:ℝ)*a) := by
    rw [section_change (d:=d) hd]
    simp_rw [section_kernel (d:=d) hy]
    rw [show d-2=m-1 by unfold d; omega]
    rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
  have ev (a : ℝ) : f |a| = f a := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    unfold f
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp only [axialKernel, axialTilt, neg_sq, mul_neg, sub_neg_eq_add,← sub_eq_add_neg]
    ring
  change (∫ a, f a) = _
  have z := integral_comp_abs (f:=f)
  simp only [ev] at z
  rw [z]
  simp_rw [k]
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ (sqrt_pos.mpr p),mul_zero,smul_eq_mul]
  unfold d
  ring

theorem high_polar {d : ℕ} [NeZero d] (hd : 42 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    scalarLens d y = sectionFactor d * ∫ v in Ioi (0:ℝ), sectionLine d (√y) v := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+1 := ⟨d-1,by omega⟩
  haveI : NeZero m := ⟨by omega⟩
  rw [polar_lens m hy, section_integral hd hy,sectionFactor,capRatio,Nat.add_sub_cancel]
  have a := (radius_range (m+1)).1
  have b := ball_positive (m+1)
  have k := (high_mass hd).1.trans_le (high_mass hd).2
  have c : 0 < unitMass (m+1) := by simpa using (lt_div_iff₀ b).mp k
  push_cast
  field_simp
  ring
end PlaneWave
