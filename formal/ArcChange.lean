import ArcDisk

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 2500000
variable {m : ℕ} [NeZero m]

theorem even_compact {f : ℝ → ℝ} (hf : Continuous f) (ev : ∀ a, f (-a) = f a)
    {L : ℝ} (hl : 0 ≤ L) (supp : ∀ a, L ≤ |a| → f a = 0) :
    (∫ a, f a) = 2 * ∫ a in (0:ℝ)..L, f a := by
  have k : ∀ a, a ∉ Ioc (-L) L → f a = 0 := by
    intro a ha
    apply supp
    by_contra! h
    exact ha ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero k,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-L) 0) (hf.intervalIntegrable 0 L)]
  have s := intervalIntegral.integral_comp_neg (a:=0) (b:=L) f
  simp only [ev, neg_zero] at s
  rw [← s,two_mul]

def arcLine (m : ℕ) (d h : ℝ) (j : ℕ) (a : ℝ) :=
  capSection m (d/2*(1-a^2)-d*h^2/2) |d*h*a| (d/2) j

theorem arc_line_continuous (m : ℕ) (d h : ℝ) (j : ℕ) : Continuous (arcLine m d h j) := by
  have pc (k : ℕ) : Continuous fun a : ℝ =>
      sectionPoly m (d/2*(1-a^2)-d*h^2/2) |d*h*a| k := by
    induction k with
    | zero => simp only [sectionPoly]; exact continuous_const
    | succ k ih => simp only [sectionPoly]; fun_prop
  unfold arcLine capSection
  exact Continuous.mul (by fun_prop) (pc j)

theorem arc_line_zero {d h a : ℝ} (hd : 0 < d) (hh : 0 ≤ h)
    (ha : 1-h ≤ |a|) (j : ℕ) : arcLine m d h j a = 0 := by
  have k : (d/2*(1-a^2)-d*h^2/2-|d*h*a|)/(d/2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [abs_mul,abs_of_nonneg (mul_nonneg hd.le hh)]
    have e : 1 ≤ (|a|+h)^2 := by nlinarith
    apply le_trans (b:=d/2*(1-(|a|+h)^2))
    · apply le_of_eq
      rw [add_sq,sq_abs]
      ring
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  simp only [arcLine,capSection,Real.sqrt_eq_zero_of_nonpos k,zero_pow (NeZero.ne m),zero_mul]

theorem arc_line_disk {d h t : ℝ} (hd : 0 < d) (lo : 0 ≤ h) (hi : h ≤ 1)
    (ht : t ∈ Icc 0 (arccos h)) (m j : ℕ) :
    arcLine m d h j (cos t-h) = disk m d h j t := by
  have ct : h ≤ cos t := (Real.cos_arccos (by linarith) hi) ▸
    Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (arccos_le_pi h) ht.2
  have st := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (arccos_le_pi h))
  unfold arcLine
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hd.le lo) (sub_nonneg.mpr ct)),
    show d/2*(1-(cos t-h)^2)-d*h^2/2 = arcA d h t by unfold arcA; ring]
  change capSection m _ (arcB d h t) _ _ = _
  have k : (arcA d h t - arcB d h t)/(d/2) = sin t^2 := by
    rw [div_eq_iff (by positivity)]
    linarith [arc_gap d h t]
  unfold capSection
  rw [k,Real.sqrt_sq st]
  rfl

theorem arc_change {d h : ℝ} (hd : 0 < d) (lo : 0 ≤ h) (hi : h ≤ 1) (j : ℕ) :
    (∫ a, arcLine m d h j a) =
      2 * ∫ t in (0:ℝ)..arccos h, sin t * disk m d h j t := by
  have hf := arc_line_continuous m d h j
  have e (a : ℝ) : arcLine m d h j (-a) = arcLine m d h j a := by
    simp [arcLine]
  rw [even_compact hf e (sub_nonneg.mpr hi) (fun a ha => arc_line_zero hd lo ha j)]
  congr 1
  have q := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=arccos h)
    (fun t _ => (Real.hasDerivAt_cos t).sub_const h) (continuous_sin.neg.continuousOn) hf
  simp only [Function.comp_apply,cos_zero,cos_arccos (by linarith) hi,sub_self,mul_neg,
    intervalIntegral.integral_neg] at q
  rw [intervalIntegral.integral_symm,← q,neg_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (arccos_nonneg h)]
  intro t ht
  dsimp only
  rw [arc_line_disk hd lo hi ht,mul_comm]
end PlaneWave
