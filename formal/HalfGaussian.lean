import RadialForm

noncomputable section
namespace Upper
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 2500000

def halfSq (y v : ℝ) := (max 0 v)^2 * exp (-(1/(4*y))*v^2)

theorem half_integral {y : ℝ} (hy : 0 < y) :
    (∫ v, halfSq y v) = 2*y*(√π*√y) := by
  let a := √(2*y)
  have ha : 0 < a := by unfold a; positivity
  have ea : a^2 = 2*y := sq_sqrt (by positivity)
  let f := fun v : ℝ => v/a
  have d (v : ℝ) : HasDerivAt f (1/a) v := (hasDerivAt_id' v).div_const _
  have j : InjOn f (Ioi 0) := fun _ _ _ _ h => (div_left_inj' ha.ne').mp h
  have i : f '' Ioi 0 = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact div_pos (mem_Ioi.mp hw) ha
    · intro hv
      exact ⟨v*a,mul_pos (mem_Ioi.mp hv) ha,mul_div_cancel_right₀ _ ha.ne'⟩
  have e (k : ℕ) : PlaneWave.tailMoment k 0 =
      ∫ v in Ioi (0:ℝ), (1/a) * PlaneWave.tailTerm k 0 (f v) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun v _ => (d v).hasDerivWithinAt) j (PlaneWave.tailTerm k 0)
    rw [i] at h
    simpa only [PlaneWave.tailMoment,abs_of_pos (by positivity : 0 < 1/a),smul_eq_mul] using h
  have r := PlaneWave.tail_recurrence 1 (le_refl (0:ℝ))
  norm_num at r
  rw [e 2,e 0] at r
  have ii : halfSq y = (Ioi (0:ℝ)).indicator (fun v => v^2*exp (-(1/(4*y))*v^2)) := by
    funext v
    rcases lt_or_ge 0 v with h|h
    · simp [halfSq,h,max_eq_right h.le]
    · simp [halfSq,max_eq_left h,not_lt.mpr h]
  rw [ii,integral_indicator measurableSet_Ioi]
  have ex (v : ℝ) : -(f v)^2/2-0*f v = -(1/(4*y))*v^2 := by
    unfold f
    rw [div_pow,ea]
    rw [zero_mul,sub_zero]; ring_nf
  calc
    _ = a^3 * ∫ v in Ioi (0:ℝ), 1/a * PlaneWave.tailTerm 2 0 (f v) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      simp only [PlaneWave.tailTerm,ex,f]
      field_simp; ring
    _ = a^2 * ∫ v in Ioi (0:ℝ), exp (-(1/(4*y))*v^2) := by
      rw [r,← integral_const_mul,← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      simp only [PlaneWave.tailTerm,ex,pow_zero,one_mul]
      field_simp; ring
    _ = _ := by
      rw [ea,integral_gaussian_Ioi,show π/(1/(4*y))=π*(4*y) by rw [div_eq_mul_inv,one_div,inv_inv],sqrt_mul pi_pos.le,sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      rw [show √(4:ℝ) = 2 by rw [sqrt_eq_iff_eq_sq] <;> norm_num]
      ring

theorem half_shift {y : ℝ} (hy : 0 < y) (t : ℝ) :
    (∫ s, halfSq y (s-t) ∂μ₁) ≤ 2*y*(√π*√y) := by
  have h := (integral_sub_right_eq_self (μ:=volume) (halfSq y) t).trans (half_integral hy)
  have i : Integrable (fun x => halfSq y (x-t)) := by
    by_contra hi
    rw [integral_undef hi] at h
    exact (show 0 < 2*y*(√π*√y) by positivity).ne h
  exact (setIntegral_le_integral i (Eventually.of_forall fun x => by unfold halfSq; positivity)).trans_eq h

theorem floor_integral : (∫ t, 1/(floorS t)^2 ∂μ₁) ≤ 2/(3/20) := by
  let c := (3:ℝ)/20
  have hc : 0 < c := by norm_num [c]
  have ic : Continuous (fun t => 1/(floorS t)^2) := by
    unfold floorS; fun_prop (disch := intros; exact pow_ne_zero _ (floor_pos _).ne')
  have e : window = Icc 0 c ∪ Ioc c 16 := (Icc_union_Ioc_eq_Icc hc.le (by norm_num [c])).symm
  unfold μ₁
  rw [e,setIntegral_union (show Disjoint (Icc (0:ℝ) c) (Ioc c 16) from disjoint_left.mpr fun _ h k => (not_lt.mpr h.2) k.1) measurableSet_Ioc
    (ic.continuousOn.integrableOn_compact isCompact_Icc)
    (ic.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)]
  have b : (∫ t in Icc 0 c, 1/floorS t^2) = 1/c := by
    rw [setIntegral_congr_fun measurableSet_Icc (g:=fun _ => 1/c^2)
      (fun t ht => by rw [floorS,max_eq_left ht.2]),setIntegral_const]
    simp only [smul_eq_mul,Real.volume_real_Icc,sub_zero,max_eq_left hc.le]
    field_simp;ring
  rw [b]
  have hp : (-2:ℝ) < -1 := by norm_num
  have sq (x : ℝ) : x^(-2:ℝ) = (x^2)⁻¹ := by
    rw [show (-2:ℝ) = -(↑(2:ℕ):ℝ) by norm_num, rpow_neg_natCast, zpow_neg, zpow_natCast]
  have a := setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt hp hc)
    (Eventually.of_forall fun x => by simp only [Pi.zero_apply,sq]; positivity)
    (show Ioc c 16 ≤ᵐ[volume] Ioi c from Eventually.of_forall fun _ h => h.1)
  rw [integral_Ioi_rpow_of_lt hp hc, show (-2:ℝ)+1 = -1 by norm_num,rpow_neg_one] at a
  rw [setIntegral_congr_fun measurableSet_Ioc (g:=fun t => t^(-2:ℝ))
    (fun t ht => by simp only [floorS,max_eq_right (show (3:ℝ)/20 ≤ t from ht.1.le),sq,one_div])]
  unfold c at *
  linarith
end Upper
