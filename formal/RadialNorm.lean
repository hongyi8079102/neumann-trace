import RadialLimit

noncomputable section
namespace Upper
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 1100000

theorem angular_measurable (k : ℝ) : Measurable (angularFactor k) := by
  have m : StronglyMeasurable (Function.uncurry fun (a u : ℝ) =>
      (max 0 (1-a*u))^k * gammaRay k 1 u) := by
    unfold Function.uncurry gammaRay
    apply Measurable.stronglyMeasurable
    fun_prop
  exact (m.integral_prod_right (ν:=volume.restrict (Ioi (0:ℝ)))).measurable.div_const _

theorem radial_measurable (d : ℕ) (y : ℝ) : Measurable (radialG d y) := by
  unfold radialG
  apply Measurable.mul
  · unfold radiusProduct shellRadius
    fun_prop
  · exact (angular_measurable _).comp (show Measurable (angularScale d y) by
      unfold angularScale radiusProduct shellRadius; fun_prop)

theorem window_l1 {f : ℝ → ℝ} (hf : MemLp f 2 μ₁) :
    (∫ s, ‖f s‖ ∂μ₁) ≤ 4 * √(massSq f) := by
  have p : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have m : MemLp (fun _ : ℝ => (1:ℝ)) 2 μ₁ := memLp_const _
  have l := integral_mul_norm_le_Lp_mul_Lq p
    (show MemLp (fun _ : ℝ => (1:ℝ)) (ENNReal.ofReal 2) μ₁ by simpa using m)
    (show MemLp f (ENNReal.ofReal 2) μ₁ by simpa using hf)
  have e : (∫ _ : ℝ, (1:ℝ) ∂μ₁) = 16 := by
    simp [μ₁,window,Measure.real]
  simp only [norm_one,one_mul,one_pow,e,rpow_two,Real.norm_eq_abs,sq_abs,← sqrt_eq_rpow] at l
  rw [show √(16:ℝ) = 4 by rw [show (16:ℝ) = 4^2 by norm_num,sqrt_sq (by norm_num)]] at l
  simpa only [Real.norm_eq_abs,massSq] using l

theorem form_perturb {k m : Pair → ℝ} (hk : Continuous k) (hm : Measurable m)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ z ∈ window ×ˢ window, dist (k z) (m z) < δ)
    {f g : ℝ → ℝ} (hf : MemLp f 2 μ₁) (hg : MemLp g 2 μ₁) :
    |form m f g - form k f g| ≤ 16*δ * (√(massSq f)*√(massSq g)) := by
  have i := hf.integrable (by norm_num)
  have j := hg.integrable (by norm_num)
  have b : ∀ᵐ z ∂μ₂, ‖m z-k z‖ ≤ δ := by
    filter_upwards [window_ae] with z hz
    rw [← dist_eq_norm,dist_comm]
    exact (h z hz).le
  have v := (i.mul_prod j).bdd_mul' (c:=δ) (hm.sub hk.measurable).aestronglyMeasurable b
  have u := form_integrable hk i j
  have w : Integrable (fun z => m z * (f z.1 * g z.2)) μ₂ := by
    refine (v.add u).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply,sub_mul,sub_add_cancel]
  unfold form
  rw [← integral_sub w u,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i.norm.mul_prod j.norm).const_mul δ) ?_).trans ?_
  · filter_upwards [b] with z hz
    rw [← sub_mul,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right hz (by positivity)
  · rw [integral_const_mul,integral_prod_mul (fun s => ‖f s‖) (fun t => ‖g t‖)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (window_l1 hf) (window_l1 hg)
      (integral_nonneg fun _ => norm_nonneg _) (by positivity)) hd).trans_eq (by ring)

/-- The estimate is uniform over both unit balls, and also covers signed functions. -/
theorem radial_operator_limit {W : Pair → ℝ} (hw : Continuous W) {y : ℝ} (hy : 0 < y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ f g : ℝ → ℝ, MemLp f 2 μ₁ → MemLp g 2 μ₁ →
      |form (fun z => W z * radialG d y z) f g - form (fun z => W z * G y z) f g| ≤
        ε * (√(massSq f)*√(massSq g)) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (radial_uniform hw hy) (ε/16) (by positivity)]
    with d hd
  intro f g hf hg
  have c : Continuous (G y) := by unfold G; fun_prop
  simpa only [show 16*(ε/16) = ε by ring] using
    form_perturb (hw.mul c) (hw.measurable.mul (radial_measurable d y))
      (by positivity : 0 ≤ ε/16) hd hf hg

end Upper
