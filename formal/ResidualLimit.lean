import LocalEnergy
import GaussSquare

noncomputable section
namespace PlaneWave
open MeasureTheory Filter Topology Heat
open scoped ENNReal
variable {d : ℕ} {f : E d → ℝ}
set_option maxHeartbeats 2400000

def sample (f : E d → ℝ) (b : ℝ) (n : ℕ) (p : E d × E d) : ℝ≥0∞ :=
  ENNReal.ofReal (residual b (width n) (f (p.1-width n • p.2)) (f p.1) (f (p.1+width n • p.2)))

theorem sample_meas (p : Profile f) (b : ℝ) (n : ℕ) : Measurable (sample f b n) := by
  have := p.meas
  unfold sample residual spread cost D center
  fun_prop

theorem centered_limit (df : Differentiable ℝ f) (x z : E d) :
    Tendsto (fun n => (f (x+width n • z)-f (x-width n • z))/(2*width n))
      atTop (𝓝 (fderiv ℝ f x z)) := by
  have h := (hasDerivAt_id' (0:ℝ)).smul_const z
  have a : HasDerivAt (fun t : ℝ => x+t • z) z 0 := by simpa using h.const_add x
  have c : HasDerivAt (fun t : ℝ => x-t • z) (-z) 0 := by simpa using h.const_sub x
  have i : HasDerivAt (fun t : ℝ => f (x+t • z)) (fderiv ℝ f x z) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using (df x).hasFDerivAt) a
  have j : HasDerivAt (fun t : ℝ => f (x-t • z)) (fderiv ℝ f x (-z)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using (df x).hasFDerivAt) c
  have w : Tendsto width atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (show 0 < width n by unfold width; positivity).ne'⟩
  have q := (hasDerivAt_iff_tendsto_slope_zero.mp ((i.sub j).div_const 2)).comp w
  simp only [Function.comp_def,Pi.sub_apply,zero_add,zero_smul,add_zero,sub_zero,
    sub_self,zero_div,map_neg,sub_neg_eq_add,add_self_div_two,smul_eq_mul] at q
  apply q.congr'
  exact Eventually.of_forall fun n => by ring

theorem sample_limit (df : Differentiable ℝ f) (b : ℝ) (x z : E d) (p : 0 < D (f x)) :
    Tendsto (fun n => sample f b n (x,z)) atTop
      (𝓝 (ENNReal.ofReal (squareTest b (D (f x)) (fderiv ℝ f x z)))) := by
  have h : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have w : Tendsto (fun n => width n • z) atTop (𝓝 0) := by simpa using h.smul_const z
  have r := (df x).continuousAt.tendsto.comp (show Tendsto (fun n => x+width n • z)
    atTop (𝓝 x) by simpa using (tendsto_const_nhds (x:=x)).add w)
  have l := (df x).continuousAt.tendsto.comp (show Tendsto (fun n => x-width n • z)
    atTop (𝓝 x) by simpa using (tendsto_const_nhds (x:=x)).sub w)
  have m : Tendsto (fun n => D (center (f (x-width n • z)) (f x) (f (x+width n • z))))
      atTop (𝓝 (D (f x))) := by
    have e : Continuous (fun q : ℝ × ℝ => D (center q.1 (f x) q.2)) := by unfold D center; fun_prop
    simpa [Function.comp_def,show center (f x) (f x) (f x) = f x by unfold center; ring]
      using e.continuousAt.tendsto.comp (l.prodMk_nhds r)
  have j : Tendsto (fun n => spread (f (x-width n • z)) (f x) (f (x+width n • z)))
      atTop (𝓝 (D (f x))) := by
    have e : Continuous (fun q : ℝ × ℝ => spread q.1 (f x) q.2) := by unfold spread D; fun_prop
    simpa [Function.comp_def,show spread (f x) (f x) (f x) = D (f x) by unfold spread; ring]
      using e.continuousAt.tendsto.comp (l.prodMk_nhds r)
  have a := centered_limit df x z
  apply ENNReal.tendsto_ofReal
  apply ((((a.pow 4).div m p.ne').sub ((a.pow 2).const_mul (6*b))).add
    (j.const_mul (9*b^2))).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Pi.div_apply,residual,cost]
  ring

theorem sample_lower (df : Differentiable ℝ f) (lam b : ℝ) (x : E d) :
    ENNReal.ofReal (6*b^2*D (f x)) ≤
      ∫⁻ z, liminf (fun n => sample f b n (x,z)) atTop ∂noise d lam 1 := by
  by_cases p : 0 < D (f x)
  · let ξ := (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ f x)
    refine (square_direction ξ lam b p).trans (lintegral_mono fun z => ?_)
    rw [(sample_limit df b x z p).liminf_eq]
    simp only [angle,ξ,InnerProductSpace.toDual_symm_apply,le_refl]
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp p))]
    exact zero_le _

theorem integrated_pos (p : Profile f) (b t : ℝ) (h : E d) : 0 ≤ integrated f b t h :=
  (integral_nonneg (fun x => residual_pos (p.range (x-h)) (p.range x) (p.range (x+h)) b t)).trans
    (local_upper p b t h).2

theorem residual_fatou (p : Profile f) (df : Differentiable ℝ f) (lam b L : ℝ)
    (i : ∀ t : ℝ, Integrable (fun z => integrated f b t (t • z)) (noise d lam 1))
    (h : Tendsto (fun n => ∫ z, integrated f b (width n) (width n • z) ∂noise d lam 1)
      atTop (𝓝 L)) : 6*b^2*deficitMass f ≤ L := by
  have pos (t : ℝ) : 0 ≤ ∫ z, integrated f b t (t • z) ∂noise d lam 1 :=
    integral_nonneg fun z => integrated_pos p b t (t • z)
  have pl : 0 ≤ L := ge_of_tendsto (x:=(atTop : Filter ℕ)) h (Eventually.of_forall fun n => pos (width n))
  apply (ENNReal.ofReal_le_ofReal_iff pl).mp
  have m := sample_meas p b
  have F := lintegral_liminf_le (μ:=volume.prod (noise d lam 1)) m
  have r := ENNReal.tendsto_ofReal h
  refine le_trans ?_ (F.trans ?_)
  · rw [lintegral_prod _ (Measurable.liminf m).aemeasurable]
    unfold deficitMass
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      ((deficit_integrable p).const_mul (6*b^2)) (Eventually.of_forall fun x =>
        mul_nonneg (by positivity) (mul_nonneg (p.range x).1 (sub_nonneg.mpr (p.range x).2)))]
    exact lintegral_mono fun x => sample_lower df lam b x
  · rw [← r.liminf_eq]
    refine liminf_le_liminf ?_
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [lintegral_prod_symm _ (m n).aemeasurable,ofReal_integral_eq_lintegral_ofReal
      (i _) (Eventually.of_forall fun z => integrated_pos p b (width n) (width n • z))]
    apply lintegral_mono
    intro z
    obtain ⟨j,q⟩ := local_upper p b (width n) (width n • z)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal q)
    rw [ofReal_integral_eq_lintegral_ofReal j (Eventually.of_forall fun x =>
      residual_pos (p.range (x-width n • z)) (p.range x) (p.range (x+width n • z)) b (width n))]
    exact le_rfl
end PlaneWave
