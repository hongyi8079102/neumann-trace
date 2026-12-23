import Moments

noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter Topology
variable {d : ℕ}
set_option maxHeartbeats 1800000

def diffExp (s y : ℝ) := (1-exp (-s*y))/s
def diffSq (s y : ℝ) := diffExp s y ^ 2 * ((exp (-s*y))^2 + 2*exp (-s*y) + 3)/6

theorem diff_exp_limit (y : ℝ) : Tendsto (fun s => diffExp s y) (𝓝[>] 0) (𝓝 y) := by
  have h := ((((hasDerivAt_id' (0:ℝ)).neg.mul_const y).exp).const_sub 1)
  have k := (hasDerivAt_iff_tendsto_slope_zero.mp h).mono_left (nhdsGT_le_nhdsNE 0)
  simpa [diffExp,smul_eq_mul,div_eq_inv_mul] using k

theorem diff_sq_limit (y : ℝ) : Tendsto (fun s => diffSq s y) (𝓝[>] 0) (𝓝 (y^2)) := by
  have e : Tendsto (fun s => exp (-s*y)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h.neg.mul_const y).rexp
  have q := (((diff_exp_limit y).pow 2).mul (((e.pow 2).add (e.const_mul 2)).add_const 3)).div_const 6
  norm_num [diffSq] at q ⊢
  exact q

theorem diff_bounds {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    diffExp s y ∈ Set.Icc (0:ℝ) y ∧ diffSq s y ∈ Set.Icc (0:ℝ) (y^2) := by
  have h := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hy)
  have l : 0 ≤ diffExp s y := div_nonneg (sub_nonneg.mpr h) hs.le
  have u : diffExp s y ≤ y := (div_le_iff₀ hs).mpr (by linarith only [add_one_le_exp (-s*y)])
  refine ⟨⟨l,u⟩,by unfold diffSq; positivity,?_⟩
  unfold diffSq
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<6)]
  apply mul_le_mul (pow_le_pow_left₀ l u 2) _ (by positivity) (by positivity)
  nlinarith only [h,exp_pos (-s*y)]

variable (Ω : Set (E d)) [IsProbabilityMeasure (law Ω)] {lam a : ℝ}

theorem moment_limit (hl : 0 < lam) (ha : 0 < a) (j : ℕ) (F : ℝ → ℝ → ℝ)
    (m : ∀ s, Measurable (F s))
    (b : ∀ s y, 0 < s → 0 ≤ y → F s y ∈ Set.Icc (0:ℝ) (y^j))
    (c : ∀ y, Tendsto (fun s => F s y) (𝓝[>] 0) (𝓝 (y^j))) :
    Tendsto (fun s => ∫ ξ, F s (radial lam ξ)*exp (-a*radial lam ξ) ∂law Ω)
      (𝓝[>] 0) (𝓝 (moment Ω lam a j)) := by
  refine tendsto_integral_filter_of_dominated_convergence (term lam a j)
    (Eventually.of_forall fun s => ((m s |>.comp (by unfold radial; fun_prop)).mul
      (by unfold radial; fun_prop)).aestronglyMeasurable) ?_ (term_integrable Ω hl ha j)
    (Eventually.of_forall fun ξ => (c _).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine Eventually.of_forall fun ξ => ?_
  have t := b s (radial lam ξ) hs (by unfold radial; positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg t.1 (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right t.2 (exp_pos _).le

theorem loss_limit (hl : 0 < lam) (ha : 0 < a) :
    Tendsto (fun s => (moment Ω lam a 0 - moment Ω lam (a+s) 0)/s)
      (𝓝[>] 0) (𝓝 (moment Ω lam a 1)) := by
  have t := moment_limit Ω hl ha 1 diffExp (fun s => by unfold diffExp; fun_prop)
    (fun _ _ hs hy => by simpa using (diff_bounds hs hy).1)
    (fun y => by simpa using diff_exp_limit y)
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 0 < s := hs
  unfold moment
  rw [← integral_sub (term_integrable Ω hl ha 0) (term_integrable Ω hl (add_pos ha h) 0),
      ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  simp only [term,diffExp,pow_zero,one_mul,neg_add,add_mul,exp_add]
  ring

theorem curvature_limit (hl : 0 < lam) (ha : 0 < a) :
    Tendsto (fun s => (6*moment Ω lam a 0 - 8*moment Ω lam (a+s) 0 +
      2*moment Ω lam (a+4*s) 0)/(12*s^2))
      (𝓝[>] 0) (𝓝 (moment Ω lam a 2)) := by
  have t := moment_limit Ω hl ha 2 diffSq (fun s => by unfold diffSq diffExp; fun_prop)
    (fun _ _ hs hy => (diff_bounds hs hy).2) diff_sq_limit
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 0 < s := hs
  have i := (term_integrable Ω hl ha 0).const_mul 6
  have j := (term_integrable Ω hl (add_pos ha h) 0).const_mul 8
  have k := (term_integrable Ω hl (show 0 < a+4*s by positivity) 0).const_mul 2
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_sub i j]
  erw [← integral_add (i.sub j) k]
  simp only [Pi.sub_apply]
  rw [← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  have e (y : ℝ) : exp (-(a+4*s)*y) = exp (-a*y)*(exp (-s*y))^4 := by
    rw [← exp_nat_mul,← exp_add]; norm_num; ring_nf
  have g (y : ℝ) : exp (-(a+s)*y) = exp (-a*y)*exp (-s*y) := by
    rw [← exp_add]; ring_nf
  simp only [term,diffSq,diffExp,pow_zero,one_mul,e,g]
  ring
end PlaneWave
