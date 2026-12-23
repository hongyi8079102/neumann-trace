import Domain
import Upper

/- The first reduction for the upper bound, including atomic and singular measures.
All quantities are at unit threshold. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real
open scoped RealInnerProductSpace NNReal ENNReal
set_option maxHeartbeats 1800000
variable {d : ℕ}

def deficit (p : E d) := 1-‖p‖^2
def positivePart (p : E d) := max (deficit p) 0
def positiveTrace (η : Measure (E d)) := ∫ p, positivePart p ∂η
def traceDensity (η : Measure (E d)) (p : E d) :=
  (positivePart p / positiveTrace η).toNNReal
def trimmed (η : Measure (E d)) :=
  η.withDensity (fun p => (traceDensity η p:ℝ≥0∞))

theorem part_integrable (η : Measure (E d)) [IsFiniteMeasure η] :
    Integrable positivePart η := by
  apply Integrable.of_bound (by unfold positivePart deficit; fun_prop) 1
  refine Filter.Eventually.of_forall fun x => ?_
  unfold positivePart
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _ : 0 ≤ max (deficit x) 0)]
  exact max_le (sub_le_self _ (sq_nonneg _)) zero_le_one

theorem trim_probability (η : Measure (E d)) [IsFiniteMeasure η]
    (hp : 0 < positiveTrace η) : IsProbabilityMeasure (trimmed η) := by
  have e (x : E d) : (traceDensity η x:ℝ≥0∞) = ENNReal.ofReal (positivePart x / positiveTrace η) :=
    by rw [ENNReal.coe_nnreal_eq,traceDensity,positivePart,Real.coe_toNNReal _
      (div_nonneg (le_max_right _ _) hp.le)]
  constructor
  unfold trimmed
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((part_integrable η).div_const _)
    (Filter.Eventually.of_forall fun x => div_nonneg (le_max_right _ _) hp.le),
    integral_div]
  change ENNReal.ofReal (positiveTrace η / positiveTrace η) = 1
  rw [div_self hp.ne',ENNReal.ofReal_one]

theorem trim_support (η : Measure (E d)) :
    ∀ᵐ p ∂trimmed η, ‖p‖ < 1 := by
  have m : Measurable (traceDensity η) := by unfold traceDensity positivePart deficit; fun_prop
  apply (ae_withDensity_iff m.coe_nnreal_ennreal).mpr
  refine Filter.Eventually.of_forall fun p hp => ?_
  by_contra! he
  have k : deficit p ≤ 0 := sub_nonpos.mpr (by nlinarith)
  exact hp (by simp [traceDensity,positivePart,max_eq_right k])

def side (p : E d) := (d:ℝ)*deficit p/2
def sep (p q : E d) := (d:ℝ)*‖p-q‖^2/4
def clipped (p q : E d) := Upper.K (max (3/20) (side p)) (max (3/20) (side q)) (sep p q)

theorem clip_point [NeZero d] (p q : E d) :
    positivePart p * positivePart q * clipped p q ≤ (1-⟪p,q⟫)^2 := by
  rcases le_or_gt (deficit p) 0 with hp|hp
  · simp only [positivePart,max_eq_right hp,zero_mul]; exact sq_nonneg _
  rcases le_or_gt (deficit q) 0 with hq|hq
  · simp only [positivePart,max_eq_right hq,mul_zero,zero_mul]; exact sq_nonneg _
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hs : 0 < side p := by unfold side; positivity
  have ht : 0 < side q := by unfold side; positivity
  have hy : 0 ≤ sep p q := by unfold sep; positivity
  simp only [positivePart,max_eq_left hp.le,max_eq_left hq.le]
  refine (mul_le_mul_of_nonneg_left (Upper.cutoff hs ht (by norm_num : (0:ℝ)<3/20) hy)
    (mul_nonneg hp.le hq.le)).trans (le_of_eq ?_)
  have e : side p + side q + 2*sep p q = (d:ℝ)*(1-⟪p,q⟫) := by
    unfold side sep deficit
    rw [norm_sub_sq_real]
    ring
  unfold Upper.K
  rw [e]
  unfold side
  field_simp
  ring

theorem square_integrable (σ η : Measure (E d)) [IsProbabilityMeasure σ] [IsFiniteMeasure η]
    (h : Integrable (fun p => ‖p‖^2) η) :
    Integrable (fun z => Complex.normSq (kernel σ z.1 z.2)) (η.prod η) := by
  have i : Integrable (fun p => 1+‖p‖^2) η := (integrable_const _).add h
  apply (i.mul_prod i).mono' (Complex.continuous_normSq.measurable.comp
    (kernel_measurable σ)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun z => ?_
  have b := norm_integral_le_of_norm_le_const (μ:=σ)
    (Filter.Eventually.of_forall (density_bound z.1 z.2))
  rw [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] at b
  simp only [Function.comp_apply,Function.uncurry]
  rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (by nlinarith [sq_nonneg (‖z.1‖-‖z.2‖)])

/-- For every input measure of positive trace and finite second moment, the
clipped probability energy is bounded above by the reciprocal trace ratio.
Multiplication by the Weyl term gives the normalization of Section 5.1. -/
theorem trim_energy [NeZero d] (σ η : Measure (E d))
    [IsProbabilityMeasure σ] [IsFiniteMeasure η]
    (h : Integrable (fun p => ‖p‖^2) η) (ht : 0 < ∫ p, deficit p ∂η) :
    IsProbabilityMeasure (trimmed η) ∧
    (∫ z, clipped z.1 z.2 * power σ (z.1-z.2) ∂(trimmed η).prod (trimmed η)) ≤
      (∫ z, Complex.normSq (kernel σ z.1 z.2) ∂η.prod η) / (∫ p, deficit p ∂η)^2 := by
  have le : (∫ p, deficit p ∂η) ≤ positiveTrace η :=
    integral_mono (show Integrable deficit η from (integrable_const _).sub h)
      (part_integrable η) (fun p => le_max_left _ _)
  have hp := ht.trans_le le
  refine ⟨trim_probability η hp,?_⟩
  let F := fun z : E d × E d => clipped z.1 z.2 * power σ (z.1-z.2)
  let W := fun z : E d × E d => (traceDensity η z.1:ℝ≥0∞) * (traceDensity η z.2:ℝ≥0∞)
  have m : Measurable (traceDensity η) := by unfold traceDensity positivePart deficit; fun_prop
  have mw : Measurable W :=
    (m.coe_nnreal_ennreal.comp measurable_fst).mul (m.coe_nnreal_ennreal.comp measurable_snd)
  have fin : ∀ᵐ z ∂η.prod η, W z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top
  have eq : (trimmed η).prod (trimmed η) = (η.prod η).withDensity W :=
    prod_withDensity m.coe_nnreal_ennreal m.coe_nnreal_ennreal
  have nonneg : 0 ≤ ∫ z, Complex.normSq (kernel σ z.1 z.2) ∂η.prod η :=
    integral_nonneg fun _ => Complex.normSq_nonneg _
  refine le_trans ?_ (div_le_div_of_nonneg_left nonneg (sq_pos_of_pos ht)
    (pow_le_pow_left₀ ht.le le 2))
  change (∫ z, F z ∂(trimmed η).prod (trimmed η)) ≤ _
  rw [eq,integral_withDensity_eq_integral_toReal_smul mw fin]
  by_cases hi : Integrable (fun z => (W z).toReal • F z) (η.prod η)
  · rw [← integral_div]
    apply integral_mono hi ((square_integrable σ η h).div_const _)
    intro z
    have e (p : E d) : (traceDensity η p:ℝ) = positivePart p / positiveTrace η :=
      Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) hp.le)
    simp only [W,ENNReal.toReal_mul,ENNReal.coe_toReal,smul_eq_mul,F,e,factor]
    have b := mul_le_mul_of_nonneg_right (clip_point z.1 z.2)
      (show 0 ≤ power σ (z.1-z.2) from Complex.normSq_nonneg _)
    calc
      _ = (positivePart z.1 * positivePart z.2 * clipped z.1 z.2 * power σ (z.1-z.2)) /
          (positiveTrace η)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right b (sq_nonneg _)
  · rw [integral_undef hi]
    exact div_nonneg nonneg (sq_nonneg _)
end PlaneWave
