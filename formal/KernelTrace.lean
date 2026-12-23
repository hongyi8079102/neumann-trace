import FiniteTrace
import Sampling

/-! An integral kernel bound proved using finite positive trial spaces.
The averaging measure can have atoms. There is no infinite-dimensional
spectral theorem or asymptotic sampling assumption among the hypotheses. -/
noncomputable section
namespace KernelTrace
open Matrix MeasureTheory FiniteTrace
open scoped ComplexOrder
set_option maxHeartbeats 3500000
variable {X : Type*}

def gram (A : X → X → ℂ) {n : ℕ} (p : Fin n → X) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => A (p i) (p j))

def HasTrial (A : X → X → ℂ) (r : ℕ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → X) (B : Matrix (Fin n) (Fin r) ℂ),
    (Bᴴ * gram A p * B).PosDef

variable [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
def traceMean (A : X → X → ℂ) : ℝ := ∫ x, (A x x).re ∂μ
def squareMean (A : X → X → ℂ) : ℝ := ∫ x, ∫ y, Complex.normSq (A x y) ∂μ ∂μ

theorem minorant {A : X → X → ℂ} (hm : Measurable (Function.uncurry A))
    (hs : ∀ x y, star (A y x) = A x y)
    {L : ℝ} (hL : ∀ x y, ‖A x y‖ ≤ L)
    {N : ℕ} (count : ∀ r, HasTrial A r → r ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    2*t*traceMean μ A - t^2*squareMean μ A ≤ N := by
  let K := fun x y => Complex.normSq (A x y)
  have hi : Measurable (Function.uncurry K) :=
    Complex.continuous_normSq.measurable.comp hm
  have ha : Integrable (fun x => (A x x).re) μ := by
    apply Integrable.of_bound
      (Complex.continuous_re.measurable.comp
        (hm.comp (measurable_id.prodMk measurable_id))).aestronglyMeasurable L
    exact Filter.Eventually.of_forall (fun x =>
      (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (hL x x)))
  have kbound (x y : X) : ‖K x y‖ ≤ L^2 := by
    unfold K
    rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL x y) 2
  have hd : Integrable (fun x => K x x) μ := Integrable.of_bound
    (hi.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable (L^2)
    (Filter.Eventually.of_forall (fun x => kbound x x))
  have hk (x : X) : Integrable (K x) μ :=
    Integrable.of_bound (hi.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (L^2) (Filter.Eventually.of_forall (kbound x))
  have hp : Integrable (Function.uncurry K) (μ.prod μ) :=
    Integrable.of_bound hi.aestronglyMeasurable (L^2)
      (Filter.Eventually.of_forall (fun z => kbound z.1 z.2))
  have symm (x y : X) : K x y = K y x := by
    unfold K
    rw [← hs x y,Complex.star_def,Complex.normSq_conj]
  refine Sampling.continuum μ ha symm hk hd hp.integral_prod_left ?_ t ht
  intro n z s hpos
  have hh : (gram A z).IsHermitian := Matrix.IsHermitian.ext (fun i j => hs (z i) (z j))
  exact FiniteTrace.minorant hh (fun r B hB => count r ⟨n,z,B,hB⟩) hpos

theorem ratio {A : X → X → ℂ} (hm : Measurable (Function.uncurry A))
    (hs : ∀ x y, star (A y x) = A x y) {L : ℝ} (hL : ∀ x y, ‖A x y‖ ≤ L)
    {N : ℕ} (count : ∀ r, HasTrial A r → r ≤ N) (ht : 0 < traceMean μ A) :
    0 < squareMean μ A ∧ (traceMean μ A)^2 ≤ N * squareMean μ A := by
  have hp : 0 < squareMean μ A := by
    by_contra! hz
    let t := ((N:ℝ)+1) / traceMean μ A
    have eq : t * traceMean μ A = N+1 := div_mul_cancel₀ _ ht.ne'
    have h := minorant μ hm hs hL count (show 0 ≤ t by unfold t; positivity)
    linarith only [h,eq,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hz,Nat.cast_nonneg (α:=ℝ) N]
  have h := minorant μ hm hs hL count (show 0 ≤ traceMean μ A / squareMean μ A by positivity)
  have opt (a b : ℝ) (hb : 0 < b) : 2*(a/b)*a-(a/b)^2*b = a^2/b := by
    field_simp
    ring
  rw [opt _ _ hp] at h
  exact ⟨hp, (div_le_iff₀ hp).mp h⟩

theorem extract {A : X → X → ℂ} (hm : Measurable (Function.uncurry A))
    (hs : ∀ x y, star (A y x) = A x y) {L : ℝ} (hL : ∀ x y, ‖A x y‖ ≤ L)
    (ht : 0 < traceMean μ A) {k : ℕ} (hk : k * squareMean μ A < (traceMean μ A)^2) :
    ∃ r, k < r ∧ HasTrial A r := by
  by_contra! hn
  have h := ratio μ hm hs hL (N:=k) (fun r h => le_of_not_gt (fun hr => hn r hr h)) ht
  exact (not_lt_of_ge h.2) hk
end KernelTrace
