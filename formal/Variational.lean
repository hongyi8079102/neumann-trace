import Trial

/-! From positive wave trials to an injective family on a finite-measure set.
The final comparison accepts a low-mode coordinate map with a Rayleigh bound
on its kernel. It does not assert spectral completeness of the Neumann form. -/
noncomputable section
namespace PlaneWave
open Matrix MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 650000
variable {d n r N : ℕ}

def family (v : Fin n → E d) (B : Matrix (Fin n) (Fin r) ℂ) :
    (Fin r → ℂ) →ₗ[ℂ] (E d → ℂ) where
  toFun z := trial v (B *ᵥ z)
  map_add' z w := by
    funext x
    simp only [trial, mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a z := by
    funext x
    simp only [trial,mulVec_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum]

theorem smooth_wave (p : E d) : ContDiff ℝ ∞ (wave p) := by
  have h : ContDiff ℝ ∞ (fun x : E d => ⟪p,x⟫) :=
    ContDiff.inner ℝ contDiff_const contDiff_id
  have c : ContDiff ℝ ∞ (fun x : E d => (⟪p,x⟫ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h
  exact (c.mul contDiff_const).cexp

theorem smooth_trial (v : Fin n → E d) (c : Fin n → ℂ) : ContDiff ℝ ∞ (trial v c) :=
  ContDiff.sum (f:=fun i x => c i * wave (v i) x) (fun i _ => contDiff_const.mul (smooth_wave (v i)))

theorem nonzero_ae_class (μ : Measure (E d)) {f : E d → ℂ}
    (h : 0 < energy μ f) : ¬ (f =ᵐ[μ] 0) := by
  intro hzero
  apply (not_le.mpr h)
  apply integral_nonpos_of_ae
  filter_upwards [hzero] with x hx
  simp only [Pi.zero_apply] at hx ⊢
  rw [hx,map_zero]
  exact sub_nonpos.mpr (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem independent_ae (μ : Measure (E d)) (T : (Fin r → ℂ) →ₗ[ℂ] (E d → ℂ))
    (pos : ∀ z, z ≠ 0 → 0 < energy μ (T z)) {z w : Fin r → ℂ}
    (h : T z =ᵐ[μ] T w) : z = w := by
  by_contra hne
  apply nonzero_ae_class μ (pos (z-w) (sub_ne_zero.mpr hne))
  rw [map_sub]
  exact (h.sub Filter.EventuallyEq.rfl).trans (by rw [sub_self])

theorem unnormalize (μ : Measure (E d)) {Ω : Set (E d)}
    (h0 : μ Ω ≠ 0) (hf : μ Ω ≠ ⊤) (f : E d → ℂ) :
    0 < energy (ProbabilityTheory.cond μ Ω) f ↔ 0 < energy (μ.restrict Ω) f := by
  unfold energy ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (ENNReal.toReal_pos h0 hf))

theorem on_set (μ : Measure (E d)) {Ω : Set (E d)} (h0 : μ Ω ≠ 0) (hf : μ Ω ≠ ⊤)
    {k : ℕ} (ht : TrialAbove (ProbabilityTheory.cond μ Ω) k) :
    ∃ (s : ℕ) (T : (Fin s → ℂ) →ₗ[ℂ] (E d → ℂ)), k < s ∧
      (∀ z, ContDiff ℝ ∞ (T z)) ∧
      (∀ z, z ≠ 0 → 0 < energy (μ.restrict Ω) (T z)) ∧
      ∀ z w, T z =ᵐ[μ.restrict Ω] T w → z = w := by
  obtain ⟨l,s,v,B,hs,hB⟩ := ht
  have pos (z) (hz : z ≠ 0) : 0 < energy (μ.restrict Ω) (family v B z) :=
    (unnormalize μ h0 hf _).mp (hB z hz)
  exact ⟨s, family v B, hs, (fun z => smooth_trial v (B *ᵥ z)), pos,
    fun _ _ h => independent_ae _ _ pos h⟩

/-- A variational dimension inequality from coordinates of the low modes. -/
theorem dimension_bound {μ : Measure (E d)}
    (T : (Fin r → ℂ) →ₗ[ℂ] (E d → ℂ)) (pos : ∀ z, z ≠ 0 → 0 < energy μ (T z))
    (P : (Fin r → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (high : ∀ z, P z = 0 → energy μ (T z) ≤ 0) : r ≤ N := by
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra h
    exact (not_le.mpr (pos z h)) (high z hz)
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective inj
end PlaneWave
