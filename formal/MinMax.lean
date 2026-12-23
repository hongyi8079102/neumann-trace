import Target

noncomputable section
namespace PlaneWave
open MeasureTheory Metric Module
open scoped ENNReal InnerProductSpace
variable {d n : ℕ} {Ω : Set (E d)} {R : ℝ}
set_option maxHeartbeats 1500000

theorem dirichlet_scale (G : Fin d → Coeff n →ₗ[ℂ] State Ω) (c : ℂ) (z : Coeff n) :
    dirichlet (fun j => G j (c • z)) = ‖c‖^2 * dirichlet (fun j => G j z) := by
  simp only [dirichlet,map_smul,norm_smul,mul_pow,Finset.mul_sum]

/-- Compactness of the coefficient sphere upgrades pointwise strictness to
one uniform Rayleigh bound strictly below the threshold. -/
theorem uniform_bound (hn : 0 < n) (T : Coeff n →ₗ[ℂ] State Ω)
    (G : Fin d → Coeff n →ₗ[ℂ] State Ω)
    (hw : ∀ z, WeakGradient Ω (T z) (fun j => G j z))
    (h : ∀ z, z ≠ 0 → dirichlet (fun j => G j z) < R^2 * ‖T z‖^2) :
    ∃ b < R^2, RayleighBound Ω n b := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let Q (z : Coeff n) := dirichlet (fun j => G j z) / ‖T z‖^2
  have nz (z) (hz : z ≠ 0) : T z ≠ 0 := by
    intro e
    have p := h z hz
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at p
    exact p.not_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ne (z : Coeff n) (hz : z ∈ sphere (0 : Coeff n) 1) : z ≠ 0 := by
    intro e
    simp [e] at hz
  have cont : ContinuousOn Q (sphere 0 1) :=
    (continuous_finset_sum _ (fun j _ =>
      ((G j).continuous_of_finiteDimensional.norm.pow 2))).continuousOn.div
      (T.continuous_of_finiteDimensional.norm.pow 2).continuousOn
      (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (nz z (ne z hz))))
  obtain ⟨w,hw',hm⟩ := (isCompact_sphere (0 : Coeff n) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) cont
  refine ⟨Q w,(div_lt_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (nz w (ne w hw'))))).mpr (h w (ne w hw')),T,G,hw,?_⟩
  intro z hz
  have hp := norm_pos_iff.mpr hz
  let c : ℂ := ↑(‖z‖⁻¹)
  have hc : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have hs : c • z ∈ sphere (0 : Coeff n) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,hc,inv_mul_cancel₀ hp.ne']
  have l := hm hs
  change dirichlet (fun j => G j (c • z)) / ‖T (c • z)‖^2 ≤ Q w at l
  rw [dirichlet_scale,map_smul,norm_smul,mul_pow,mul_div_mul_left _ _
    (pow_ne_zero 2 (show ‖c‖ ≠ 0 by rw [hc]; positivity))] at l
  exact ⟨nz z hz,(div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (nz z hz)))).mp l⟩

theorem below_iff (hr : 0 < R) (k : ℕ) :
    k ∈ below Ω R ↔ ∃ (n : ℕ) (b : ℝ), k < n ∧ RayleighBound Ω n b ∧ b < R^2 := by
  unfold below neumannLevel
  rw [Set.mem_setOf_eq,sInf_lt_iff]
  constructor
  · rintro ⟨_,⟨n,b,hn,hb,rfl⟩,h⟩
    exact ⟨n,b,hn,hb,(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h⟩
  · rintro ⟨n,b,hn,hb,h⟩
    exact ⟨_,⟨n,b,hn,hb,rfl⟩,(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h⟩

/-- A finite 1-net for the image of an H¹ ball gives an injective
linear map from every low-energy subspace into a fixed finite space. -/
theorem finite_below (hc : CompactH1 Ω) (hr : 0 < R) : (below Ω R).Finite := by
  obtain ⟨s,_,hs,cover⟩ := (hc (1+R^2)).finite_cover_balls zero_lt_one
  letI := hs.fintype
  apply (Set.finite_Iio (Fintype.card s)).subset
  intro k hk
  obtain ⟨m,b,hm,⟨T,G,hw,h⟩,hb⟩ := (below_iff hr k).mp hk
  let P : Coeff m →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun i => ((innerSL ℂ (i : State Ω)).toLinearMap.comp T)
  have inj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra hne
    have hp := norm_pos_iff.mpr (h z hne).1
    let c : ℂ := ↑(‖T z‖⁻¹)
    have hu : ‖T (c • z)‖ = 1 := by
      rw [map_smul,norm_smul,show ‖c‖ = ‖T z‖⁻¹ by simp [c],inv_mul_cancel₀ hp.ne']
    have e := (h (c • z) (smul_ne_zero (show c ≠ 0 by exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hp.ne')) hne)).2
    rw [hu,one_pow,mul_one] at e
    have a : T (c • z) ∈ {u : State Ω | ∃ g, WeakGradient Ω u g ∧
        ‖u‖^2 + dirichlet g ≤ 1+R^2} := by
      refine ⟨_,hw _,?_⟩
      rw [hu,one_pow]
      exact add_le_add_left (e.trans hb.le) _
    obtain ⟨x,hx,hd⟩ := Set.mem_iUnion₂.mp (cover (subset_closure a))
    have ort : ⟪x,T (c • z)⟫_ℂ = 0 := by
      change P (c • z) ⟨x,hx⟩ = 0
      rw [map_smul,hz,smul_zero,Pi.zero_apply]
    rw [mem_ball,dist_comm,dist_eq_norm] at hd
    have q := norm_sub_sq (𝕜:=ℂ) x (T (c • z))
    rw [ort,map_zero,hu] at q
    nlinarith [norm_nonneg (x-T (c • z)),sq_nonneg ‖x‖]
  have dim : m ≤ Fintype.card s := by
    simpa only [finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective inj
  exact hm.trans_le dim

theorem count_bound (hc : CompactH1 Ω) (hr : 0 < R) {b : ℝ}
    (hb : b < R^2) (h : RayleighBound Ω n b) : n ≤ neumannCount Ω R := by
  have sub : ↑(Finset.range n) ⊆ below Ω R :=
    fun k hk => (below_iff hr k).mpr ⟨n,b,Finset.mem_range.mp hk,h,hb⟩
  simpa only [Set.ncard_coe_finset,Finset.card_range] using
    Set.ncard_le_ncard sub (finite_below hc hr)
end PlaneWave
