import HalfChord
noncomputable section
namespace Rellich
open PlaneWave MeasureTheory Set Real Filter
set_option maxHeartbeats 1600000
variable {d : ℕ} {V : Set (E d)} {G : E d → ℝ}

theorem on_bounded {X : Type} [NormedAddCommGroup X]
    [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {S : Set X} (h : Bornology.IsBounded S)
    {f : X → ℝ} (c : Continuous f) : Integrable f (μ.restrict S) :=
  (c.continuousOn.integrableOn_compact h.isCompact_closure).mono_set subset_closure

theorem cost_cont (c : Continuous G) : Continuous (Function.uncurry (cost G)) := by
  change Continuous (fun z : E d × E d => ∫ t in Icc (0:ℝ) 1, G (path z.1 z.2 t))
  exact continuous_parametric_integral_of_continuous
    (by unfold Function.uncurry path step;fun_prop) isCompact_Icc

theorem cost_pos (n : ∀ x, 0 ≤ G x) (x y : E d) : 0 ≤ cost G x y :=
  integral_nonneg fun _ => n _

theorem slice_le (n : ∀ x, 0 ≤ G x) (i : Integrable G)
    (y : E d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x in V, G (path x y t)) ≤ 2^d * ∫ x, G x := by
  have p : 0 < 1-t/2 := by linarith [ht.2]
  have j := (i.comp_add_right ((t/2) • y)).comp_smul p.ne'
  simp_rw [path_eq]
  refine (setIntegral_le_integral j (Eventually.of_forall fun _ => n _)).trans ?_
  rw [Measure.integral_comp_smul_of_nonneg _ (fun z => G (z+(t/2) • y)) _ (hR:=p.le),
    finrank_euclideanSpace_fin,integral_add_right_eq_self,smul_eq_mul,← inv_pow]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg n)
  exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ p).mpr (by linarith [ht.2])) _

theorem sweep (h : Bornology.IsBounded V) (c : Continuous G)
    (n : ∀ x, 0 ≤ G x) (i : Integrable G) (y : E d) :
    (∫ x in V, cost G x y) ≤ 2^d * ∫ x, G x := by
  have j : Integrable (Function.uncurry fun x t => G (path x y t))
      ((volume.restrict V).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact on_bounded (h.prod isCompact_Icc.isBounded) (by unfold Function.uncurry path step;fun_prop)
  unfold cost
  rw [integral_integral_swap j]
  refine (integral_mono_ae j.integral_prod_right (integrable_const (2^d * ∫ x, G x))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ ht => slice_le n i y ht)).trans ?_
  simp [Measure.real]

theorem cost_total (h : Bornology.IsBounded V) (c : Continuous G)
    (n : ∀ x, 0 ≤ G x) (i : Integrable G) :
    (∫ z, cost G z.1 z.2 ∂(volume.restrict V).prod (volume.restrict V)) ≤
      volume.real V * (2^d * ∫ x, G x) := by
  haveI : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  have j : Integrable (fun z : E d × E d => cost G z.1 z.2)
      ((volume.restrict V).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict]
    exact on_bounded (h.prod h) (cost_cont c)
  rw [integral_prod _ j,integral_integral_swap j]
  refine (integral_mono j.integral_prod_right (integrable_const (2^d * ∫ x, G x))
    (fun y => sweep h c n i y)).trans ?_
  simp [Measure.real]

end Rellich
