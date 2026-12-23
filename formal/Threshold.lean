import Counting

/-! Two checks on the min–max convention. The zero mode is included, and
the first count is exactly as useful at a small positive threshold as expected. -/
noncomputable section
namespace PlaneWave
open MeasureTheory
variable {d : ℕ} {Ω : Set (E d)} {R : ℝ}

theorem level_mono (Ω : Set (E d)) : Monotone (neumannLevel Ω) := by
  intro i j h
  apply sInf_le_sInf
  rintro _ ⟨n,b,hn,hb,rfl⟩
  exact ⟨n,b,h.trans_lt hn,hb,rfl⟩

theorem zero_below (a : Admissible Ω) (hr : 0 < R) : 0 ∈ below Ω R := by
  let T : Coeff 1 →ₗ[ℂ] (E d → ℂ) :=
    { toFun := fun z _ => z 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have low : 1 ≤ neumannCount Ω R := by
    apply smooth_count a hr zero_lt_one T (fun _ => contDiff_const)
    intro z hz
    have e : z 0 ≠ 0 := fun h => hz (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    have hv := ENNReal.toReal_pos (a.1.measure_pos volume a.2.1).ne' a.2.2.1.measure_lt_top.ne
    have eq : energyAt Ω R (T z) = (volume Ω).toReal * (R^2 * ‖z 0‖^2) := by
      change energyAt Ω R (fun _ => z 0) = _
      simp [energyAt,partialD,Complex.normSq_eq_norm_sq,Measure.real]
    rw [eq]
    exact mul_pos hv (mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr e)))
  by_contra h
  have empty : below Ω R = ∅ := Set.eq_empty_of_forall_notMem fun k hk =>
    h ((level_mono Ω (Nat.zero_le k)).trans_lt hk)
  simp [neumannCount,empty] at low

theorem small_count (a : Admissible Ω) (hr : 0 < R)
    (small : weyl Ω * R^d < 5000/3617) :
    3617/5000 * (weyl Ω * R^d) < (neumannCount Ω R : ℝ) := by
  have h : 1 ≤ neumannCount Ω R := by
    have sub : ({0} : Set ℕ) ⊆ below Ω R := Set.singleton_subset_iff.mpr (zero_below a hr)
    simpa [neumannCount] using Set.ncard_le_ncard sub (finite_below a.2.2.2 hr)
  have l : (1:ℝ) ≤ neumannCount Ω R := by exact_mod_cast h
  linarith only [l,small]
end PlaneWave
