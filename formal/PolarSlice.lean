import LensReduction

/- Gaussian estimates are not needed for the slicing change of variables.
The axial coordinate a is signed. The argument t of F denotes the full squared norm. -/
noncomputable section
namespace PlaneWave
open MeasureTheory Real Set
variable {m : ℕ}
set_option maxHeartbeats 2500000

def splitAxis (m : ℕ) : E (m+1) ≃ᵐ ℝ × E m :=
  (EuclideanSpace.measurableEquiv (Fin (m+1))).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin m)).symm))

theorem split_volume (m : ℕ) : MeasurePreserving (splitAxis m) volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin m)).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_measurableEquiv (Fin (m+1))))

theorem split_sq (x : E (m+1)) : ‖x‖^2 = x 0 ^ 2 + ‖(splitAxis m x).2‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  congr 1

def axialIntegral (m : ℕ) (F : ℝ → ℝ → ℝ) :=
  ∫ a : ℝ, (m:ℝ) * ballVol m * ∫ ρ in Ioi (0:ℝ), ρ^(m-1)*F a (a^2+ρ^2)

theorem polar_slice [NeZero m] {f : E (m+1) → ℝ} (hf : Integrable f) (F : ℝ → ℝ → ℝ)
    (e : ∀ x, f x = F (x 0) (‖x‖^2)) :
    (∫ x, f x) = axialIntegral m F := by
  let U := splitAxis m
  let g := fun z : ℝ × E m => F z.1 (z.1^2 + ‖z.2‖^2)
  have eq : f = g ∘ U := by
    funext x
    rw [e x,split_sq x]
    rfl
  have j : Integrable g (volume.prod volume) := by
    have k := ((split_volume m).symm.integrable_comp hf.1).mpr hf
    have h : f ∘ U.symm = g := by rw [eq]; funext z; simp
    exact h ▸ (show Integrable (f ∘ U.symm) (volume.prod volume) from k)
  rw [eq]
  change (∫ x, g (splitAxis m x)) = _
  rw [(split_volume m).integral_comp (splitAxis m).measurableEmbedding g]
  change (∫ z, g z ∂volume.prod volume) = _
  rw [integral_prod g j]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun a => ?_
  have k := integral_fun_norm_addHaar (volume : Measure (E m)) (fun ρ => F a (a^2+ρ^2))
  rw [finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,← mul_assoc] at k
  simp only [smul_eq_mul] at k
  exact k
end PlaneWave
