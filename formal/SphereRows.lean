import BlurForm

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set Metric
open scoped Pointwise
variable {d : ℕ}
set_option maxHeartbeats 1000000

abbrev Dir (d : ℕ) := sphere (0:E d) 1
abbrev surface (d : ℕ) := (volume : Measure (E d)).toSphere

def turn (e : E d ≃ₗᵢ[ℝ] E d) (x : Dir d) : Dir d :=
  ⟨e x,by simpa only [mem_sphere,dist_zero_right,e.norm_map] using
    (show ‖(x:E d)‖ = 1 from mem_sphere_zero_iff_norm.mp x.property)⟩

theorem turn_cont (e : E d ≃ₗᵢ[ℝ] E d) : Continuous (turn e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _

theorem turn_preserving (e : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (turn e) (surface d) (surface d) where
  measurable := (turn_cont e).measurable
  map_eq := by
    ext s hs
    rw [Measure.map_apply (turn_cont e).measurable hs,
      Measure.toSphere_apply' _ ((turn_cont e).measurable hs),Measure.toSphere_apply' _ hs]
    congr 1
    have h : Ioo (0:ℝ) 1 • (Subtype.val '' (turn e ⁻¹' s)) =
        e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
        exact ⟨r,hr,e u,⟨turn e u,hu,rfl⟩,(map_smul e r (u:E d)).symm⟩
      · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,hx⟩
        refine ⟨r,hr,e.symm u,⟨turn e.symm u,?_,rfl⟩,e.injective ?_⟩
        · change turn e (turn e.symm u) ∈ s
          simpa [turn] using hu
        · rw [map_smul,e.apply_symm_apply]; exact hx
    rw [h]
    exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

def shellPair (r t : ℝ) (F : ℝ → ℝ) (z : Dir d × Dir d) :=
  F ‖r • (z.1:E d) - t • (z.2:E d)‖

theorem shell_cont {F : ℝ → ℝ} (c : Continuous F) (r t : ℝ) :
    Continuous (shellPair (d:=d) r t F) := by
  unfold shellPair
  fun_prop

theorem shell_rows {F : ℝ → ℝ} (c : Continuous F) (r t : ℝ) (p q : Dir d) :
    (∫ v, shellPair r t F (p,v) ∂surface d) = ∫ v, shellPair r t F (q,v) ∂surface d := by
  let e := Submodule.reflection (ℝ ∙ ((p:E d)-(q:E d)))ᗮ
  have eq : e p = q := Submodule.reflection_sub
    ((mem_sphere_zero_iff_norm.mp p.property).trans (mem_sphere_zero_iff_norm.mp q.property).symm)
  have j : Continuous (fun v => shellPair r t F (q,v)) :=
    (shell_cont c r t).comp (continuous_const.prodMk continuous_id)
  have h := integral_map (turn_cont e).measurable.aemeasurable
    (j.aestronglyMeasurable (μ:=(surface d).map (turn e)))
  rw [(turn_preserving e).map_eq] at h
  rw [h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  unfold shellPair
  change F ‖r • (p:E d) - t • (v:E d)‖ = F ‖r • (q:E d) - t • e v‖
  rw [← eq,← map_smul,← map_smul,← map_sub,e.norm_map]

end PlaneWave
