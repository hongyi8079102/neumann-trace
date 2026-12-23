import Domain

noncomputable section
namespace PlaneWave
open MeasureTheory Real Filter Topology SP24
set_option maxHeartbeats 1800000
variable {d : ℕ}

/-- An overlap is continuous even if the open set has a boundary of positive volume. -/
theorem translated_limit (Ω : Set (E d)) (ho : IsOpen Ω) (hf : volume Ω ≠ ⊤)
    (z : E d) (v : ℕ → E d) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => overlap volume (Ω.indicator 1) (shift (z+v n))) atTop
      (𝓝 (overlap volume (Ω.indicator 1) (shift z))) := by
  let f := Ω.indicator (1 : E d → ℝ)
  have m : Measurable f := measurable_const.indicator ho.measurableSet
  have i : Integrable f := (integrable_indicator_iff ho.measurableSet).mpr (integrableOn_const hf)
  have bin (x) : f x = 0 ∨ f x = 1 := by by_cases h : x ∈ Ω <;> simp [f,h]
  have j (u : E d) : Integrable (fun x => f (x+u)) :=
    ((measurePreserving_add_right volume u).integrable_comp i.aestronglyMeasurable).mpr i
  have k (u : E d) : Integrable (fun x => f x * f (x+u)) := by
    refine i.mono (i.1.mul (j u).1) (Eventually.of_forall fun x => ?_)
    rcases bin (x+u) with h|h <;> simp [h]
  have r : Tendsto (fun n => ∫ x, f x * f (x+v n)) atTop (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (k (v n)).1) i.norm (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
    · rcases bin (x+v n) with h|h <;> simp [h]
    · by_cases hx : x ∈ Ω
      · have b : Tendsto (fun n => x+v n) atTop (𝓝 x) := by
          simpa using (tendsto_const_nhds (x:=x)).add hv
        apply tendsto_const_nhds.congr'
        filter_upwards [b.eventually (ho.eventually_mem hx)] with n hn
        simp [f,hx,hn]
      · simp [f,hx]
  have b (n : ℕ) : |(∫ x, f x * f (x+(z+v n))) - (∫ x, f x * f (x+z))| ≤
      (∫ x, f x)+(∫ x, f x)-2*(∫ x, f x * f (x+v n)) := by
    let g := fun x => f x * f (x+z)
    have a : Integrable (fun x => g (x+v n)) :=
      ((measurePreserving_add_right volume (v n)).integrable_comp (k z).1).mpr (k z)
    have eq : (∫ x, g (x+v n)) = ∫ x, f x * f (x+z) := integral_add_right_eq_self g (v n)
    rw [← eq,← integral_sub (k _) a]
    refine abs_integral_le_integral_abs.trans ?_
    have comp := integral_mono (((k (z+v n)).sub a).abs)
      ((i.add (j (v n))).sub ((k (v n)).const_mul 2)) (fun x => by
        simp only [Pi.sub_apply,Pi.add_apply,g,add_assoc,add_comm (v n) z]
        rcases bin x with hx|hx <;> rcases bin (x+v n) with hy|hy <;>
          rcases bin (x+(z+v n)) with hz|hz <;> norm_num [hx,hy,hz])
    simp only [Pi.sub_apply] at comp
    rw [integral_sub (i.add (j (v n))) ((k (v n)).const_mul 2)] at comp
    simp only [Pi.add_apply] at comp
    rw [integral_add i (j (v n)),
      integral_add_right_eq_self,integral_const_mul] at comp
    exact comp
  have q := squeeze_zero (fun n => abs_nonneg _) b
    (by simpa [two_mul] using (tendsto_const_nhds (x:=(∫ x, f x)+(∫ x, f x))).sub (r.const_mul 2))
  unfold overlap shift
  apply Tendsto.div_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using q
end PlaneWave
