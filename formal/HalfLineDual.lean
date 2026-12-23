import WindowDual

noncomputable section
namespace Upper
open MeasureTheory Real Set Filter
set_option maxHeartbeats 1600000

abbrev halfLine : Measure ℝ := volume.restrict (Ici 0)

def totalMass (f : ℝ → ℝ) := ∫ s, source s*f s ∂halfLine
def totalEnergy (f : ℝ → ℝ) :=
  12/25 * (∫ s, f s^2 ∂halfLine) + form limitK f f
def dualValue (γ : ℝ) (u : ℝ → ℝ) := exp (-16)/(12/25) + windowDual γ u

theorem tail_source :
    MemLp source 2 (volume.restrict (Ioi 16)) := by
  have c : Continuous source := by unfold source; fun_prop
  apply (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
  simpa only [source,sq,← exp_add,show ∀ s : ℝ, -s/2 + -s/2 = -s by intro;ring]
    using integrableOn_exp_neg_Ioi 16

theorem tail_dual {f : ℝ → ℝ} (h : MemLp f 2 (volume.restrict (Ioi 16))) :
    2 * (∫ s in Ioi (16:ℝ), source s*f s) -
    12/25 * (∫ s in Ioi (16:ℝ), f s^2) ≤ exp (-16)/(12/25) := by
  have a : IntegrableOn (fun s => 2*(source s*f s)) (Ioi (16:ℝ)) :=
    (tail_source.integrable_mul h).const_mul _
  have b := h.integrable_sq.const_mul ((12:ℝ)/25)
  rw [← integral_const_mul,← integral_const_mul,← integral_sub a b,
    ← integral_exp_neg_Ioi 16,← integral_div]
  apply integral_mono (a.sub b) ((integrableOn_exp_neg_Ioi _).div_const _)
  intro s
  have e : source s^2 = exp (-s) := by unfold source; rw [sq,← exp_add]; congr 1; ring
  simp only [Pi.sub_apply]
  rw [← e,le_div_iff₀ (by norm_num : (0:ℝ) < 12/25)]
  linarith only [sq_nonneg (source s-12/25*f s)]

theorem continuous_dual {γ : ℝ} (hp : 0 < γ) (hc : γ ≤ 33/100) {f u : ℝ → ℝ}
    (hf : MemLp f 2 halfLine) (hu : MemLp u 2 μ₁) (pos : ∀ᵐ s ∂halfLine, 0 ≤ f s) :
    2*totalMass f - totalEnergy f ≤ dualValue γ u := by
  have sub : μ₁ ≤ halfLine := Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have w := hf.mono_measure sub
  have t : MemLp f 2 (volume.restrict (Ioi 16)) :=
    hf.mono_measure (Measure.restrict_mono (Ioi_subset_Ici (by norm_num)) le_rfl)
  have p := window_dual hp hc w hu (ae_mono sub pos)
  have d : Disjoint window (Ioi 16) := disjoint_left.mpr fun _ h k => (not_lt.mpr h.2) k
  have i : IntegrableOn (fun s => source s*f s) window := source_mem.integrable_mul w
  have j : IntegrableOn (fun s => source s*f s) (Ioi 16) := tail_source.integrable_mul t
  unfold totalMass totalEnergy halfLine dualValue
  rw [← Icc_union_Ioi_eq_Ici (by norm_num : (0:ℝ) ≤ 16),
    setIntegral_union d measurableSet_Ioi i j,
    setIntegral_union d measurableSet_Ioi w.integrable_sq t.integrable_sq]
  unfold projectedMass projectedEnergy massSq at p
  linarith only [p,tail_dual t]

theorem scaled_dual {γ : ℝ} (hp : 0 < γ) (hc : γ ≤ 33/100) {f u : ℝ → ℝ}
    (hf : MemLp f 2 halfLine) (hu : MemLp u 2 μ₁) (pos : ∀ᵐ s ∂halfLine, 0 ≤ f s)
    {r : ℝ} (hr : 0 ≤ r) :
    2*r*totalMass f - r^2*totalEnergy f ≤ dualValue γ u := by
  have pos' : ∀ᵐ s ∂halfLine, 0 ≤ r*f s := pos.mono fun _ h => mul_nonneg hr h
  have m : totalMass (fun s => r*f s) = r*totalMass f := by
    simp only [totalMass,mul_left_comm (source _) r,integral_const_mul]
  have e : totalEnergy (fun s => r*f s) = r^2*totalEnergy f := by
    have q (z : Pair) : limitK z * (r*f z.1 * (r*f z.2)) =
        r^2 * (limitK z * (f z.1*f z.2)) := by ring
    simp only [totalEnergy,form,q,mul_pow,integral_const_mul]
    ring
  simpa only [m,e,mul_assoc (2:ℝ)] using continuous_dual hp hc (hf.const_mul r) hu pos'
end Upper
