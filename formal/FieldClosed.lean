import PhaseFourier
import PhaseSample
import FieldTransfer
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter AddCircle
set_option maxHeartbeats 1600000

theorem phase_mean (t : ℝ) :
    (∫ x, gate (x+shift t) ∂uniform) = fill := by
  rw [integral_add_right_eq_self]
  have h := coeff_zero
  rw [coeff,fourierCoeff,neg_zero] at h
  simp only [fourier_zero,one_smul,pulse,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem binary_field (d : ℕ) : BinaryField d := by
  let U : Set (ℝ × Phase) := (fun z => z.2 + shift z.1) ⁻¹' arc
  have m : MeasurableSet U := by
    have k : Measurable shift :=
      AddCircle.measurable_mk'.comp (measurable_id.div_const (2*π))
    exact arc_meas.preimage (measurable_snd.add (k.comp measurable_fst))
  have e (t : ℝ) (θ : Phase) : lit U t θ = gate (θ+shift t) := by
    unfold lit gate
    by_cases v : (t,θ) ∈ U
    · rw [indicator_of_mem v,indicator_of_mem (show θ+shift t ∈ arc from v)]
      rfl
    · rw [indicator_of_notMem v,indicator_of_notMem (show θ+shift t ∉ arc from v)]
  apply sample_field d m uniform
  · intro t
    simp_rw [e]
    exact phase_mean t
  · intro r s
    simp_rw [e]
    exact phase_series r s

theorem joint_zero (d : ℕ) : joint (0 : E d) = fill := by
  obtain ⟨A,inst,w,b,_,m,k⟩ := binary_field d Unit inferInstance (fun _ => 0)
  have e := k () ()
  rw [sub_zero] at e
  refine e.symm.trans (Eq.trans ?_ (m ()))
  apply Finset.sum_congr rfl
  intro x _
  by_cases q : b x () <;> simp [q]

theorem stripe_mass : (∑' n, stripeWeight n) = 1 - fill := by
  have e := joint_zero 2
  simp [joint,stripeCorr,harmonic,damp] at e
  unfold fill at *
  linarith only [e]

theorem stripes_of_compact {d : ℕ} (hd : 2 ≤ d)
    (compact : RellichPieces d) : Nonempty (Stripes d) :=
  stripes_of_field hd (binary_field d) compact

theorem trace_of_compact (compact : ∀ d, 2 ≤ d → RellichPieces d)
    (num : Upper.witnessBound) : TraceClaim :=
  trace_of_field (fun d _ => binary_field d) compact num

end Mosaic
