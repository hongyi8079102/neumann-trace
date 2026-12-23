import MovingSignal

noncomputable section
namespace PlaneWave
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace
variable {d : ℕ}
set_option maxHeartbeats 1600000

/-- Finite sums of continuous products. No approximation or rank bound is assumed. -/
inductive SeparatedK : (EP d → ℝ) → Prop
  | pair {f g : E d → ℝ} (hf : Continuous f) (hg : Continuous g) :
      SeparatedK (tensorK f g)
  | add {k l : EP d → ℝ} (hk : SeparatedK k) (hl : SeparatedK l) : SeparatedK (k+l)

variable {k l : EP d → ℝ}

theorem SeparatedK.cont (hk : SeparatedK k) : Continuous k := by
  induction hk with
  | pair hf hg => unfold tensorK; fun_prop
  | add _ _ a b => exact a.add b

theorem SeparatedK.mul (hk : SeparatedK k) (hl : SeparatedK l) : SeparatedK (k*l) := by
  induction hk with
  | add _ _ a b => rw [add_mul]; exact a.add b
  | @pair f g hf hg =>
    induction hl with
    | add _ _ a b => rw [mul_add]; exact a.add b
    | @pair u v hu hv =>
      have h : tensorK f g * tensorK u v = tensorK (f*u) (g*v) := by
        funext z
        simp only [tensorK,Pi.mul_apply]
        ring
      rw [h]
      exact .pair (hf.mul hu) (hg.mul hv)

theorem sep_const (a : ℝ) : SeparatedK (d:=d) (fun _ => a) := by
  have h : (fun _ : EP d => a) = tensorK (fun _ => a) (fun _ => 1) := by
    funext z; simp [tensorK]
  rw [h]; exact .pair continuous_const continuous_const

theorem sep_dot : SeparatedK (d:=d) (fun z => ⟪z.1,z.2⟫) := by
  have a (s : Finset (Fin d)) : SeparatedK (d:=d) (fun z => ∑ i ∈ s, z.2 i * z.1 i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (sep_const (d:=d) 0)
    | @insert j s h ih =>
      have b : SeparatedK (d:=d) (fun z => z.2 j * z.1 j) := by
        simp_rw [mul_comm ( _ : ℝ) (_ : ℝ)]
        exact .pair (f:=fun p => p j) (g:=fun p => p j) (by fun_prop) (by fun_prop)
      simp only [Finset.sum_insert h]
      exact b.add ih
  simpa [PiLp.inner_apply,RCLike.inner_apply] using a Finset.univ

theorem clipped_separated : SeparatedK (d:=d) (fun z => clipped z.1 z.2) := by
  let S := fun p : E d => max (3/20) (side p)
  let A := fun p : E d => S p + d/2 * ‖p‖^2
  have c : Continuous S := by unfold S side deficit; fun_prop
  have cp (p) : 0 < S p := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ca : Continuous A := by unfold A; fun_prop
  let B := tensorK A (fun _ => 1) + tensorK (fun _ => 1) A +
    (fun _ => -(d:ℝ)) * (fun z : EP d => ⟪z.1,z.2⟫)
  have cb : SeparatedK B := ((SeparatedK.pair ca continuous_const).add
    (.pair continuous_const ca)).add ((sep_const _).mul sep_dot)
  let I := fun p => (2*S p)⁻¹
  have ci : Continuous I := by
    unfold I
    exact (continuous_const.mul c).inv₀ fun p => (mul_pos (by norm_num) (cp p)).ne'
  have e : (fun z : EP d => clipped z.1 z.2) = (B*B)*tensorK I I := by
    funext z
    change Upper.K (S z.1) (S z.2) (sep z.1 z.2) = _
    simp only [Upper.K,sep,norm_sub_sq_real,Pi.mul_apply,Pi.add_apply,B,tensorK,A,I]
    ring
  rw [e]
  exact (cb.mul cb).mul (.pair ci ci)
end PlaneWave
