import LimitKernel
import Action

noncomputable section
namespace Upper
open MeasureTheory Real Set Filter
set_option maxHeartbeats 1800000

def shifted (γ : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  (12/25-γ)*f s + action limitK f s

def projectedMass (f : ℝ → ℝ) := ∫ s, source s * f s ∂μ₁
def projectedEnergy (f : ℝ → ℝ) := 12/25*massSq f + form limitK f f

def windowDual (γ : ℝ) (u : ℝ → ℝ) :=
  (∫ s, shifted γ u s * u s ∂μ₁) + (∫ s, max 0 (source s - shifted γ u s)^2 ∂μ₁)/γ

theorem shifted_mem (γ : ℝ) {f : ℝ → ℝ} (h : MemLp f 2 μ₁) :
    MemLp (shifted γ f) 2 μ₁ :=
  (h.const_mul _).add (action_mem limit_cont (h.integrable (by norm_num)))

theorem shifted_pair (γ : ℝ) {f g : ℝ → ℝ} (hf : MemLp f 2 μ₁) (hg : MemLp g 2 μ₁) :
    (∫ s, shifted γ f s * g s ∂μ₁) =
      (12/25-γ) * (∫ s, f s * g s ∂μ₁) + form limitK g f := by
  have i := hf.integrable (by norm_num)
  have j := hg.integrable (by norm_num)
  have b : Integrable (fun s => action limitK f s * g s) μ₁ :=
    (action_mem limit_cont i).integrable_mul hg
  simp only [shifted,add_mul,mul_assoc]
  rw [integral_add (f:=fun s => (12/25-γ)*(f s*g s)) ((hf.integrable_mul hg).const_mul _) b,integral_const_mul,action_pair limit_cont j i]

theorem shifted_pos {γ : ℝ} (hc : γ ≤ 33/100) {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ₁) (hg : MemLp g 2 μ₁) :
    0 ≤ ∫ s, (shifted γ f s - shifted γ g s)*(f s-g s) ∂μ₁ := by
  have e (s : ℝ) : shifted γ f s - shifted γ g s = shifted γ (f-g) s := by
    simp only [shifted,action_sub limit_cont (hf.integrable (by norm_num))
      (hg.integrable (by norm_num)),Pi.sub_apply]
    ring
  simp_rw [e]
  change 0 ≤ ∫ s, shifted γ (f-g) s * (f-g) s ∂μ₁
  rw [shifted_pair _ (hf.sub hg) (hf.sub hg)]
  have m : 0 ≤ massSq (f-g) := integral_nonneg fun _ => sq_nonneg _
  have l := mul_le_mul_of_nonneg_right hc m
  have h := coercivity (hf.sub hg)
  simp only [massSq,sq] at h l
  linarith only [l,h]

theorem shifted_symm (γ : ℝ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ₁) (hg : MemLp g 2 μ₁) :
    (∫ s, shifted γ g s * f s - shifted γ f s * g s ∂μ₁) = 0 := by
  rw [integral_sub (f:=fun s => shifted γ g s*f s) (g:=fun s => shifted γ f s*g s) ((shifted_mem γ hg).integrable_mul hf) ((shifted_mem γ hf).integrable_mul hg),
    shifted_pair _ hg hf,shifted_pair _ hf hg,form_symm limit_symm f g]
  simp only [mul_comm (g _) (f _),sub_self]

theorem window_dual {γ : ℝ} (hp : 0 < γ) (hc : γ ≤ 33/100) {f u : ℝ → ℝ}
    (hf : MemLp f 2 μ₁) (hu : MemLp u 2 μ₁) (pos : ∀ᵐ s ∂μ₁, 0 ≤ f s) :
    2*projectedMass f - projectedEnergy f ≤ windowDual γ u := by
  have i := shifted_mem γ hf
  have j := shifted_mem γ hu
  have a : Integrable (fun s => 2*source s*f s) μ₁ :=
    (source_mem.const_mul 2).integrable_mul hf
  have b : Integrable (fun s => (shifted γ f s+γ*f s)*f s) μ₁ :=
    (i.add (hf.const_mul γ)).integrable_mul hf
  have c : Integrable (fun s => max 0 (source s-shifted γ u s)^2) μ₁ := by
    simpa only [Pi.sub_apply,max_comm (0:ℝ)] using (source_mem.sub j).pos_part.integrable_sq
  have e : Integrable (fun s => (shifted γ f s-shifted γ u s)*(f s-u s)) μ₁ :=
    (i.sub j).integrable_mul (hf.sub hu)
  have h := integral_dual (u:=u) (a:=source) (bx:=shifted γ f) (bu:=shifted γ u) hp pos
    (a.sub b) (j.integrable_mul hu) c e ((j.integrable_mul hf).sub (i.integrable_mul hu))
    (shifted_pos hc hf hu) (shifted_symm γ hf hu)
  rw [integral_sub a b] at h
  have q : (∫ s, (shifted γ f s+γ*f s)*f s ∂μ₁) = projectedEnergy f := by
    simp only [add_mul]
    rw [integral_add (f:=fun s => shifted γ f s*f s) (g:=fun s => γ*f s*f s) (i.integrable_mul hf) ((hf.const_mul γ).integrable_mul hf),shifted_pair _ hf hf]
    simp only [projectedEnergy,massSq,sq,mul_assoc γ,integral_const_mul]
    ring
  rw [q] at h
  simp only [mul_assoc (2:ℝ),integral_const_mul] at h
  exact h
end Upper
