import RadialForm
noncomputable section
namespace GlobalDual
open MeasureTheory Set Upper
set_option maxHeartbeats 400000

theorem join_window {F : ℝ → ℝ} (i : IntegrableOn F window)
    {a b c : ℝ} (p : 0 ≤ a) (x : a ≤ b) (y : b ≤ c) (q : c ≤ 16) :
    (∫ s in Ioc a b, F s) + (∫ s in Ioc b c, F s) = ∫ s in Ioc a c, F s := by
  have t : Ioc a b ⊆ window := fun _ h => ⟨p.trans h.1.le,h.2.trans (y.trans q)⟩
  have u : Ioc b c ⊆ window := fun _ h => ⟨(p.trans x).trans h.1.le,h.2.trans q⟩
  have r := setIntegral_union (μ:=volume) (f:=F) (s:=Ioc a b) (t:=Ioc b c)
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (i.mono_set t) (i.mono_set u)
  rw [Ioc_union_Ioc_eq_Ioc x y] at r
  exact r.symm

theorem split_window {F : ℝ → ℝ} (i : Integrable F μ₁) :
    (∫ s, F s ∂μ₁) = (∫ s in Ioc (0:ℝ) (3/20), F s) +
    (∫ s in Ioc (3/20:ℝ) (1/5), F s) + (∫ s in Ioc (1/5:ℝ) 16, F s) := by
  have v := join_window (F:=F) i (a:=0) (b:=3/20) (c:=1/5) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have w := join_window (F:=F) i (a:=0) (b:=1/5) (c:=16) le_rfl (by norm_num) (by norm_num) le_rfl
  rw [v,w,μ₁,window,integral_Icc_eq_integral_Ioc]
end GlobalDual
