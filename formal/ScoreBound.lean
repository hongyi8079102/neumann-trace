import ScaledDual
noncomputable section
namespace GlobalDual
open PlaneWave Upper MeasureTheory Real Set Filter
set_option maxHeartbeats 2200000

theorem l1_bound {p : ℝ → ℝ} (h : MemLp p 2 μ₁) (b : massSq p ≤ 2) :
    ∫ s, |p s| ∂μ₁ ≤ 6 := by
  have j := h.integrable (by norm_num)
  have e := integral_mono j.abs ((integrable_const (1/4:ℝ)).add h.integrable_sq)
    (show ∀ s, |p s| ≤ 1/4+(p s)^2 from fun s => by
      nlinarith only [sq_abs (p s),sq_nonneg (|p s|-1/2)])
  rw [integral_add' (integrable_const _) h.integrable_sq] at e
  have l : (∫ _s, (1/4:ℝ) ∂μ₁) = 4 := by norm_num [μ₁,Upper.window,Measure.real]
  unfold massSq at b
  linarith only [l,b,e]

def score (p S R : ℝ → ℝ) (s : ℝ) := (floorS s * S s + R s)*p s
def fault (R v : ℝ → ℝ) (s : ℝ) := (R s + v s)^2

theorem score_point {a b r t p v : ℝ} (e : |a-b| ≤ 1/10^7)
    (f : |r-t| ≤ 1/10^5) :
    (a+r)*p + 150*(r+v)^2 ≤
      (b+t)*p + 300*(t+v)^2 + 11/10^6*|p| + 3/10^8 := by
  have h : |(a-b)+(r-t)| ≤ 11/10^6 := (abs_add_le _ _).trans (by linarith)
  have k := mul_le_mul_of_nonneg_right h (abs_nonneg p)
  rw [← abs_mul] at k
  have l := pow_le_pow_left₀ (abs_nonneg _) f 2
  rw [sq_abs] at l
  nlinarith only [(le_abs_self _).trans k,l,sq_nonneg ((r-t)-(t+v))]

theorem trace_of_score {p S R v : ℝ → ℝ}
    (h : MemLp p 2 μ₁) (b : massSq p ≤ 2)
    (n : ∀ᵐ s ∂μ₁, 0 ≤ v s) (o : ∀ᵐ s ∂μ₁, p s * v s = 0)
    (i : Integrable (score p S R) μ₁) (j : Integrable (fault R v) μ₁)
    (e : ∀ s ∈ Upper.window, |floorS s * source s - floorS s * S s| ≤ 1/10^7)
    (f : ∀ s ∈ Upper.window, |gap p s - R s| ≤ 1/10^5)
    (l : ∫ s, score p S R s ∂μ₁ ≤ 73244/100000)
    (k : ∫ s, fault R v s ∂μ₁ ≤ 1/10^7) : TraceClaim := by
  have m := (h.integrable (by norm_num)).abs
  have r := j.const_mul 300
  have t := m.const_mul (11/10^6)
  have z : Integrable (fun _ => (3/10^8:ℝ)) μ₁ := integrable_const _
  apply trace_by_trial h
  refine (scaled_bound h n o (((i.add r).add t).add z) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact score_point (p:=p s) (v:=v s) (e s hs) (f s hs)
  · rw [integral_add' ((i.add r).add t) z,integral_add' (i.add r) t,integral_add' i r,
      integral_const_mul,integral_const_mul]
    have u : (∫ _s, (3/10^8:ℝ) ∂μ₁) = 16*(3/10^8) := by norm_num [μ₁,Upper.window,Measure.real]
    linarith only [l,k,u,l1_bound h b]

end GlobalDual
