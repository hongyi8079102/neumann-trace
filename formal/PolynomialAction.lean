import PolynomialRow
noncomputable section
namespace GlobalDual
open PlaneWave.Packed MeasureTheory Upper Coercive
set_option maxHeartbeats 2400000

def bump (s : ℝ) (j : ℕ) (t : ℝ) :=
  PlaneWave.truncExp 79 ((s-t)^2/(8*Y j))

theorem bump_cont (s : ℝ) (j : ℕ) : Continuous (bump s j) := by
  unfold bump PlaneWave.truncExp
  fun_prop

def component (s h : ℝ) (j w : ℕ) :=
  ∫ t, (w:ℝ)/10^14 * bump s j t * (h+t+2*Y j)^2 * candidate t ∂ν

theorem eval_component (s h : ℝ) (j w : ℕ) :
    component s h j w = (w:ℝ)/10^14 *
      ((h+2*Y j)^2 * integralSeries s j 0 80 + 2*(h+2*Y j)*integralSeries s j 1 80 +
      integralSeries s j 2 80) := by
  let f (i : ℕ) (t : ℝ) := bump s j t * t^i * candidate t
  have a (i : ℕ) : Integrable (f i) ν :=
    on_trial (((bump_cont s j).mul (continuous_id.pow i)).mul candidate_cont)
  have e (i : ℕ) : integralSeries s j i 80 = ∫ t, f i t ∂ν := rfl
  rw [e,e,e,← integral_const_mul,← integral_const_mul,
    ← integral_add' ((a 0).const_mul _) ((a 1).const_mul _),
    ← integral_add (((a 0).const_mul _).add ((a 1).const_mul _)) (a 2),
    ← integral_const_mul,component]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Pi.add_apply]
  unfold f
  ring

theorem extract_sound {s h : ℝ} {v : P} (a : Holds s v h) {j : ℕ} (p : 0 < j) (w : ℕ) :
    Holds s (extract j w v) (component s h j w) := by
  have z : Holds s (v +: frac (31*j*j) 10) (h+2*Y j) := by
    have k := a.add (hf s (31*j*j) 10 (by decide))
    rw [show 2*Y j = (↑(31*j*j:ℕ):ℝ)/↑(10:ℕ) by unfold Y;push_cast;ring]
    exact k
  have t : Holds s (frac w (10^14)) ((w:ℝ)/10^14) := by
    rw [show (10:ℝ)^14 = ((10^14:ℕ):ℝ) by norm_num];exact hf s w _ (by decide)
  have two : Holds s (c 2) 2 := by simpa using hc s 2
  have S {b : ℕ} (l : b ≤ 2) := series_sound s p l (by decide : 80 ≤ 80)
  rw [eval_component]
  exact t.mul ((((z.pow 2).mul (S (by decide))).add
    ((two.mul z).mul (S (by decide)))).add (S (by decide)))

def full (s h : ℝ) := component s h 1 775977920246 + component s h 2 149579766 +
  component s h 3 56500525

theorem full_sound {s h : ℝ} {v : P} (a : Holds s v h) :
    Holds s (composite v) (full s h) :=
  ((extract_sound a (by decide : 0 < 1) _).add
    (extract_sound a (by decide : 0 < 2) _)).add (extract_sound a (by decide : 0 < 3) _)

end GlobalDual
