import Density
import PolarLens
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace PlaneWave
open Real MeasureTheory Set
set_option maxHeartbeats 3200000

def sectionQ (u v t : ℝ) := (u+v)^2+2*t

def sectionWeight (d : ℕ) (u v t : ℝ) :=
  (offset d+u^2+t+u*v)^2 * window d t * window d (t+2*u*v)

def sectionLine (d : ℕ) (u v : ℝ) :=
  ∫ t in Ioi (0:ℝ), sectionWeight d u v t * sectionDensity d (sectionQ u v t)

theorem section_change {d : ℕ} (hd : 42 ≤ d) (u v : ℝ) :
    sectionLine d u v =
    (d:ℝ) * ∫ r in Ioi (0:ℝ), r^(d-2) *
      sectionWeight d u v (((d:ℝ)-(u+v)^2)/2-d/2*r^2) := by
  let A := ((d:ℝ)-(u+v)^2)/2
  let f := fun r : ℝ => A-(d:ℝ)/2*r^2
  let g := fun t => sectionWeight d u v t * sectionDensity d (sectionQ u v t)
  have dp : (42:ℝ) ≤ d := by exact_mod_cast hd
  have p : 0 < (d:ℝ) := by linarith
  have der (r : ℝ) : HasDerivAt f (-(d:ℝ)*r) r := by
    convert (((hasDerivAt_id' r).fun_pow 2).const_mul ((d:ℝ)/2)).const_sub A using 1
    norm_num
    ring
  have inj : InjOn f (Ioi 0) := by
    intro a ha b hb h
    have e : a^2 = b^2 := mul_left_cancel₀ (show (d:ℝ)/2 ≠ 0 by positivity)
      (by unfold f at h; linarith only [h])
    nlinarith [mem_Ioi.mp ha,mem_Ioi.mp hb]
  have im : f '' Ioi 0 = Iio A := by
    ext t
    constructor
    · rintro ⟨r,hr,rfl⟩
      have := mem_Ioi.mp hr
      exact sub_lt_self A (show 0 < (d:ℝ)/2*r^2 by positivity)
    · intro ht
      have h := sub_pos.mpr (mem_Iio.mp ht)
      refine ⟨√((A-t)/((d:ℝ)/2)),sqrt_pos.mpr (by positivity),?_⟩
      unfold f
      rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
      ring
  have left : ∀ t ∉ Ioi (0:ℝ), g t = 0 := by
    intro t ht
    simp [g,sectionWeight,window,show ¬0 < t from ht]
  have right : ∀ t ∉ Iio A, g t = 0 := by
    intro t ht
    have a : A ≤ t := le_of_not_gt ht
    have b : 1-1/(d:ℝ)*sectionQ u v t ≤ 0 := by
      rw [sub_nonpos,div_mul_eq_mul_div,le_div_iff₀ p]
      unfold sectionQ
      unfold A at a
      linarith
    unfold g sectionDensity
    rw [max_eq_right b,zero_rpow (by linarith : ((d:ℝ)-3)/2 ≠ 0),mul_zero]
  have ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (der x).hasDerivWithinAt) inj g
  rw [im,setIntegral_eq_integral_of_forall_compl_eq_zero right] at ch
  unfold sectionLine
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero left,ch,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have rp := mem_Ioi.mp hr
  have eq : 1-1/(d:ℝ)*sectionQ u v (f r) = r^2 := by
    unfold sectionQ f A
    field_simp
    ring
  have e : sectionDensity d (sectionQ u v (f r)) = r^(d-3) := by
    unfold sectionDensity
    rw [eq,max_eq_left (sq_nonneg _),← rpow_natCast_mul rp.le,
      show ((2:ℕ):ℝ)*(((d:ℝ)-3)/2)=((d-3:ℕ):ℝ) by rw [Nat.cast_sub (by omega)]; norm_num; ring,
      rpow_natCast]
  change |-(d:ℝ)*r| • (sectionWeight d u v (f r) * sectionDensity d (sectionQ u v (f r))) =
    (d:ℝ)*(r^(d-2)*sectionWeight d u v (f r))
  rw [e,smul_eq_mul,abs_mul,abs_neg,abs_of_pos p,abs_of_pos rp,
    show r^(d-2) = r^(d-3)*r by rw [← pow_succ,show d-3+1=d-2 by omega]]
  ring
end PlaneWave
