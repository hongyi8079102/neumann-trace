import BlurForm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace Upper
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 1200000
variable {k a b : ℝ}

def gammaRay (k b u : ℝ) := u ^ k * exp (-(b*u))
def angularFactor (k a : ℝ) :=
  (∫ u in Ioi (0:ℝ), (max 0 (1-a*u))^k * gammaRay k 1 u) / Gamma (k+1)

theorem ray_mass (hk : 0 ≤ k) (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), gammaRay k b u) = (1/b)^(k+1) * Gamma (k+1) := by
  simpa only [gammaRay,add_sub_cancel_right] using
    integral_rpow_mul_exp_neg_mul_Ioi (show 0 < k+1 by linarith) hb

theorem ray_int (hk : 0 ≤ k) (hb : 0 < b) : IntegrableOn (gammaRay k b) (Ioi 0) := by
  by_contra h
  have e := ray_mass hk hb
  rw [integral_undef h] at e
  exact (ne_of_lt (show 0 < (1/b)^(k+1) * Gamma (k+1) by positivity)) e

theorem ray_one (hk : 0 ≤ k) :
    (∫ u in Ioi (0:ℝ), gammaRay k 1 u) = Gamma (k+1) := by
  simp [ray_mass hk one_pos]

theorem angular_int (hk : 0 ≤ k) (ha : 0 ≤ a) :
    IntegrableOn (fun u => (max 0 (1-a*u))^k * gammaRay k 1 u) (Ioi (0:ℝ)) := by
  apply (ray_int hk one_pos).mono' (by unfold gammaRay; fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  have w : 0 ≤ gammaRay k 1 u := by unfold gammaRay; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left w (rpow_le_one (by positivity)
    (max_le zero_le_one (sub_le_self _ (by positivity))) hk)

theorem angular_range (hk : 0 ≤ k) (ha : 0 ≤ a) :
    0 ≤ angularFactor k a ∧ angularFactor k a ≤ 1 := by
  have p : 0 < Gamma (k+1) := by positivity
  unfold angularFactor
  constructor
  · refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_) p.le
    have : 0 < u := hu
    unfold gammaRay
    positivity
  rw [div_le_iff₀ p,one_mul,← ray_one hk]
  refine setIntegral_mono_on (angular_int hk ha) (ray_int hk one_pos) measurableSet_Ioi fun u hu => ?_
  have : 0 < u := hu
  exact mul_le_of_le_one_left (by unfold gammaRay; positivity)
    (rpow_le_one (by positivity) (max_le zero_le_one (sub_le_self _ (by positivity))) hk)

theorem angular_upper (hk : 0 ≤ k) (ha : 0 ≤ a) :
    angularFactor k a ≤ exp ((1-(1+a*k)) / (1+a*k) * (k+1)) := by
  have hb : 0 < 1+a*k := by positivity
  have p : 0 < Gamma (k+1) := by positivity
  have h : angularFactor k a ≤ (1/(1+a*k))^(k+1) := by
    unfold angularFactor
    rw [div_le_iff₀ p,← ray_mass hk hb]
    refine setIntegral_mono_on (angular_int hk ha) (ray_int hk hb) measurableSet_Ioi fun u hu => ?_
    have : 0 < u := hu
    have e : max 0 (1-a*u) ≤ exp (-(a*u)) := max_le (exp_pos _).le (by linarith [add_one_le_exp (-(a*u))])
    refine (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) e hk)
      (by unfold gammaRay; positivity : 0 ≤ gammaRay k 1 u)).trans_eq ?_
    unfold gammaRay
    rw [rpow_def_of_pos (exp_pos _),log_exp,mul_left_comm,← exp_add]
    ring_nf
  refine h.trans ?_
  rw [rpow_def_of_pos (by positivity),exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sub_div,div_self hb.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem tangent_cut (hk : 1 ≤ k) (hb : 0 < b) (x : ℝ) :
    b^k * (1 + k * ((x-b)/b)) ≤ (max 0 x)^k := by
  have e : -1 ≤ (max 0 x-b)/b := by
    rw [le_div_iff₀ hb]; linarith [le_max_left (0:ℝ) x]
  have h := one_add_mul_self_le_rpow_one_add e hk
  have t : 1 + (max 0 x-b)/b = max 0 x/b := by field_simp
  rw [t,div_rpow (by positivity) hb.le] at h
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < b^k)]
  exact le_trans (by gcongr;exact le_max_right _ _) h

theorem angular_lower (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 < 1-a*(k+1)) :
    exp ((1-(1-a*(k+1))⁻¹)*k) ≤ angularFactor k a := by
  have k0 : 0 ≤ k := by linarith
  let b := 1-a*(k+1)
  have bp : 0 < b := hb
  let c := k*a/b
  let f := fun u => b^k * ((1+c*(k+1))*gammaRay k 1 u - c*gammaRay (k+1) 1 u)
  have j := (ray_int k0 one_pos).const_mul (1+c*(k+1))
  have i := (ray_int (show 0 ≤ k+1 by positivity) one_pos).const_mul c
  have eq : (∫ u in Ioi (0:ℝ), f u) = b^k * Gamma (k+1) := by
    unfold f
    rw [integral_const_mul,integral_sub j i,integral_const_mul,integral_const_mul,
      ray_one k0,ray_one (by positivity),Gamma_add_one (by positivity : k+1 ≠ 0)]
    ring
  refine le_trans (b:=b^k) ?_ ?_
  · rw [rpow_def_of_pos bp,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (one_sub_inv_le_log_of_pos bp) k0
  unfold angularFactor
  rw [le_div_iff₀ (by positivity : 0 < Gamma (k+1)),← eq]
  refine setIntegral_mono_on ((j.sub i).const_mul _) (angular_int k0 ha) measurableSet_Ioi fun u hu => ?_
  have hu' : 0 < u := hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (tangent_cut hk bp (1-a*u))
    (show 0 ≤ gammaRay k 1 u by unfold gammaRay; positivity))
  change f u = _
  unfold f gammaRay c
  rw [rpow_add_one hu'.ne']
  field_simp
  unfold b
  ring

end Upper
