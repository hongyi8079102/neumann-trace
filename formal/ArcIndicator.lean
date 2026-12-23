import ArcEnergy
import Mathlib.Analysis.Fourier.AddCircle
noncomputable section
namespace Mosaic
open PlaneWave Real MeasureTheory Set Filter AddCircle
open scoped ComplexConjugate
set_option maxHeartbeats 2000000

abbrev Phase := AddCircle (1:ℝ)
abbrev uniform : Measure Phase := haarAddCircle
def arc : Set Phase := {z | ((measurableEquivIoc 1 0 z).val) ≤ fill}
def gate (z : Phase) := arc.indicator (1 : Phase → ℝ) z
def pulse (z : Phase) : ℂ := ↑(gate z)
def coeff (n : ℤ) := fourierCoeff pulse n

theorem arc_meas : MeasurableSet arc :=
  measurableSet_le (measurable_subtype_coe.comp (measurableEquivIoc 1 0).measurable)
    measurable_const

theorem pulse_coe {x : ℝ} (hx : x ∈ Ioc 0 1) :
    pulse (x : Phase) = if x ≤ fill then 1 else 0 := by
  have h : (measurableEquivIoc 1 0 (x:Phase)).val = x := by
    let y : Ioc (0:ℝ) (0+1) := ⟨x,by simpa using hx⟩
    exact congrArg Subtype.val ((measurableEquivIoc 1 0).apply_symm_apply y)
  have b : (x:Phase) ∈ arc ↔ x ≤ fill := by simp [arc,h]
  by_cases v : x ≤ fill <;> simp [pulse,gate,b,v,indicator]

theorem coeff_interval (n : ℤ) :
    coeff n = ∫ x in (0:ℝ)..fill, fourier (-n) (x : Phase) := by
  have b : 0 ≤ fill := by unfold fill;norm_num
  have sub : Ioc (0:ℝ) fill ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc le_rfl (by unfold fill;norm_num)
  rw [coeff,fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,div_one,one_smul,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le b]
  let f (x : ℝ) := fourier (-n) (x : Phase)
  have k : (∫ x in Ioc (0:ℝ) 1, (Ioc 0 fill).indicator f x) =
      ∫ x in Ioc 0 fill, f x := by
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr sub]
  refine Eq.trans ?_ k
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [smul_eq_mul,pulse_coe hx]
  by_cases a : x ≤ fill <;> simp [f,indicator,hx.1,a]

theorem coeff_zero : coeff 0 = ↑fill := by
  rw [coeff_interval,neg_zero]
  simp only [fourier_zero]
  simp

theorem coeff_neg (n : ℤ) : coeff (-n) = conj (coeff n) := by
  rw [coeff,coeff,fourierCoeff,fourierCoeff,← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [fourier_neg (n:=-n),smul_eq_mul,smul_eq_mul,map_mul]
    simp [pulse]

theorem coeff_nonzero (n : ℤ) (hn : n ≠ 0) : coeff n = primitive n := by
  have c : Continuous (fun x : ℝ => fourier (-n) (x : Phase)) :=
    (fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)
  rw [coeff_interval,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => has_antideriv_at_fourier_neg (T:=1) (by exact ⟨zero_lt_one⟩) hn x)
    (c.intervalIntegrable _ _),← mul_sub,AddCircle.coe_zero,fourier_eval_zero,
    fourier_coe_apply,primitive]
  push_cast
  congr 3;ring

end Mosaic
