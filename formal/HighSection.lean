import HighMass
import Density
import LogBudget

noncomputable section
namespace PlaneWave
open Real
set_option maxHeartbeats 3500000
variable {d : ℕ}

def sectionFactor (d : ℕ) :=
  capRatio d * (1-1/(d:ℝ)) / (radius d ^ d * (unitMass d / ballVol d)^2)

def gaussianFactor (s : ℝ) := exp s * √(2/π) / Mass.M s ^ 2

theorem section_factor_nonneg (hd : 42 ≤ d) : 0 ≤ sectionFactor d := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero (d-1) := ⟨by omega⟩
  have a := ball_positive (d-1)
  have b := ball_positive d
  have c := (radius_range d).1
  have e := (band_parameters hd).2.2
  have f : 0 < 1-1/(d:ℝ) := by linarith
  unfold sectionFactor capRatio
  positivity

theorem section_normalized (hd : 42 ≤ d) :
    bandReserve (1/d) * sectionFactor d * exp (Bands.F (1/d) 3) ≤
      gaussianFactor (offset d) := by
  haveI : NeZero d := ⟨by omega⟩
  let z := 1/(d:ℝ)
  let s := offset d
  obtain ⟨lo,hi,hz⟩ := band_parameters hd
  obtain ⟨p,u⟩ := high_mass hd
  have a : 0 < z := by unfold z; positivity
  have b : 0 < 1-z := by unfold z; linarith
  have r := (radius_range d).1
  have t := reserve_positive a hz
  have m : 0 < Mass.M s := pos_of_mul_pos_right p (by positivity)
  have n := p.trans_le u
  have f := band_factor (d:=d) (s:=s) (z:=z) rfl rfl hz lo (by unfold s; linarith)
  have g := cap_ratio_bound (d:=d) (by omega)
  change bandReserve z * (capRatio d * (1-z) / (radius d ^ d * (unitMass d / ballVol d)^2)) *
    exp (Bands.F z 3) ≤ exp s * √(2/π) / Mass.M s ^ 2
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ bandReserve z * (√(2/π)*wallisFactor d*(1-z)) *
        exp (Bands.F z 3) * Mass.M s ^ 2 := by gcongr
    _ = ((1-z)*wallisFactor d*exp (Bands.F z 3)*bandReserve z) *
        (√(2/π)*Mass.M s ^ 2) := by ring
    _ ≤ (exp s * radius d ^ d * (1+308/1000*z)^2) * (√(2/π)*Mass.M s ^ 2) :=
        mul_le_mul_of_nonneg_right f (by positivity)
    _ = exp s * √(2/π) * (radius d ^ d * ((1+308/1000*z)*Mass.M s)^2) := by ring
    _ ≤ _ := by
      have h := pow_le_pow_left₀ p.le u 2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem section_estimate (hd : 42 ≤ d) {q : ℝ} (hq : 0 ≤ q) :
    bandReserve (1/d)*sectionFactor d*sectionDensity d q ≤
    gaussianFactor (offset d) * exp (-(q/2)) * min 1 (densityPoly (1/d) q) := by
  haveI : NeZero d := ⟨by omega⟩
  let z := 1/(d:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have a := reserve_positive hz (band_parameters hd).2.2
  have b := section_factor_nonneg hd
  have p := density_polynomial hz.le hq
  refine (mul_le_mul_of_nonneg_left (section_density_bound hd q) (mul_nonneg a.le b)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (section_normalized hd) (exp_pos _).le)
    p (exp_pos _).le (by unfold gaussianFactor; positivity)
end PlaneWave
