import Audit

/- The corollary following Theorem 1, with the same zero-based levels. -/
namespace PlaneWave
open MeasureTheory Real
set_option maxHeartbeats 1000000

theorem eigenvalue_lt {d : ℕ} (hd : 2 ≤ d) {Ω : Set (E d)} (a : Admissible Ω)
    {k : ℕ} (hk : 0 < k) :
    neumannLevel Ω k < ENNReal.ofReal ((2*π)^2 *
      (5000 * (k:ℝ) / (3617 * ballVol d * volume.real Ω)) ^ (2 / (d:ℝ))) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv : 0 < volume.real Ω :=
    ENNReal.toReal_pos (a.1.measure_pos volume a.2.1).ne' a.2.2.1.measure_lt_top.ne
  have hw : 0 < ballVol d := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ zero_lt_one).ne' Metric.isBounded_ball.measure_lt_top.ne
  let x := 5000 * (k:ℝ) / (3617 * ballVol d * volume.real Ω)
  have hx : 0 < x := by unfold x; positivity
  let R := 2 * π * x ^ (1 / (d:ℝ))
  have hr : 0 < R := by unfold R; positivity
  have hp (n : ℕ) : R^n = (2*π)^n * x^((n:ℝ) / d) := by
    unfold R
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
    ring_nf
  have he : 3617/5000 * (weyl Ω * R^d) = (k:ℝ) := by
    rw [hp, div_self hd'.ne', Real.rpow_one]
    unfold weyl scale x
    field_simp
    ring
  have h := count_all d hd Ω a R hr
  rw [he] at h
  have large : k < neumannCount Ω R := by exact_mod_cast h
  have mem : k ∈ below Ω R := by
    by_contra miss
    have sub : below Ω R ⊆ ↑(Finset.range k) := by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_not_ge fun e => miss ((level_mono Ω e).trans_lt hi))
    have le := Set.ncard_le_ncard sub (Finset.range k).finite_toSet
    exact large.not_ge (by simpa only [neumannCount,Set.ncard_coe_finset,Finset.card_range] using le)
  change neumannLevel Ω k < ENNReal.ofReal (R^2) at mem
  simpa only [hp, Nat.cast_ofNat] using mem

#print axioms eigenvalue_lt
end PlaneWave
