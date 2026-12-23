import Base
noncomputable section
namespace Mosaic
open Real Finset
set_option maxHeartbeats 1200000
variable {A T : Type} [Fintype A] [Fintype T]

def Law (p : A → ℝ) := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

theorem law_le {p : A → ℝ} (hp : Law p) (a : A) : p a ≤ 1 :=
  (single_le_sum (f:=p) (fun b _ => hp.1 b) (mem_univ a)).trans_eq hp.2

theorem pick {p : A → ℝ} (hp : Law p) (f : A → ℝ) :
    ∃ a, f a ≤ ∑ b, p b * f b := by
  by_contra! h
  let m := ∑ b, p b * f b
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (hp.2.trans_ne one_ne_zero)
  have l : (∑ b, p b * m) < ∑ b, p b * f b :=
    sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (h b).le (hp.1 b))
      ⟨a,mem_univ a,mul_lt_mul_of_pos_left (h a) (lt_of_le_of_ne (hp.1 a) (Ne.symm ha))⟩
  rw [← sum_mul,hp.2,one_mul] at l
  exact (lt_irrefl m) l

theorem step_exp {p : A → ℝ} (hp : Law p) {v : A → ℝ} {m t : ℝ}
    (a : ∑ b, p b * v b = m) (b : ∀ x, |v x - m| ≤ 2) (u : |t| ≤ 1/2) :
    ∑ x, p x * exp (t * v x) ≤ exp (4*t^2) * exp (t*m) := by
  have h (x : A) : |t*(v x-m)| ≤ |t| * 2 := by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)
  have q (x : A) : exp (t*v x) ≤ (1 + 4*t^2 + t*(v x-m))*exp (t*m) := by
    have s := (abs_le.mp (abs_exp_sub_one_sub_id_le ((h x).trans (by linarith)))).2
    have r := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    rw [sq_abs,mul_pow |t|,sq_abs] at r
    rw [show t*v x = t*(v x-m)+t*m by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have e (x : A) : p x * (1+4*t^2+t*(v x-m)) =
      p x*(1+4*t^2) + t*(p x*v x - p x*m) := by ring
  calc
    _ ≤ ∑ x, p x * ((1+4*t^2+t*(v x-m))*exp (t*m)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (q _) (hp.1 _)
    _ = (1+4*t^2)*exp (t*m) := by
      simp_rw [← mul_assoc (p _) _ (exp _),e]
      rw [← sum_mul,sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,a,← sum_mul,hp.2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (4*t^2)]) (exp_pos _).le

def potential (t : ℝ) (m : T → ℝ) :=
  ∑ j, (exp (t*m j) + exp (-t*m j))

theorem simultaneous_step {p : A → ℝ} (hp : Law p) {v : A → T → ℝ} {m : T → ℝ} {t : ℝ}
    (a : ∀ j, ∑ b, p b * v b j = m j) (b : ∀ x j, |v x j - m j| ≤ 2) (u : |t| ≤ 1/2) :
    ∃ x, potential t (v x) ≤ exp (4*t^2) * potential t m := by
  obtain ⟨x,h⟩ := pick hp (fun x => potential t (v x))
  refine ⟨x,h.trans ?_⟩
  simp only [potential,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  have l := step_exp hp (v:=fun x => v x j) (a j) (fun x => b x j) u
  have r := step_exp hp (v:=fun x => v x j) (a j) (fun x => b x j)
    (show |-t| ≤ 1/2 by simpa only [abs_neg] using u)
  rw [neg_sq] at r
  simp only [mul_add,sum_add_distrib]
  exact add_le_add l r

end Mosaic
