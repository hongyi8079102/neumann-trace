import AngularGamma
import LimitKernel

noncomputable section
namespace Upper
open Real MeasureTheory Set Filter Topology
set_option maxHeartbeats 1400000

def angularDegree (d : ℕ) := ((d:ℝ)-3)/2
def shellRadius (d : ℕ) (s : ℝ) := √(1-2*s/(d:ℝ))
def radiusProduct (d : ℕ) (z : Pair) := shellRadius d z.1 * shellRadius d z.2
def angularScale (d : ℕ) (y : ℝ) (z : Pair) := 2*y/radiusProduct d z / (d:ℝ)^2

/-- The density after moving from normalized volume to Lebesgue depth. -/
def radialG (d : ℕ) (y : ℝ) (z : Pair) :=
  exp (-((2*(z.2-z.1)/(shellRadius d z.1 + shellRadius d z.2))^2)/(8*y)) /
    √(8*π*y*radiusProduct d z) * angularFactor (angularDegree d) (angularScale d y z)

variable {ι : Type*} {l : Filter ι} {D : ι → ℕ} {y : ℝ}

theorem angular_limit {K A : ι → ℝ} {c : ℝ}
    (hk : ∀ᶠ i in l, 1 ≤ K i) (ha : ∀ᶠ i in l, 0 ≤ A i)
    (u : Tendsto (fun i => A i*K i) l (𝓝 0))
    (v : Tendsto (fun i => A i*(K i+1)) l (𝓝 0))
    (w : Tendsto (fun i => A i*K i*(K i+1)) l (𝓝 c)) :
    Tendsto (fun i => angularFactor (K i) (A i)) l (𝓝 (exp (-c))) := by
  have b := (tendsto_const_nhds (x:=(1:ℝ))).sub v
  have e := (tendsto_const_nhds (x:=(1:ℝ))).add u
  have h := w.neg.div b (by norm_num)
  have g := w.neg.div e (by norm_num)
  simp only [sub_zero,add_zero,div_one] at h g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.rexp g.rexp ?_ ?_
  · filter_upwards [hk,ha,v.eventually (gt_mem_nhds one_pos)] with i ki ai vi
    have p : 0 < 1-A i*(K i+1) := sub_pos.mpr vi
    refine le_trans (le_of_eq ?_) (angular_lower ki ai p)
    simp only [Pi.div_apply]
    congr 1
    rw [div_eq_iff p.ne', mul_right_comm _ (K i) (1-A i*(K i+1)),sub_mul,inv_mul_cancel₀ p.ne']
    ring
  · filter_upwards [hk,ha] with i ki ai
    have k0 : 0 ≤ K i := by linarith
    refine (angular_upper k0 ai).trans_eq ?_
    simp only [Pi.div_apply]
    congr 1
    ring

theorem degree_limit (h : Tendsto D l atTop) :
    Tendsto (fun i => angularDegree (D i)/(D i:ℝ)) l (𝓝 (1/2)) := by
  have p : Tendsto (fun i => (D i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h
  have t := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop p
  have a := ((tendsto_const_nhds (x:=(1:ℝ))).sub t).div_const 2
  rw [sub_zero] at a
  refine a.congr' ?_
  filter_upwards [p.eventually (eventually_gt_atTop 0)] with i hi
  unfold angularDegree
  rw [div_right_comm ((D i:ℝ)-3),sub_div (D i:ℝ) 3,div_self hi.ne']

theorem scale_limit (h : Tendsto D l atTop) {B : ι → ℝ} {b : ℝ} (hb : 0 < b)
    (t : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => angularFactor (angularDegree (D i)) (B i/(D i:ℝ)^2))
      l (𝓝 (exp (-(b/4)))) := by
  have p : Tendsto (fun i => (D i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h
  have r := degree_limit h
  have v := r.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop p)
  rw [add_zero] at v
  apply angular_limit
  · filter_upwards [p.eventually (eventually_ge_atTop 5)] with i hi
    unfold angularDegree
    linarith
  · filter_upwards [t.eventually (lt_mem_nhds hb)] with i hi
    exact div_nonneg hi.le (sq_nonneg _)
  · refine ((t.mul r).div_atTop p).congr' (Eventually.of_forall fun i => ?_)
    ring
  · refine ((t.mul v).div_atTop p).congr' (Eventually.of_forall fun i => ?_)
    ring
  · have w := (t.mul r).mul v
    rw [show b*(1/2)*(1/2) = b/4 by ring] at w
    refine w.congr' (Eventually.of_forall fun i => ?_)
    ring

theorem radius_limit (h : Tendsto D l atTop) {f : ι → ℝ} {s : ℝ} (t : Tendsto f l (𝓝 s)) :
    Tendsto (fun i => shellRadius (D i) (f i)) l (𝓝 1) := by
  have p : Tendsto (fun i => (D i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h
  simpa only [sub_zero,Real.sqrt_one] using
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ((t.const_mul 2).div_atTop p)).sqrt

theorem radial_limit (hy : 0 < y) (h : Tendsto D l atTop) {Z : ι → Pair}
    {z : Pair} (t : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => radialG (D i) y (Z i)) l (𝓝 (G y z)) := by
  have p : Tendsto (fun i => (Z i).1) l (𝓝 z.1) := (continuous_fst.tendsto z).comp t
  have q : Tendsto (fun i => (Z i).2) l (𝓝 z.2) := (continuous_snd.tendsto z).comp t
  have r := radius_limit h p
  have s := radius_limit h q
  have m := r.mul s
  have b := (tendsto_const_nhds (x:=2*y)).div m (by norm_num)
  rw [one_mul,div_one] at b
  have a := scale_limit h (by positivity) b
  have v := ((q.sub p).const_mul 2).div (r.add s) (by norm_num)
  have f := ((v.pow 2).neg.div_const (8*y)).rexp
  have g := (m.const_mul (8*π*y)).sqrt
  convert ((f.div g (by positivity)).mul a) using 2
  unfold G
  rw [one_mul,mul_one,div_mul_eq_mul_div,← exp_add,sub_sq_comm z.1 z.2]
  ring_nf

theorem radial_uniform {W : Pair → ℝ} (hw : Continuous W) (hy : 0 < y) :
    TendstoUniformlyOn (fun d z => W z * radialG d y z) (fun z => W z * G y z)
      atTop (window ×ˢ window) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc.prod isCompact_Icc),tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z _
  have t : Tendsto (@Prod.snd ℕ Pair) (atTop ×ˢ 𝓝[window ×ˢ window] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have c : Continuous (G y) := by unfold G; fun_prop
  have w := (hw.tendsto z).comp t
  exact ((w.mul ((c.tendsto z).comp t)).prodMk_nhds
    (w.mul (radial_limit hy tendsto_fst t))).mono_right (nhds_le_uniformity _)

end Upper
