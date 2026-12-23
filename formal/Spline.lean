import Heat

/- Integrate the entropy identity on one quadratic spline segment.
The outgoing edge flux agrees exactly with the next incoming flux. -/
noncomputable section
namespace PlaneWave
open Heat Set
set_option maxHeartbeats 2500000

def arc (l u r t : ℝ) := (l+u)/2 + (u-l)*t + (r+l-2*u)/2*t^2
def velocity (l u r t : ℝ) := u-l + (r+l-2*u)*t
def primitive (l u r t : ℝ) := (l+u)/2*t + (u-l)/2*t^2 + (r+l-2*u)/6*t^3
def edge (l u : ℝ) := 4/9*phi ((l+u)/2)*(u-l)^3
def center (l u r : ℝ) := (l+4*u+r)/6

theorem arc_pos {l u r t : ℝ} (a : l ∈ Ioo (0:ℝ) 1) (b : u ∈ Ioo (0:ℝ) 1)
    (c : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) : 0 < D (arc l u r t) := by
  have pos (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      0 < arc x y z t := by
    rw [show arc x y z t = x/2*(1-t)^2 + y*(1/2+t*(1-t)) + z/2*t^2 by unfold arc; ring]
    have : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    have := ht.1
    positivity
  apply mul_pos (pos l u r a.1 b.1 c.1)
  rw [show 1-arc l u r t = arc (1-l) (1-u) (1-r) t by unfold arc; ring]
  exact pos _ _ _ (sub_pos.mpr a.2) (sub_pos.mpr b.2) (sub_pos.mpr c.2)

theorem entropy_tangent {x : ℝ} (hx : 0 < D x) (v w m B : ℝ) (hb : 0 ≤ B) :
    2*B*(2*w*v-w^2)-B^2*(m^2+(1-2*m)*x) ≤ v^4/D x := by
  have h : 2*B*v^2-B^2*D x ≤ v^4/D x := by
    rw [le_div_iff₀ hx]
    nlinarith only [sq_nonneg (v^2-B*D x)]
  refine le_trans ?_ h
  unfold D
  nlinarith only [mul_nonneg hb (sq_nonneg (v-w)),sq_nonneg (B*(x-m))]

theorem spline_dual {l u r : ℝ} (a : l ∈ Ioo (0:ℝ) 1) (b : u ∈ Ioo (0:ℝ) 1)
    (c : r ∈ Ioo (0:ℝ) 1) {B : ℝ} (hb : 0 ≤ B) :
    8/9 * (2*B*((r-l)/2)^2-B^2*D (center l u r)) + edge u r - edge l u ≤
      (r+l-2*u)^2 := by
  let w := (r-l)/2
  let m := center l u r
  let k := r+l-2*u
  let F := flux (arc l u r) (velocity l u r)
  let A := k^2+8/9*(2*B*w^2+B^2*m^2)
  let C := 8/9*4*B*w
  let J := 8/9*B^2*(1-2*m)
  let P := fun t => A*t - C*arc l u r t + J*primitive l u r t - F t
  have der (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ y, 0 ≤ y ∧ HasDerivAt P y t := by
    have h := hasDerivAt_id' t
    have i : HasDerivAt (arc l u r) (velocity l u r t) t := by
      convert ((h.const_mul (u-l)).const_add ((l+u)/2)).add
        ((h.fun_pow 2).const_mul (k/2)) using 1
      unfold velocity k; norm_num; ring
    have j : HasDerivAt (velocity l u r) k t := by
      simpa only [mul_one] using (h.const_mul k).const_add (u-l)
    have q : HasDerivAt (primitive l u r) (arc l u r t) t := by
      convert ((h.const_mul ((l+u)/2)).add ((h.fun_pow 2).const_mul ((u-l)/2))).add
        ((h.fun_pow 3).const_mul (k/6)) using 1
      unfold arc k; norm_num; ring
    have hx := arc_pos a b c ht
    have e := flux_deriv (w:=fun _ => k) hx i j
    refine ⟨_,?_,(((h.const_mul A).sub (i.const_mul C)).add (q.const_mul J)).sub e⟩
    unfold A C J
    nlinarith only [entropy_tangent hx (velocity l u r t) w m B hb,
      sq_nonneg (k-2/3*phi (arc l u r t)*(velocity l u r t)^2)]
  have mono : MonotoneOn P (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (der t ht).choose_spec.2.continuousAt.continuousWithinAt
    · exact fun t ht => (der t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨y,hy,dy⟩ := der t (interior_subset ht)
      rwa [dy.deriv]
  have e := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have e1 : F 1 = edge u r := by
    have v : velocity l u r 1 = r-u := by unfold velocity; ring
    have x : arc l u r 1 = (u+r)/2 := by unfold arc; ring
    simp only [F,flux,v,x,edge]
  have e0 : F 0 = edge l u := by simp [F,flux,arc,velocity,edge]
  simp only [P,e1,e0,A,C,J,w,m,k,primitive,arc,center] at e
  unfold D center
  linarith only [e]

def cost (l u r : ℝ) := 8/9 * (((r-l)/2)^4 / D (center l u r))

theorem spline_entropy {l u r : ℝ} (a : l ∈ Ioo (0:ℝ) 1) (b : u ∈ Ioo (0:ℝ) 1)
    (c : r ∈ Ioo (0:ℝ) 1) :
    cost l u r ≤ (r+l-2*u)^2 - edge u r + edge l u := by
  have h : 0 < D (center l u r) := by
    unfold D center
    exact mul_pos (by linarith [a.1,b.1,c.1]) (by linarith [a.2,b.2,c.2])
  let v := (r-l)/2
  let B := v^2/D (center l u r)
  have k := spline_dual a b c (show 0 ≤ B by unfold B; positivity)
  have e : 2*B*v^2-B^2*D (center l u r) = v^4/D (center l u r) := by
    unfold B
    field_simp
    ring
  change 8/9*(v^4 / D (center l u r)) ≤ _
  rw [← e]
  unfold v
  linarith only [k]
end PlaneWave
