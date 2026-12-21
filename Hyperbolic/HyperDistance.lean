module

public import Hyperbolic.Reflection
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The metric on the hyperboloid. The finite incidence tests are
exactly closed metric balls. -/

@[expose] public section

noncomputable section
open Real Metric Set
namespace Hyp
variable {d : ℕ} {x y z : X d} {r : ℝ}

def hyperDist (x y : X d) := arcosh (L x y)

lemma Point.one_le (hx : Point x) (hy : Point y) : 1 ≤ L x y := by
  have h := point_pair_pos hx hy.1 (by rw [hy.2]; norm_num)
  have hh := reverse_sq hx y
  rw [hy.2] at hh
  nlinarith

lemma Point.eq (hx : Point x) (hy : Point y) (h : L x y = 1) : x = y := by
  by_contra he
  have ht : L x (x-y) = 0 := by rw [L_sub_right,hx.2,h,sub_self]
  have hn := tangent_neg hx ht (sub_ne_zero.mpr he)
  rw [L_sub,ht,L_sub_right,L_comm y x,h,hy.2] at hn
  norm_num at hn

lemma cosh_hyperDist (hx : Point x) (hy : Point y) : cosh (hyperDist x y) = L x y :=
  cosh_arcosh (hx.one_le hy)

lemma hyperDist_nonneg (hx : Point x) (hy : Point y) : 0 ≤ hyperDist x y :=
  arcosh_nonneg (hx.one_le hy)

lemma hyperDist_pos (hx : Point x) (hy : Point y) (h : x ≠ y) : 0 < hyperDist x y :=
  arcosh_pos ((hx.one_le hy).lt_of_ne fun he => h (hx.eq hy he.symm))

lemma hyperDist_comm (x y : X d) : hyperDist x y = hyperDist y x := by
  rw [hyperDist,L_comm,hyperDist]

lemma hyperDist_self (hx : Point x) : hyperDist x x = 0 := by
  rw [hyperDist,hx.2,Real.arcosh_zero]

lemma hyperDist_le (hx : Point x) (hy : Point y) (hr : 0 ≤ r) :
    hyperDist x y ≤ r ↔ L x y ≤ cosh r := by
  rw [← cosh_hyperDist hx hy,cosh_le_cosh,abs_of_nonneg hr,
    abs_of_nonneg (hyperDist_nonneg hx hy)]

lemma lorentz_triangle (hx : Point x) (hy : Point y) (hz : Point z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a^2 = L y x ^ 2 - 1)
    (hb' : b^2 = L y z ^ 2 - 1) : L x z ≤ L y x * L y z + a*b := by
  have ht := reverse_sq hy (b • x + a • z)
  simp only [L_add,L_add_right,L_smul,L_smul_right,hx.2,hz.2,L_comm z x] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*a*b by positivity)
  linear_combination ht - b^2 * ha' - a^2 * hb'

theorem hyperDist_triangle (hx : Point x) (hy : Point y) (hz : Point z) :
    hyperDist x z ≤ hyperDist x y + hyperDist y z := by
  by_cases h : x = y
  · subst x; rw [hyperDist_self hy,zero_add]
  by_cases h' : y = z
  · subst z; rw [hyperDist_self hy,add_zero]
  have ha := hyperDist_pos hx hy h
  have hb := hyperDist_pos hy hz h'
  rw [hyperDist_le hx hz (add_pos ha hb).le,cosh_add,cosh_hyperDist hx hy,
    cosh_hyperDist hy hz,L_comm x y]
  refine lorentz_triangle hx hy hz (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb) ?_ ?_
  · rw [L_comm y x,← cosh_hyperDist hx hy]
    linarith [cosh_sq_sub_sinh_sq (hyperDist x y)]
  rw [← cosh_hyperDist hy hz]
  linarith [cosh_sq_sub_sinh_sq (hyperDist y z)]

@[ext] structure HyperPoint (d : ℕ) where
  val : X d
  point : Point val

instance (d : ℕ) : MetricSpace (HyperPoint d) where
  dist u v := hyperDist u.val v.val
  dist_self u := hyperDist_self u.point
  dist_comm u v := hyperDist_comm u.val v.val
  dist_triangle u v w := hyperDist_triangle u.point v.point w.point
  eq_of_dist_eq_zero {u v} h :=
    HyperPoint.ext (u.point.eq v.point ((arcosh_eq_zero_iff (u.point.one_le v.point)).mp h))

lemma point_dist (u v : HyperPoint d) : dist u v = hyperDist u.val v.val := rfl

theorem closed_ball (u v : HyperPoint d) (hr : 0 ≤ r) :
    v ∈ closedBall u r ↔ L u.val v.val ≤ cosh r := by
  rw [mem_closedBall,dist_comm,point_dist,hyperDist_le u.point v.point hr]

end Hyp
