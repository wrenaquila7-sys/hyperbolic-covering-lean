module

public import Hyperbolic.KleinChart
public import Hyperbolic.ClosedSimplex
public import Mathlib.Analysis.Convex.Combination

/-! Projective simplices in the Klein model. -/

@[expose] public section

noncomputable section
open Real Set Metric
namespace Hyp
variable {d : ℕ} {p v : X d} {f : Frame d} {P : Simplex d} {q : ℝ}

def projectTo (f : Frame d) (v : X d) : Spatial d :=
  ((f.symm v).1)⁻¹ • (f.symm v).2

lemma projected (hf : Adapted f p) (ht : 0 < L p v) :
    f (1,projectTo f v) = (L p v)⁻¹ • v := by
  obtain ⟨⟨t,w⟩,rfl⟩ := f.surjective v
  rw [hf.normal] at ht
  unfold projectTo
  rw [LinearEquiv.symm_apply_apply,hf.normal,← map_smul]
  exact congrArg f (Prod.ext (inv_mul_cancel₀ ht.ne').symm rfl)

lemma project_point (hp : Point p) (hf : Adapted f p) (hv : Point v) :
    ‖projectTo f v‖ < 1 ∧ kleinMap f (projectTo f v) = v := by
  have ht := point_pair_pos hp hv.1 (zero_le_one.trans_eq hv.2.symm)
  have hh := hf.square 1 (projectTo f v)
  rw [projected hf ht,L_smul,L_smul_right,hv.2,one_pow,mul_one,← sq] at hh
  have ha := inv_pos.mpr ht
  refine ⟨by nlinarith [norm_nonneg (projectTo f v)],?_⟩
  rw [kleinMap,← hh,sqrt_sq ha.le,inv_inv,projected hf ht,smul_inv_smul₀ ht.ne']

lemma project_ideal (hp : Point p) (hf : Adapted f p) (hv : 0 < time v) (hl : L v v = 0) :
    ‖projectTo f v‖ = 1 := by
  have hh := hf.square 1 (projectTo f v)
  rw [projected hf (point_pair_pos hp hv hl.ge),L_smul,L_smul_right,hl,mul_zero,mul_zero] at hh
  nlinarith [norm_nonneg (projectTo f v)]

lemma chart_convex (f : Frame d) (P : Simplex d) :
    Convex ℝ {z | f (1,z) ∈ closedRays P} := by
  intro x hx y hy a b ha hb he i
  have h : ((1:ℝ),a • x + b • y) = a • (1,x) + b • (1,y) :=
    Prod.ext (by simp [he]) rfl
  rw [h,map_add,map_smul,map_smul,map_add,map_smul,map_smul,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem klein_hull (hp : Point p) (hf : Adapted f p) (h : Shape P q) :
    convexHull ℝ (range (fun i => projectTo f (P i))) =
      {z | f (1,z) ∈ closedRays P} := by
  have ht (i) := point_pair_pos hp (h.future i) (h.all i i)
  refine le_antisymm (convexHull_min ?_ (chart_convex f P)) ?_
  · rintro _ ⟨i,rfl⟩ j
    rw [projected hf (ht i),map_smul,Finsupp.smul_apply,smul_eq_mul,P.repr_self_apply]
    exact mul_nonneg (inv_pos.mpr (ht i)).le (by split <;> norm_num)
  intro z hz
  let w := fun i => P.repr (f (1,z)) i * L p (P i)
  have hw : ∑ i, w i = 1 := (pair_expansion P p (f (1,z))).symm.trans (hf.normal _ _)
  refine mem_convexHull_of_exists_fintype w (fun i => projectTo f (P i))
    (fun i => mul_nonneg (hz i) (ht i).le) hw (fun i => mem_range_self i) ?_
  have he : (∑ i, w i • ((1:ℝ),projectTo f (P i))) = (1,z) := by
    apply f.injective
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (representation P (f (1,z)))
    unfold w
    rw [map_smul,projected hf (ht i),mul_smul,smul_inv_smul₀ (ht i).ne']
    rfl
  have hs := congrArg (LinearMap.snd ℝ ℝ (Spatial d)) he
  rw [map_sum] at hs
  exact hs

end Hyp
