module

public import Hyperbolic.CoverStatement
public import Hyperbolic.Regular

/-! Lorentz signs, rays and the enclosing radius in the two cases. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace Hyp

variable {d : ℕ} {P : Simplex d} {x p : X d} {b q : ℝ}

lemma time_cont : Continuous (time (d := d)) := by unfold time; fun_prop

lemma L_cont : Continuous (fun p : X d × X d => L p.1 p.2) := by
  unfold L time
  fun_prop

lemma future_open (d : ℕ) : IsOpen {x : X d | Future x} :=
  (isOpen_lt (continuous_const (y := 0)) time_cont).inter
    (isOpen_lt (continuous_const (y := 0)) diagonal_cont)

lemma member_meas (p : X d) (b : ℝ) : MeasurableSet (member b p) :=
  (measurableSet_lt (measurable_const (a := (0:ℝ))) (pair_cont p).measurable).inter
    (measurableSet_le ((pair_cont p).pow 2).measurable
      ((continuous_const (y := b^2)).mul diagonal_cont).measurable)

lemma rays_meas (P : Simplex d) : MeasurableSet (rays P) := by
  simp only [rays,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (coord_cont P i).measurable

lemma representation (P : Simplex d) (x : X d) : combine P (P.equivFun x) = x := by
  rw [combine_eq,LinearEquiv.symm_apply_apply]

lemma normed_point (hx : Future x) : Point ((√(L x x))⁻¹ • x) := by
  have hh := sqrt_pos.mpr hx.2
  rw [Point,time_smul,L_smul,L_smul_right]
  refine ⟨mul_pos (inv_pos.mpr hh) hx.1,?_⟩
  rw [← mul_assoc,← sq,inv_pow,sq_sqrt hx.2.le,inv_mul_cancel₀ hx.2.ne']

lemma future_pair (hx : Future x) (hp : 0 < time p) (hl : 0 ≤ L p p) : 0 < L x p := by
  have hh := point_pair_pos (normed_point hx) hp hl
  rw [L_smul] at hh
  exact pos_of_mul_pos_right hh (by positivity)

lemma time_ne (hx : 0 < L x x) : time x ≠ 0 := by
  intro he
  have hne : x ≠ 0 := by rintro rfl; simp [L,time] at hx
  exact (neg_of_time_zero he hne).not_ge hx.le

lemma member_future (hp : 0 < time p) (hl : 0 ≤ L p p)
    (hx : x ∈ member b p) : Future x := by
  have hx1 := hx.1
  have hx2 := pos_of_mul_pos_right ((sq_pos_of_pos hx1).trans_le hx.2) (sq_nonneg b)
  refine ⟨?_,hx2⟩
  rcases lt_or_gt_of_ne (time_ne hx2) with hn|hn
  · have hneg : Future ((-1:ℝ) • x) := by
      rw [Future,time_smul,L_smul,L_smul_right]
      exact ⟨by linarith,by linarith⟩
    have h := future_pair hneg hp hl
    rw [L_smul,L_comm x p] at h
    linarith
  exact hn

lemma member_point (hx : Point x) (hp : 0 < time p) (hl : 0 ≤ L p p) (hb : 0 < b) :
    x ∈ member b p ↔ L x p ≤ b := by
  have h := point_pair_pos hx hp hl
  rw [member,mem_ofPred_eq,L_comm p x,hx.2,mul_one,and_iff_right h]
  exact sq_le_sq₀ h.le hb.le

lemma member_smul (p x : X d) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    t • x ∈ member b p ↔ x ∈ member b p := by
  simp only [member,mem_ofPred_eq,L_smul,L_smul_right,mul_pos_iff_of_pos_left ht,mul_pow]
  rw [show b^2 * (t*(t*L x x)) = t^2 * (b^2 * L x x) by ring,
    mul_le_mul_iff_right₀ (sq_pos_of_pos ht)]

lemma Shape.rays_future (hd : 2 ≤ d) (h : Shape P q) (hx : x ∈ rays P) : Future x := by
  let t := P.equivFun x
  have ht : ∀ i, 0 < t i := hx
  have he : combine P t = x := representation P x
  rw [Future,← he,← quad_gram,← axis_pair,combine,L_sum_right]
  constructor
  · apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    rw [L_smul_right,axis_pair]
    exact mul_pos (ht i) (h.future i)
  · apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    obtain ⟨j,hj⟩ := exists_other hd i
    exact Finset.sum_pos' (fun k _ => mul_nonneg
      (mul_nonneg (h.all _ _) (ht i).le) (ht k).le)
      ⟨j,Finset.mem_univ _,mul_pos (mul_pos (h.pos _ _ hj) (ht i)) (ht j)⟩

end Hyp
