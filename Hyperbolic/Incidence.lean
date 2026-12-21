module

public import Hyperbolic.GlobalStatement
public import Hyperbolic.Compact

/-! Equivalence of compact incidence and finite time sublevels. This
includes lightlike columns with no lower separation or scale bound. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Metric
namespace Hyp
variable {d : ℕ} {ι : Type*} {p : ι → X d} {v : X d} {q b R : ℝ}

def window (d : ℕ) (R : ℝ) := {x : X d | Point x ∧ time x ≤ R}

lemma window_compact (d : ℕ) (R : ℝ) : IsCompact (window d R) := by
  have he : window d R = {x : X d | 0 ≤ time x ∧ L x x = 1 ∧ time x ≤ R} := by
    ext x
    exact ⟨fun h => ⟨h.1.1.le,h.1.2,h.2⟩,fun h =>
      ⟨⟨h.1.lt_of_ne (time_ne (by rw [h.2.1]; norm_num)).symm,h.2.1⟩,h.2.2⟩⟩
  have hc : IsClosed (window d R) := by
    rw [he]
    exact (isClosed_le continuous_const time_cont).inter
      ((isClosed_eq diagonal_cont continuous_const).inter (isClosed_le time_cont continuous_const))
  refine (isCompact_closedBall (0 : X d) (2*R)).of_isClosed_subset hc ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (cone_norm hx.1.1 (by rw [hx.1.2]; norm_num)).trans
    (mul_le_mul_of_nonneg_left hx.2 (by norm_num))

lemma ideal_meets_window (hv : 0 < time v) (hl : L v v = 0) (hr : time v ≤ R) :
    ∃ x ∈ window d (1+R^2), L x v ≤ 1 := by
  let y := axis d + (time v / 2) • v
  have ht : time y = 1 + time v ^ 2 / 2 := by
    unfold y; rw [time_add,time_smul,axis_time]; ring
  have hs : L y y = 1 + time v ^ 2 := by
    simp only [y,L_add,L_add_right,L_smul,L_smul_right,L_comm v (axis d),axis_pair,axis_time,hl]
    ring
  have hf : Future y := ⟨by rw [ht]; positivity,by rw [hs]; positivity⟩
  have he : L y v = time v := by unfold y; rw [L_add,L_smul,axis_pair,hl];ring
  have hs1 : 1 ≤ √(L y y) := Real.le_sqrt_of_sq_le (by rw [hs]; nlinarith)
  refine ⟨_,⟨normed_point hf,?_⟩,?_⟩
  · rw [time_smul]
    refine (mul_le_of_le_one_left hf.1.le (inv_le_one_of_one_le₀ hs1)).trans ?_
    rw [ht]; nlinarith [sq_le_sq₀ hv.le (hv.le.trans hr) |>.mpr hr]
  rw [L_smul,he,inv_mul_le_iff₀ (by linarith : 0 < √(L y y)),mul_one]
  exact Real.le_sqrt_of_sq_le (by rw [hs]; linarith)

theorem compact_incidence_iff (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b)
    (hp : ∀ j, 0 < time (p j) ∧ L (p j) (p j) = q) :
    CompactIncidence p b ↔ ∀ R : ℝ, {j | time (p j) ≤ R}.Finite := by
  constructor
  · intro h R
    apply (h (window d (1+R^2)) (window_compact _ _) fun _ hx => hx.1).subset
    intro j hj
    change time (p j) ≤ R at hj
    rcases hq with rfl|rfl
    · obtain ⟨x,hx,hl⟩ := ideal_meets_window (hp j).1 (hp j).2 hj
      exact ⟨x,hx,hl.trans hb⟩
    exact ⟨p j,⟨hp j,by nlinarith [sq_nonneg (R-1/2)]⟩,(hp j).2.trans_le hb⟩
  intro h K hk hf
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hl⟩ := uniform_pair hk hne fun x hx =>
    ⟨(hf x hx).1,zero_lt_one.trans_eq (hf x hx).2.symm⟩
  apply (h (b/a)).subset
  rintro j ⟨x,hx,hj⟩
  have hq' : 0 ≤ L (p j) (p j) := by rw [(hp j).2]; rcases hq with rfl|rfl <;> norm_num
  exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact (hl x hx _ (hp j).1 hq').trans hj)

lemma GeometricCover.finite_levels (h : GeometricCover q b p)
    (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (R : ℝ) :
    {j | time (p j) ≤ R}.Finite := (compact_incidence_iff hq hb h.1).mp h.2.1 R

lemma GeometricCover.countable (h : GeometricCover q b p)
    (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) : Countable ι := by
  have ht : (Set.univ : Set ι).Countable := by
    apply (countable_iUnion fun n : ℕ => (h.finite_levels hq hb n).countable).mono
    intro j _
    obtain ⟨n,hn⟩ := exists_nat_gt (time (p j))
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  exact Set.countable_univ_iff.mp ht

end Hyp
