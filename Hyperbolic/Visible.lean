module

public import Hyperbolic.Rays
public import Hyperbolic.ConeMeasure

/-! Every nonempty member with the parameters of the theorem contains
an open set of future rays of positive mass. -/

@[expose] public section

noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {v : X d} {b q : ℝ}

lemma cone_open_pos {s : Set (X d)} (hs : IsOpen s) (hne : s.Nonempty)
    (hf : s ⊆ {x | Future x}) : 0 < coneMeasure d s := by
  rw [coneMeasure,withDensity_apply _ hs.measurableSet,Measure.restrict_restrict hs.measurableSet,
    inter_eq_self_of_subset_left hf]
  apply pos_of_ne_zero
  have hm : Measurable (fun x : X d => ENNReal.ofReal (exp (-L x x/2))) :=
    (diagonal_cont.neg.div_const 2).rexp.measurable.ennreal_ofReal
  intro hz
  obtain ⟨x,_,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hs.measure_pos volume hne).ne'
    ((lintegral_eq_zero_iff hm).mp hz)
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' he

lemma interior_point (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hs : q < b)
    (h : 0 < time v ∧ L v v = q) : ∃ x, Point x ∧ L x v < b := by
  rcases hq with rfl|rfl
  · obtain ⟨y,hy⟩ := Lightlike.origin h
    refine ⟨_,hy.unit 1,lt_of_lt_of_le ?_ hb⟩
    rw [geodesic,L_add,L_smul,L_smul,hy.pairing,hy.light.2,mul_zero,mul_one,add_zero]
    exact exp_lt_one_iff.mpr (by norm_num)
  exact ⟨v,h,h.2.trans_lt hs⟩

lemma member_pos (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hs : q < b)
    (h : 0 < time v ∧ L v v = q) : 0 < coneMeasure d (member b v) := by
  have hn : 0 ≤ L v v := by rw [h.2];rcases hq with rfl|rfl <;> norm_num
  obtain ⟨x,hx,ht⟩ := interior_point hq hb hs h
  let s := {y | 0 < L v y ∧ (L v y)^2 < b^2 * L y y}
  have h1 : Continuous (fun y => L v y ^ 2) := (pair_cont v).pow 2
  have h2 : Continuous (fun y : X d => b^2 * L y y) :=
    (continuous_const (y := b^2)).mul diagonal_cont
  have ho : IsOpen s := (isOpen_lt (continuous_const (y := 0)) (pair_cont v)).inter
    (isOpen_lt h1 h2)
  have hi : s ⊆ member b v := fun _ hy => ⟨hy.1,hy.2.le⟩
  have hp := point_pair_pos hx h.1 hn
  have hx' : x ∈ s := by
    unfold s
    rw [mem_ofPred_eq,L_comm v x,hx.2,mul_one]
    exact ⟨hp,(sq_lt_sq₀ hp.le (zero_le_one.trans hb)).mpr ht⟩
  exact (cone_open_pos ho ⟨x,hx'⟩ (fun _ hy => member_future h.1 hn (hi hy))).trans_le
    (measure_mono hi)

end Hyp
