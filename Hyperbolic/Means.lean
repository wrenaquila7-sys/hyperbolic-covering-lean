module

public import Hyperbolic.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! Arithmetic and geometric means for the two permutation arguments. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp

variable {α : Type*} [Fintype α]

def av (x : α → ℝ) := (∑ i, x i) / Fintype.card α
def gm (x : α → ℝ) := exp (av (fun i => log (x i)))

lemma av_add (x y : α → ℝ) :
    av (fun i => x i + y i) = av x + av y := by
  rw [av, Finset.sum_add_distrib, add_div]; rfl

lemma av_sub (x y : α → ℝ) :
    av (fun i => x i - y i) = av x - av y := by
  rw [av, Finset.sum_sub_distrib, sub_div]; rfl

lemma av_neg (x : α → ℝ) : av (fun i => -x i) = -av x := by
  simp only [av, Finset.sum_neg_distrib, neg_div]

lemma av_mul (x : α → ℝ) (b : ℝ) : av (fun i => x i * b) = av x * b := by
  simp only [av, ← Finset.sum_mul, div_mul_eq_mul_div]

lemma av_sum {β : Type*} [Fintype β] (x : α → β → ℝ) :
    av (fun i => ∑ j, x i j) = ∑ j, av (fun i => x i j) := by
  simp only [av, ← Finset.sum_div]
  rw [Finset.sum_comm]

lemma av_mono {x y : α → ℝ} (h : ∀ i, x i ≤ y i) : av x ≤ av y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma gm_pos (x : α → ℝ) : 0 < gm x := exp_pos _

lemma gm_mul {x y : α → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    gm (fun i => x i * y i) = gm x * gm y := by
  simp_rw [gm, log_mul (hx _).ne' (hy _).ne', av_add, exp_add]

lemma gm_div {x y : α → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    gm (fun i => x i / y i) = gm x / gm y := by
  simp_rw [gm, log_div (hx _).ne' (hy _).ne', av_sub, exp_sub]

variable [Nonempty α]

lemma cardR_pos (α : Type*) [Fintype α] [Nonempty α] : 0 < (Fintype.card α : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

@[simp] lemma av_const (b : ℝ) : av (fun _ : α => b) = b := by
  simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(cardR_pos α).ne']

lemma av_strict {x y : α → ℝ} (h : ∀ i, x i ≤ y i) (h' : ∃ i, x i < y i) :
    av x < av y := by
  obtain ⟨i,hi⟩ := h'
  exact div_lt_div_of_pos_right
    (Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ i, hi⟩) (cardR_pos α)

lemma gm_const {b : ℝ} (hb : 0 < b) : gm (fun _ : α => b) = b := by
  rw [gm, av_const, exp_log hb]

lemma exp_av_aux (x : α → ℝ) :
    av (fun i => (x i - av x + 1) * exp (av x)) = exp (av x) := by
  rw [av_mul, av_add, av_sub, av_const, av_const, sub_self, zero_add, one_mul]

lemma exp_av_le (x : α → ℝ) : exp (av x) ≤ av (fun i => exp (x i)) := by
  refine (exp_av_aux x).symm.le.trans (av_mono fun i => ?_)
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  exact add_one_le_exp _

lemma exp_av_lt (x : α → ℝ) (h : ∃ i, x i ≠ av x) :
    exp (av x) < av (fun i => exp (x i)) := by
  refine (exp_av_aux x).symm.trans_lt (av_strict (fun i => ?_) ?_)
  · rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
    exact add_one_le_exp _
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    rw [← lt_div_iff₀ (exp_pos _), ← exp_sub]
    exact add_one_lt_exp (sub_ne_zero.mpr hi)

lemma gm_le {x : α → ℝ} (hx : ∀ i, 0 < x i) : gm x ≤ av x := by
  simpa only [gm, exp_log (hx _)] using exp_av_le (fun i => log (x i))

end Hyp
