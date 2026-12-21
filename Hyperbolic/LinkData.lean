module

public import Hyperbolic.Shear

/-! Common notation for the two vertex integrals. q is 1 at finite
vertices and 0 at ideal vertices. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ} {P : Simplex d} {q : ℝ}

def denom (M : Table d) (i j : Idx d) := if j = i then 1 else M i j
def cost (M : Table d) (i : Idx d) := ∑ j, log (denom M i j)
def proj (M : Table d) (i : Idx d) : Table d :=
  fun j k => M j k / (denom M i j * denom M i k)
def scatter (M : Table d) (i : Idx d) (t : X d) :=
  quad (proj M i) (rest i t)
def bias (q : ℝ) (i : Idx d) (t : X d) :=
  -(t i * (q + (1-q)*others i t)) - (others i t)^2/2
def piece (q : ℝ) (M : Table d) (i : Idx d) (t : X d) :=
  exp (bias q i t + scatter M i t * (q/2) - cost M i)
def A (q : ℝ) (P : Simplex d) :=
  ∑ i, ∫ t, piece q (gram P) i t ∂μ (d+1)

lemma rest_cont (i : Idx d) : Continuous (rest i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simpa only [rest, ite_eq_left h] using (continuous_const : Continuous (fun _ : X d => (0:ℝ)))
  · simpa only [rest, ite_eq_right h] using (continuous_apply j : Continuous (fun t : X d => t j))

lemma others_cont (i : Idx d) : Continuous (others i) :=
  continuous_finsetSum _ fun _ _ => (continuous_apply _).comp (rest_cont i)

lemma scatter_cont (M : Table d) (i : Idx d) : Continuous (scatter M i) := by
  have h : Continuous (quad (proj M i)) := by unfold quad; fun_prop
  exact h.comp (rest_cont i)

lemma piece_cont (q : ℝ) (M : Table d) (i : Idx d) : Continuous (piece q M i) := by
  have ho := others_cont i
  have hs := scatter_cont M i
  unfold piece bias
  fun_prop

lemma Shape.denom_pos (h : Shape P q) (i j) : 0 < denom (gram P) i j := by
  rw [denom]
  split
  · exact zero_lt_one
  · exact h.pos _ _ (Ne.symm ‹_›)

lemma Shape.cost_exp (h : Shape P q) (i) :
    exp (cost (gram P) i) = ∏ j, denom (gram P) i j := by
  rw [cost,exp_sum]
  exact Finset.prod_congr rfl fun j _ => exp_log (h.denom_pos i j)

def rescale (P : Simplex d) (i : Idx d) (t : X d) : X d :=
  fun j => (denom (gram P) i j)⁻¹ * t j

lemma rescale_self (P : Simplex d) (i : Idx d) (t : X d) :
    rescale P i t i = t i := by simp [rescale,denom]

lemma rescale_rest (P : Simplex d) (i : Idx d) (t : X d) (j) :
    rest i (rescale P i t) j = (denom (gram P) i j)⁻¹ * rest i t j := by
  by_cases e : j = i <;> simp [rest,rescale,e]

lemma rescale_norm (P : Simplex d) (i : Idx d) (t : X d) :
    L (combine P (rest i (rescale P i t))) (combine P (rest i (rescale P i t))) =
      scatter (gram P) i t := by
  rw [← quad_gram,scatter]
  unfold quad
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [rescale_rest,rescale_rest,proj, div_eq_mul_inv,mul_inv]
  ring

lemma Shape.rescale_pair (h : Shape P q) (i : Idx d) (t : X d) :
    L (P i) (combine P (rest i (rescale P i t))) = others i t := by
  rw [combine,L_sum_right,others]
  apply Finset.sum_congr rfl
  intro j _
  rw [L_smul_right,rescale_rest]
  by_cases hj : j = i
  · simp [rest,hj]
  have hp := (h.pos i j (Ne.symm hj)).ne'
  change _ * gram P i j = _
  rw [denom,ite_eq_right hj]
  field_simp

lemma others_pos (hd : 2 ≤ d) (i : Idx d) {t : X d}
    (ht : ∀ j, j ≠ i → 0 < t j) : 0 < others i t := by
  obtain ⟨j,hj⟩ := exists_other hd i
  have hn (k) : 0 ≤ rest i t k := by
    by_cases he : k = i
    · simp [rest,he]
    simpa [rest,he] using (ht k he).le
  exact Finset.sum_pos' (fun k _ => hn k)
    ⟨j, Finset.mem_univ _, by simpa [rest,hj.symm] using ht j hj.symm⟩

lemma Shape.change_link (h : Shape P q) (i : Idx d) {f : X d → ℝ} (hf : Continuous f)
    (he : ∀ t, (∀ j, 0 < t j) → f (rescale P i t) =
      exp (bias q i t + scatter (gram P) i t * (q/2))) :
    (∫ t, f t ∂μ (d+1)) = ∫ t, piece q (gram P) i t ∂μ (d+1) := by
  have hp := h.denom_pos i
  have hl := diag_change (fun j => (denom (gram P) i j)⁻¹)
    (fun j => inv_pos.mpr (hp j)) hf
  rw [Finset.prod_inv_distrib, inv_inv, ← h.cost_exp] at hl
  have hh := congrArg (fun z => z / exp (cost (gram P) i)) hl
  rw [mul_div_cancel_left₀ _ (exp_pos _).ne',← integral_div] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [pos_ae (d+1)] with t ht
  rw [piece,exp_sub,← he t ht]
  rfl

end Hyp
