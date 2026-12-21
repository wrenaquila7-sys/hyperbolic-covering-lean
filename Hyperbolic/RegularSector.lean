module

public import Hyperbolic.Future

/-! In a regular reference simplex the sectors are exactly the
intersections in equation (1). -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Hyp

variable {d : ℕ} {q b c : ℝ} {U : Simplex d}

def sector (b : ℝ) (P : Simplex d) (i : Idx d) := link P i ∩ member b (P i)

lemma sector_meas (b : ℝ) (P : Simplex d) (i) : MeasurableSet (sector b P i) :=
  (link_meas P i).inter (member_meas _ _)

lemma Shape.sector_future {P : Simplex d} (h : Shape P q) (i : Idx d) :
    sector b P i ⊆ {x | Future x} :=
  fun _ hx => member_future (h.future i) (h.all i i) hx.2

lemma combine_split (P : Simplex d) (i : Idx d) (t : X d) :
    combine P t = combine P (rest i t) + t i • P i := by
  have h (j) : t j • P j = rest i t j • P j + if j = i then t i • P i else 0 := by
    by_cases e : j = i <;> simp [rest,e]
  rw [combine,combine]
  conv_lhs => arg 2; ext j; rw [h j]
  rw [Finset.sum_add_distrib]
  simp

lemma regular_rest (hu : Regular U c) (i : Idx d) (t : X d) :
    L (U i) (combine U (rest i t)) = c*others i t := by
  rw [combine,L_sum_right,others,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L_smul_right]
  by_cases e : j = i
  · simp [rest,e]
  rw [hu i j (Ne.symm e),mul_comm]

lemma regular_norm_le (h : Shape U q) (hu : Regular U c) (hqc : q < c)
    (t : X d) (ht : ∀ j, 0 ≤ t j) :
    L (combine U t) (combine U t) ≤ c * (∑ j, t j)^2 := by
  rw [← quad_gram,quad,sq,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_right_comm c,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hl : gram U i j ≤ c := by
    rw [h.table hu,model]
    split
    · exact hqc.le
    · exact le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (ht i)) (ht j)

lemma regular_sign (h : Shape U q) (hu : Regular U c) (hqc : q < c)
    (i : Idx d) (t : X d) (hi : t i ≤ 0) (ht : ∀ j, j ≠ i → 0 < t j)
    (hs : 0 < L (U i) (combine U t)) :
    c * L (combine U t) (combine U t) ≤ (L (U i) (combine U t))^2 := by
  have hc := h.nonneg.trans hqc.le
  have hn (j) : 0 ≤ rest i t j := by
    by_cases e : j = i
    · simp [e,rest]
    simpa [rest,e] using (ht j e).le
  have hrest := regular_norm_le h hu hqc (rest i t) hn
  change _ ≤ c * (others i t)^2 at hrest
  have ho : 0 ≤ others i t := Finset.sum_nonneg fun j _ => hn j
  have he : L (U i) (U i) = q := h.diag i
  rw [combine_split U i t] at hs ⊢
  simp only [L_add,L_add_right,L_smul,L_smul_right,
    L_comm (combine U (rest i t)) (U i), regular_rest hu, he] at hs ⊢
  have h1 := mul_nonpos_of_nonpos_of_nonneg hi
    (show 0 ≤ t i*q + 2*c*others i t by linarith [mul_nonneg hc ho])
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqc.le) h1
  linarith [mul_le_mul_of_nonneg_left hrest hc]

theorem regular_sector (h : Shape U q) (hu : Regular U c) (hqc : q < c)
    (hbc : b^2 < c) (i : Idx d) : sector b U i = rays U ∩ member b (U i) := by
  ext x
  constructor
  · rintro ⟨hl,hm⟩
    refine ⟨fun j => ?_,hm⟩
    by_cases hj : j = i
    · subst j
      by_contra! hi
      have he := regular_sign h hu hqc i (U.equivFun x) hi hl
      rw [representation] at he
      have hx := member_future (h.future i) (h.all i i) hm
      exact (mul_lt_mul_of_pos_right hbc hx.2).not_ge ((he hm.1).trans hm.2)
    exact hl j hj
  · exact fun hx => ⟨fun j _ => hx.1 j,hx.2⟩

lemma reference_gap (hqc : q < c) (he : q + d*c = (d+1:ℝ)*b^2) : b^2 < c := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (d+1:ℝ) by positivity)
  linarith

end Hyp
