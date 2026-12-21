module

public import Hyperbolic.TestPoints
public import Hyperbolic.Global

/-! Finite invariant mean gives local finiteness without any assumption
that the members cover. An infinite mean satisfies the bound directly. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real Metric
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {q b : ℝ} {o : X d} {U : Simplex d} {f : Frame d}
  {ρ : Measure (Measure (X d))}

lemma labels_finite {ι : Type*} {p : ι → X d} {ξ : Measure (X d)}
    (h : ∀ s, MeasurableSet s → ξ s = ∑' j, if p j ∈ s then (1:ℝ≥0∞) else 0)
    {s} (hs : MeasurableSet s) (hf : ξ s < ∞) : (p ⁻¹' s).Finite := by
  by_contra hin
  have : Infinite (p ⁻¹' s) := infinite_coe_iff.mpr hin
  have hh : (∑' _ : p ⁻¹' s, (1:ℝ≥0∞)) ≤ ξ s := by
    rw [h s hs]
    refine le_trans ?_ (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := fun j => p j ∈ s))
      (fun j => if p j ∈ s then (1:ℝ≥0∞) else 0))
    exact tsum_le_tsum fun j => le_of_eq (ite_eq_left j.property).symm
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hh
  exact hf.not_ge hh

theorem automatic_finiteness (hi : InvariantLaw ρ) (hq : q = 0 ∨ q = 1)
    (hb : 1 ≤ b) (hlt : q < b) (ho : Point o) (he : (∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ) ≠ ∞) :
    ∀ᵐ ξ ∂ρ, ∀ {ι : Type} (p : ι → X d),
      (∀ j, 0 < time (p j) ∧ L (p j) (p j) = q) →
      (∀ s, MeasurableSet s → ξ s = ∑' j, if p j ∈ s then (1:ℝ≥0∞) else 0) →
      CompactIncidence p b := by
  filter_upwards [bounded_counts hi hq hb hlt ho he] with ξ hf
  intro ι p hp hm
  apply (compact_incidence_iff hq hb hp).mpr
  intro R
  obtain ⟨n,hn⟩ := exists_nat_gt (2*R)
  refine (labels_finite hm (columnWindow_compact d q n).measurableSet (hf n)).subset ?_
  intro j hj
  have hl : 0 ≤ L (p j) (p j) := by rw [(hp j).2]; rcases hq with rfl|rfl <;> norm_num
  refine ⟨?_,(hp j).2⟩
  rw [mem_closedBall,dist_zero_right]
  exact (cone_norm (hp j).1 hl).trans
    ((mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ 2 by norm_num)).trans hn.le)

lemma GeometricMean.unrestricted (h : GeometricMean f q b U)
    (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b) : UnrestrictedMean f q b U := by
  intro ρ hρ hi hc o ho
  by_cases he : (∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ) = ∞
  · rw [he]; exact le_top
  refine h ρ hi ?_ o ho
  filter_upwards [hc,automatic_finiteness hi hq hb hlt ho he] with ξ hξ hf
  obtain ⟨ι,p,hp,hc',hm⟩ := hξ
  exact ⟨ι,p,⟨hp,hf p hp hm,hc'⟩,hm⟩

theorem unrestricted_bound : UnrestrictedBound := by
  intro d hd x f hx hf
  constructor
  · intro r hr U hU hu
    exact ((global_bound d hd x f hx hf).1 r hr U hU hu).unrestricted
      (.inr rfl) (one_le_cosh r) (one_lt_cosh.mpr hr.ne')
  intro U hU hu
  exact ((global_bound d hd x f hx hf).2 U hU hu).unrestricted (.inl rfl) le_rfl zero_lt_one

#print axioms automatic_finiteness
#print axioms unrestricted_bound
end Hyp
