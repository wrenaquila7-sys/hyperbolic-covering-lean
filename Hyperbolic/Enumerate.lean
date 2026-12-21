module

public import Hyperbolic.SortKeys

/-! A sorted entry is measurable because comparison to each real threshold
reduces to a single count evaluation. This constructs a listing from a law. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {q b : ℝ} {p : Family d}

lemma order_statistic (h : Monotone (orderKey ∘ p)) (n : ℕ) (t : ℝ) :
    orderKey (p n) < t ↔
      (n : ℝ≥0∞) < configuration p (orderKey ⁻¹' Iio t) := by
  rw [configuration,Measure.map_apply (measurable_of_countable p)
    (key_embedding.measurable measurableSet_Iio)]
  constructor
  · intro hn
    have hs : (Finset.range (n+1) : Set ℕ) ⊆ p ⁻¹' (orderKey ⁻¹' Iio t) := by
      intro j hj
      exact (h (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans_lt hn
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Measure.count_apply_finset,Finset.card_range]
    exact_mod_cast Nat.lt_succ_self n
  intro hn
  by_contra! he
  have hs : p ⁻¹' (orderKey ⁻¹' Iio t) ⊆ (Finset.range n : Set ℕ) := by
    intro j hj
    exact Finset.mem_range.mpr (lt_of_not_ge fun hj' =>
      (he.trans (h hj')).not_gt hj)
  apply hn.not_ge
  exact (measure_mono hs).trans_eq (by rw [Measure.count_apply_finset,Finset.card_range])

theorem measurable_listing {S : Set (Measure (X d))} (hS : MeasurableSet S)
    (hc : ∀ ξ ∈ S, IsCovering q b ξ) :
    ∃ F : Measure (X d) → Family d, Measurable F ∧ ∀ ξ ∈ S, configuration (F ξ) = ξ := by
  have h (ξ : S) : ∃ p : Family d, Monotone (orderKey ∘ p) ∧ configuration p = ξ.val := by
    obtain ⟨p,hp,he⟩ := hc ξ ξ.property
    rw [← he]
    exact hp.sorted
  choose f hf hg using h
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro n
    apply key_embedding.measurable_comp_iff.mp
    apply measurable_of_Iio
    intro t
    have he : (orderKey ∘ (fun ξ => f ξ n)) ⁻¹' Iio t =
        {ξ : S | (n : ℝ≥0∞) < ξ.val (orderKey ⁻¹' Iio t)} := by
      ext ξ
      change orderKey (f ξ n) < t ↔ (n : ℝ≥0∞) < ξ.val (orderKey ⁻¹' Iio t)
      rw [← hg ξ]
      exact order_statistic (hf ξ) n t
    rw [he]
    exact measurableSet_lt measurable_const ((Measure.measurable_coe
      (key_embedding.measurable measurableSet_Iio)).comp measurable_subtype_coe)
  obtain ⟨F,hF,he⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend hm
    (fun _ => inferInstance)
  refine ⟨F,hF,fun ξ hξ => ?_⟩
  have hh : F ξ = f ⟨ξ,hξ⟩ := congrFun he ⟨ξ,hξ⟩
  exact hh.symm ▸ hg ⟨ξ,hξ⟩

theorem enumerate_ae {ρ : Measure (Measure (X d))} (h : ∀ᵐ ξ ∂ρ, IsCovering q b ξ) :
    ∃ F : Measure (X d) → Family d, Measurable F ∧ ∀ᵐ ξ ∂ρ, configuration (F ξ) = ξ := by
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨F,hF,he⟩ := measurable_listing hm.compl
    (q := q) (b := b) (fun ξ hξ => by_contra fun hn => hξ (hN hn))
  refine ⟨F,hF,?_⟩
  have ha : ∀ᵐ ξ ∂ρ, ξ ∈ Nᶜ := by simpa only [ae_iff,mem_compl_iff,not_not,ofPred_mem_eq] using hz
  exact ha.mono he

end Hyp
