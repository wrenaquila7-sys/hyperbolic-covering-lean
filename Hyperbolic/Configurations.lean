module

public import Hyperbolic.CountStatement
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The fibres of the counting-measure map are precisely relabellings on
the space of coverings. Each occurrence counts, including duplicates. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped ENNReal Classical
namespace Hyp

variable {d : ℕ} {p p' : Family d} {q b : ℝ}

lemma config_apply (p : Family d) {s : Set (X d)} (hs : MeasurableSet s) :
    configuration p s = ∑' j, if p j ∈ s then (1:ℝ≥0∞) else 0 := by
  rw [configuration,Measure.map_apply (measurable_of_countable _) hs,← lintegral_count]
  have h : (fun j => if p j ∈ s then (1:ℝ≥0∞) else 0) =
      (p ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) := by ext j; simp [Set.indicator]
  rw [h,lintegral_indicator ((measurable_of_countable p) hs)]
  simp

lemma config_meas : Measurable (configuration (d := d)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [config_apply _ hs]
  exact Measurable.tsum fun j =>
    Measurable.ite ((measurable_pi_apply j) hs) measurable_const measurable_const

lemma configuration_perm (p : Family d) (σ : Equiv.Perm ℕ) :
    configuration (p ∘ σ) = configuration p := by
  ext s hs
  rw [config_apply _ hs,config_apply _ hs]
  exact σ.tsum_eq (fun j => if p j ∈ s then (1:ℝ≥0∞) else 0)

lemma Cover.perm (h : Cover q b p) (σ : Equiv.Perm ℕ) : Cover q b (p ∘ σ) := by
  refine ⟨fun j => h.1 (σ j),fun R => ?_,fun x hx => ?_⟩
  · exact (h.2.1 R).preimage σ.injective.injOn
  obtain ⟨j,hj⟩ := h.2.2 x hx
  exact ⟨σ.symm j,by simpa using hj⟩

lemma fibre_equiv (h : Cover q b p) (he : configuration p = configuration p') (x : X d) :
    Nonempty ({i // p' i = x} ≃ {i // p i = x}) := by
  let s := {i | p i = x}
  let t := {i | p' i = x}
  have hs : s.Finite := (h.2.1 (time x)).subset fun i (hi : p i = x) => le_of_eq (congrArg time hi)
  have heq : Measure.count s = Measure.count t := by
    have hh := congrArg (fun ξ : Measure (X d) => ξ {x}) he
    simp only [configuration,Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton x)] at hh
    exact hh
  have ht : t.Finite := Measure.count_apply_lt_top.mp (heq ▸ Measure.count_apply_lt_top.mpr hs)
  let := hs.fintype
  let := ht.fintype
  rw [Measure.count_apply_finite s hs,Measure.count_apply_finite t ht] at heq
  have hn : ht.toFinset.card = hs.toFinset.card := Nat.cast_injective heq.symm
  have hc : Fintype.card t = Fintype.card s := by
    rwa [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,
      Set.ncard_eq_toFinset_card t ht,Set.ncard_eq_toFinset_card s hs]
  exact ⟨Fintype.equivOfCardEq hc⟩

lemma Cover.relabel (h : Cover q b p) (he : configuration p = configuration p') :
    ∃ σ : Equiv.Perm ℕ, p ∘ σ = p' := by
  let f := fun x => (fibre_equiv h he x).some
  refine ⟨(Equiv.sigmaFiberEquiv p').symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv p)),?_⟩
  funext j
  exact (f (p' j) ⟨j,rfl⟩).property

lemma IsCovering.cover (h : IsCovering q b (configuration p)) : Cover q b p := by
  obtain ⟨r,hr,he⟩ := h
  obtain ⟨σ,hσ⟩ := hr.relabel he
  exact hσ ▸ hr.perm σ

end Hyp
