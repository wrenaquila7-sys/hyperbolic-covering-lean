module

public import Hyperbolic.LawStatement
public import Hyperbolic.Selection

/-! Borel tests for all marked simplices to be regular with one fixed
pairing c (Regular P c: the pairing of any two distinct vertices is c;
for c = edgeAt d r, or idealEdge d for horoballs, this makes them
congruent to T_r with their members) and all labels to occur in at least
one simplex. -/

@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Hyp
variable {d : ℕ} {p : Family d} {w : Marks} {c : ℝ}

lemma allRegular_iff :
    AllRegular p w c ↔
      (∀ I, ¬chosen p w I ∨ ∀ i j, i ≠ j → L (p (I i)) (p (I j)) = c) ∧
      (∀ j, ∃ I, chosen p w I ∧ j ∈ range I) := by
  constructor
  · intro h
    refine ⟨fun I => or_iff_not_imp_left.mpr fun hh i j hij => ?_,fun j => ?_⟩
    · obtain ⟨P,hP⟩ := not_not.mp hh
      rw [← hP.cols i,← hP.cols j]
      exact h.1 P ⟨I,hP⟩ i j hij
    obtain ⟨I,P,hP,hj⟩ := h.2 j
    exact ⟨I,⟨P,hP⟩,hj⟩
  rintro ⟨h,h'⟩
  constructor
  · rintro P ⟨I,hP⟩ i j hij
    rw [hP.cols i,hP.cols j]
    exact (h I).resolve_left (not_not.mpr ⟨_,hP⟩) i j hij
  intro j
  obtain ⟨I,⟨P,hP⟩,hj⟩ := h' j
  exact ⟨I,P,hP,hj⟩

lemma regular_event (d : ℕ) (c : ℝ) :
    MeasurableSet {z : Family d × Marks | AllRegular z.1 z.2 c} := by
  simp only [allRegular_iff,ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [ofPred_forall,ofPred_or]
    refine MeasurableSet.iInter fun I => MeasurableSet.union
      (chosen_meas measurable_fst measurable_snd I).compl ?_
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun ?_ measurable_const
    unfold L time; fun_prop
  simp only [ofPred_forall,ofPred_exists,ofPred_and]
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iUnion
  intro I
  exact (chosen_meas measurable_fst measurable_snd I).inter (MeasurableSet.const _)

lemma regular_ae_meas (d : ℕ) (c : ℝ) :
    MeasurableSet {p : Family d | ∀ᵐ w ∂markLaw, AllRegular p w c} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := markLaw)
    (regular_event d c).compl) measurable_const

end Hyp
