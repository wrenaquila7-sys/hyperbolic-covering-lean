module

public import Hyperbolic.Coordinates

/-! Countably many Borel tests suffice to decide membership in the fan. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {p : Family d} {P : Simplex d} {I : Tuple d} {w : Marks}

def chosen (p : Family d) (w : Marks) (I : Tuple d) := ∃ P, Cell p w I P

def score (p : Family d) (I : Tuple d) (a : X d) (j : ℕ) :=
  ∑ i, coordAt p I (p j) i * a i

lemma Columns.score_eq (hc : Columns p I P) (a : X d) (j : ℕ) :
    score p I a j = form P a (p j) := by
  simp only [score,hc.coord]
  rfl

lemma chosen_iff : chosen p w I ↔ (columnsMat p I).det ≠ 0 ∧
    StrictMono (w ∘ I) ∧ (∀ j, 1 ≤ score p I 1 j) ∧
    (∀ j, j ∉ range I → score p I 1 j ≠ 1 ∨ w j < score p I (w ∘ I) j) := by
  constructor
  · rintro ⟨P,h⟩
    simp only [h.cols.score_eq,← imp_iff_not_or]
    exact ⟨h.cols.det_ne,h.sorted,h.base,h.tilt⟩
  rintro ⟨hd,hs,hb,ht⟩
  obtain ⟨P,hP⟩ := basis_of_det hd
  simp only [hP.score_eq,← imp_iff_not_or] at hb ht
  exact ⟨P,hP,hs,hb,ht⟩

variable {α : Type*} [MeasurableSpace α] {u : α → Family d} {v : α → Marks}

lemma score_meas (hu : Measurable u) (I : Tuple d) {a : α → X d}
    (ha : Measurable a) (j) : Measurable fun z => score (u z) I (a z) j := by
  exact Finset.measurable_sum _ fun i _ =>
    (coord_meas hu I ((measurable_pi_apply j).comp hu) i).mul ((measurable_pi_apply i).comp ha)

lemma chosen_meas (hu : Measurable u) (hv : Measurable v) (I : Tuple d) :
    MeasurableSet {z | chosen (u z) (v z) I} := by
  have hw (j) : Measurable (fun z => v z j) := (measurable_pi_apply j).comp hv
  have hs : MeasurableSet {z | StrictMono (v z ∘ I)} := by
    simp only [StrictMono,Function.comp_apply,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (hw _) (hw _)
  have has : Measurable (fun z => v z ∘ I) := Measurable.of_eval fun i => hw (I i)
  have h1 (j) : Measurable (fun z => score (u z) I 1 j) := score_meas hu I measurable_const j
  simp only [chosen_iff,ofPred_and]
  refine MeasurableSet.inter ((measurableSet_eq_fun
    ((columns_cont I).matrix_det.measurable.comp hu) (measurable_const (a := (0:ℝ)))).compl)
    (hs.inter (MeasurableSet.inter ?_ ?_))
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (h1 j)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (h1 j) (measurable_const (a := (1:ℝ)))).compl.union
      (measurableSet_lt (hw j) (score_meas hu I has j))

lemma mass_meas (I : Tuple d) : Measurable fun p : Family d => coneMeasure d (rayAt p I) := by
  have hh : Measurable (fun p : Family d =>
      ∫⁻ x, (rayAt p I).indicator (fun _ => (1:ℝ≥0∞)) x ∂coneMeasure d) := by
    apply Measurable.lintegral_prod_right
    exact Measurable.ite (ray_meas measurable_fst I measurable_snd) measurable_const measurable_const
  have he (p : Family d) :
      (∫⁻ x, (rayAt p I).indicator (fun _ => (1:ℝ≥0∞)) x ∂coneMeasure d) =
      coneMeasure d (rayAt p I) :=
    lintegral_indicator_one (ray_meas (u := fun _ : X d => p) measurable_const I measurable_id)
  simp_rw [he] at hh
  exact hh

end Hyp
