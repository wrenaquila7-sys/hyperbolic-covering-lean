module

public import Hyperbolic.ArrangementStatement
public import Hyperbolic.Visible
public import Hyperbolic.Reflection
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Finitely many test points detect all the members from a bounded
part of column space. This also works at zero lightlike scale. -/

@[expose] public section

noncomputable section
open Set Real Metric MeasureTheory
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {q b : ℝ} {ρ : Measure (Measure (X d))} {o : X d}

def testSet (b : ℝ) (x : X d) := {v | L x v ≤ b}

lemma test_meas (b : ℝ) (x : X d) : MeasurableSet (testSet b x) :=
  measurableSet_le (pair_cont x).measurable measurable_const

lemma InvariantLaw.test_eq (hi : InvariantLaw ρ) (b : ℝ) {x} (ho : Point o) (hx : Point x) :
    (∫⁻ ξ, ξ (testSet b x) ∂ρ) = ∫⁻ ξ, ξ (testSet b o) ∂ρ := by
  obtain ⟨e,he,_,h⟩ := swap_points ho hx
  have hm : Measurable e := e.toLinearMap.continuous_of_finiteDimensional.measurable
  refine Eq.trans (congrArg (fun ν => ∫⁻ ξ, ξ (testSet b x) ∂ν) (hi e he).symm) ?_
  rw [lintegral_map (Measure.measurable_coe (test_meas b x)) (Measure.measurable_map e hm)]
  have hh : e ⁻¹' testSet b x = testSet b o := by
    ext v
    simp only [testSet,mem_preimage,mem_ofPred_eq,← h,he.1]
  exact lintegral_congr fun ξ => by rw [Measure.map_apply hm (test_meas _ _),hh]

def columnWindow (d : ℕ) (q : ℝ) (n : ℕ) :=
  closedBall (0 : X d) n ∩ {v | L v v = q}

lemma columnWindow_compact (d : ℕ) (q : ℝ) (n : ℕ) : IsCompact (columnWindow d q n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_eq diagonal_cont continuous_const)

lemma finite_tests (d : ℕ) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b) (n : ℕ) :
    ∃ s : Finset {x : X d // Point x}, columnWindow d q n ⊆ ⋃ x ∈ s, testSet b x.val := by
  let V (x : {x : X d // Point x}) := {v | L x.val v < b}
  have ho (x) : IsOpen (V x) := isOpen_lt (pair_cont _) continuous_const
  have hc : columnWindow d q n ⊆ ⋃ x, V x := by
    intro v hv
    apply mem_iUnion.mpr
    rcases lt_or_ge 0 (time v) with ht|ht
    · obtain ⟨x,hx,he⟩ := interior_point hq hb hlt ⟨ht,hv.2⟩
      exact ⟨⟨x,hx⟩,he⟩
    exact ⟨⟨axis d,axis_point d⟩,(axis_pair v).trans_lt (ht.trans_lt (zero_lt_one.trans_le hb))⟩
  obtain ⟨s,hs⟩ := (columnWindow_compact d q n).elim_finite_subcover V ho hc
  exact ⟨s,hs.trans (iUnion₂_mono fun i _ v hv =>
    show L i.val v ≤ b from (show L i.val v < b from hv).le)⟩

lemma bounded_counts (hi : InvariantLaw ρ) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b)
    (ho : Point o) (he : (∫⁻ ξ, ξ (testSet b o) ∂ρ) ≠ ∞) :
    ∀ᵐ ξ ∂ρ, ∀ n : ℕ, ξ (columnWindow d q n) < ∞ := by
  apply ae_all_iff.mpr
  intro n
  obtain ⟨s,hs⟩ := finite_tests d hq hb hlt n
  have ha : ∀ᵐ ξ ∂ρ, ∀ x : s, ξ (testSet b x.val.val) < ∞ :=
    ae_all_iff.mpr fun x => ae_lt_top (Measure.measurable_coe (test_meas b _))
      ((hi.test_eq b ho x.val.property).trans_ne he)
  filter_upwards [ha] with ξ h
  refine (measure_mono hs).trans_lt ?_
  exact (measure_biUnion_finset_le (μ := ξ) s _).trans_lt
    (ENNReal.sum_lt_top.mpr fun x hx => h ⟨x,hx⟩)

end Hyp
