module

public import Hyperbolic.RegularEvent
public import Hyperbolic.EqualityReduction
public import Hyperbolic.Global

/-! Exchange marked labels for an arbitrary measurable listing, keeping
the original counting law as the input and preserving the exact mean. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {q b c : ℝ} {p : X d} {f : Frame d} {U : Simplex d}

lemma listing_mean {ρ : Measure (Measure (X d))} {F : Measure (X d) → Family d}
    (h : Listing ρ F) (b : ℝ) (o : X d) :
    (∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ) = ∫⁻ u, multiplicity b u o ∂ρ.map F := by
  rw [lintegral_map (multiplicity_meas b o) h.1]
  apply lintegral_congr_ae
  filter_upwards [h.2] with ξ hξ
  have hs : MeasurableSet {v | L o v ≤ b} :=
    measurableSet_le (pair_cont o).measurable measurable_const
  exact (congrArg (fun ν : Measure (X d) => ν _) hξ.symm).trans (config_apply (F ξ) hs)

lemma law_averaging (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (hU : Shape U q) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b)
    (hu : SimplexInequality q b U) (ha : Averaging d q b c U) (he : MeanEquality d q b c U) :
    LawAveraging f q b c U := by
  intro ρ hρ hi h
  have hc := h.mono fun _ h' => (covering_measure_iff hd hq hb).mp h'
  refine ⟨enumerate_ae hc,fun F hF o ho => ?_⟩
  have : IsProbabilityMeasure (ρ.map F) := by
    exact ⟨by rw [Measure.map_apply hF.1 MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hi' := listing_invariant hF.1 hF.2 hc hi
  have hc' := listing_cover hF.1 hF.2 hc
  obtain ⟨h1,h2,h3,h4⟩ := ha (ρ.map F) hi' hc' o ho
  dsimp only
  rw [listing_mean hF,← klein_density hd hp hf hU]
  refine ⟨?_,h2,h3,h4,(he (ρ.map F) hi' hc' o ho).trans ?_⟩
  · have ht : ∀ᵐ u ∂ρ.map F, ∀ᵐ w ∂markLaw, Tiling u b U (tiles u w) ∧ ∃! P, Inside u w o P := by
      filter_upwards [hc',h1] with u hu' h1'
      filter_upwards [simple_ae u,h1'] with w hw h1''
      exact ⟨hu'.tiling hq (zero_lt_one.trans_le hb) hu hw,h1''⟩
    exact ae_of_ae_map hF.1.aemeasurable ht
  exact ae_map_iff hF.1.aemeasurable (regular_ae_meas d c)

theorem law_stability : LawStability := by
  intro d hd p f hp hf
  constructor
  · intro r hr U hU hu
    exact law_averaging hd hp hf hU.shape (.inr rfl) (one_le_cosh r)
      (finite_sectors hd hr hU hu) ((stability d hd).1 r hr U hU hu)
      ((equality_reduction d hd).1 r hr U hU hu)
  intro U hU hu
  exact law_averaging hd hp hf hU.shape (.inl rfl) le_rfl
    (ideal_sectors hd hU hu) ((stability d hd).2 U hU hu)
    ((equality_reduction d hd).2 U hU hu)

#print axioms law_stability
end Hyp
