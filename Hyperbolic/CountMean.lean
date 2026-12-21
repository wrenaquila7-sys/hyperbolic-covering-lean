module

public import Hyperbolic.Enumerate
public import Hyperbolic.TransportMean

/-! Transport of an invariant counting-measure law to a sequence law. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {q b : ℝ} {ρ : Measure (Measure (X d))} {U : Simplex d}
  {F : Measure (X d) → Family d}

lemma listing_map (hF : Measurable F) (h : ∀ᵐ ξ ∂ρ, configuration (F ξ) = ξ) :
    (ρ.map F).map configuration = ρ := by
  rw [Measure.map_map config_meas hF]
  exact (Measure.map_congr (g := id) h).trans Measure.map_id

lemma listing_cover (hF : Measurable F) (h : ∀ᵐ ξ ∂ρ, configuration (F ξ) = ξ)
    (hc : ∀ᵐ ξ ∂ρ, IsCovering q b ξ) : ∀ᵐ p ∂ρ.map F, Cover q b p := by
  rw [← listing_map hF h] at hc
  exact (ae_of_ae_map config_meas.aemeasurable hc).mono (fun _ h' => h'.cover)

lemma listing_invariant (hF : Measurable F) (h : ∀ᵐ ξ ∂ρ, configuration (F ξ) = ξ)
    (hc : ∀ᵐ ξ ∂ρ, IsCovering q b ξ) (hi : InvariantLaw ρ) : Invariant (ρ.map F) := by
  intro e he g hg hperm
  have hm : Measurable e := e.toLinearMap.continuous_of_finiteDimensional.measurable
  have hmove := Measure.measurable_map e hm
  have hcomp : Measurable (fun p : Family d => e ∘ p) :=
    Measurable.of_eval fun j => hm.comp (measurable_pi_apply j)
  have hg' : Measurable (fun p : Family d => g (e ∘ p)) := hg.comp hcomp
  rw [lintegral_map hg' hF,lintegral_map hg hF]
  have hh : ∀ᵐ ξ ∂ρ, configuration (F (ξ.map e)) = ξ.map e ∧ IsCovering q b (ξ.map e) := by
    refine ae_of_ae_map (μ := ρ) (p := fun ξ => configuration (F ξ) = ξ ∧ IsCovering q b ξ)
      hmove.aemeasurable ?_
    rw [hi e he]
    exact h.and hc
  refine Eq.trans ?_ ((lintegral_map (hg.comp hF) hmove).symm.trans
    (congrArg (fun μ => ∫⁻ ξ, g (F ξ) ∂μ) (hi e he)))
  apply lintegral_congr_ae
  filter_upwards [h,hh] with ξ hξ h'
  have hp : Cover q b (F (ξ.map e)) := IsCovering.cover (h'.1.symm ▸ h'.2)
  have heq : configuration (F (ξ.map e)) = configuration (e ∘ F ξ) := by
    rw [h'.1,← congrArg (fun ν : Measure (X d) => ν.map e) hξ]
    exact Measure.map_map hm (measurable_of_countable _)
  obtain ⟨σ,hσ⟩ := hp.relabel heq
  exact (congrArg g hσ).symm.trans (hperm _ _)

lemma MeanBound.counting (hu : MeanBound d q b U) : CountMeanBound d q b U := by
  intro ρ hρ hi hc o ho
  obtain ⟨F,hF,h⟩ := enumerate_ae hc
  have : IsProbabilityMeasure (ρ.map F) := ⟨by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine (hu (ρ.map F) (listing_invariant hF h hc hi) (listing_cover hF h hc) o ho).trans_eq ?_
  rw [lintegral_map (multiplicity_meas b o) hF]
  apply lintegral_congr_ae
  filter_upwards [h] with ξ hξ
  have hs : MeasurableSet {v | L o v ≤ b} :=
    measurableSet_le (pair_cont o).measurable measurable_const
  exact (config_apply (F ξ) hs).symm.trans (congrArg (fun ν : Measure (X d) => ν _) hξ)

theorem counting_bound : CountingBound := by
  intro d hd
  exact ⟨fun r hr U hU hu => ((covering_bound d hd).1 r hr U hU hu).counting,
    fun U hU hu => ((covering_bound d hd).2 U hU hu).counting⟩

#print axioms counting_bound

end Hyp
