module

public import Hyperbolic.InfiniteCover
public import Hyperbolic.CountMean

/-! The invariant mean with geometric volume and compact incidence. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {q b : ℝ} {ξ : Measure (X d)} {U : Simplex d} {p : X d} {f : Frame d}

theorem covering_measure_iff (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) :
    CoveringMeasure q b ξ ↔ IsCovering q b ξ := by
  constructor
  · rintro ⟨ι,v,h,hv⟩
    obtain ⟨e,he⟩ := h.listing hd hq hb
    refine ⟨_,he,?_⟩
    ext s hs
    rw [config_apply _ hs,hv _ hs]
    exact e.tsum_eq (fun i => if v i ∈ s then (1:ℝ≥0∞) else 0)
  rintro ⟨v,hv,rfl⟩
  exact ⟨ℕ,v,⟨hv.1,(compact_incidence_iff hq hb hv.1).mpr hv.2.1,hv.2.2⟩,
    fun _ hs => config_apply _ hs⟩

lemma CountMeanBound.geometric (h : CountMeanBound d q b U) (hd : 2 ≤ d)
    (hu : Shape U q) (hp : Point p) (hf : Adapted f p) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) :
    GeometricMean f q b U := by
  intro ρ hρ hi hc o ho
  rw [← klein_density hd hp hf hu]
  exact h ρ hi (hc.mono fun _ hx => (covering_measure_iff hd hq hb).mp hx) o ho

theorem global_bound : GlobalBound := by
  intro d hd p f hp hf
  constructor
  · intro r hr U hU hu
    exact ((counting_bound d hd).1 r hr U hU hu).geometric
      hd hU.shape hp hf (.inr rfl) (one_le_cosh r)
  intro U hU hu
  exact ((counting_bound d hd).2 U hU hu).geometric
    hd hU.shape hp hf (.inl rfl) le_rfl

#print axioms global_bound
end Hyp
