module

public import Hyperbolic.GlobalStatement

/-! Local finiteness from finite mean (Section 6.1 of the paper). A
covering can now be any counting measure of the relevant members, with
local finiteness and even countability absent from the hypotheses. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ}

def Arrangement {ι : Type*} (q b : ℝ) (p : ι → X d) (ξ : Measure (X d)) :=
  (∀ j, 0 < time (p j) ∧ L (p j) (p j) = q) ∧
  (∀ x, Point x → ∃ j, L x (p j) ≤ b) ∧
  ∀ s, MeasurableSet s → ξ s = ∑' j, if p j ∈ s then (1:ℝ≥0∞) else 0

def UnrestrictedMean (f : Frame d) (q b : ℝ) (U : Simplex d) :=
  ∀ (ρ : Measure (Measure (X d))) [IsProbabilityMeasure ρ], InvariantLaw ρ →
    (∀ᵐ ξ ∂ρ, ∃ (ι : Type) (p : ι → X d), Arrangement q b p ξ) → ∀ o, Point o →
      modelDensity f b U ≤ ∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ

def UnrestrictedBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (p : X d) (f : Frame d), Point p → Adapted f p →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      UnrestrictedMean f 1 (cosh r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      UnrestrictedMean f 0 1 U)

end Hyp
