module

public import Hyperbolic.StabilityStatement

/-! The equality reduction after Proposition 12 of the paper, for this
marked decomposition. This assertion does not classify the regular
tessellations by dimension. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
namespace Hyp

variable {d : ℕ}

def AllRegular (p : Family d) (w : Marks) (c : ℝ) :=
  (∀ P ∈ tiles p w, Regular P c) ∧
  (∀ j, ∃ I P, Cell p w I P ∧ j ∈ range I)

def MeanEquality (d : ℕ) (q b c : ℝ) (U : Simplex d) : Prop :=
  ∀ (ρ : Measure (Family d)) [IsProbabilityMeasure ρ], Invariant ρ →
    (∀ᵐ p ∂ρ, Cover q b p) → ∀ o, Point o →
      ((∫⁻ p, multiplicity b p o ∂ρ) = density b U ↔
        ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, AllRegular p w c)

def EqualityReduction : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      MeanEquality d 1 (cosh r) (edgeAt d r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      MeanEquality d 0 1 (idealEdge d) U)

end Hyp
