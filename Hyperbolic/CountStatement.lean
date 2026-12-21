module

public import Hyperbolic.CoverStatement
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! An invariant law on counting measures, with the sigma-field generated
by evaluation on Borel sets. No measurable listing is part of the data. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp
variable {d : ℕ}

def configuration (p : Family d) : Measure (X d) := Measure.count.map p

def IsCovering (q b : ℝ) (ξ : Measure (X d)) :=
  ∃ p : Family d, Cover q b p ∧ configuration p = ξ

def InvariantLaw (ρ : Measure (Measure (X d))) :=
  ∀ e : X d ≃ₗ[ℝ] X d, Motion e → ρ.map (fun ξ => ξ.map e) = ρ

def CountMeanBound (d : ℕ) (q b : ℝ) (U : Simplex d) : Prop :=
  ∀ (ρ : Measure (Measure (X d))) [IsProbabilityMeasure ρ], InvariantLaw ρ →
    (∀ᵐ ξ ∂ρ, IsCovering q b ξ) → ∀ o, Point o →
      density b U ≤ ∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ

def CountingBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      CountMeanBound d 1 (cosh r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      CountMeanBound d 0 1 U)

end Hyp
