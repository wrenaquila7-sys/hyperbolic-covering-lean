module

public import Hyperbolic.CountStatement
public import Hyperbolic.ModelVolumes

/-! The geometric version of the mean inequality. The index type may be
arbitrary, with repetitions allowed. The local finiteness test uses all
compact sets in the hyperboloid, and the constant uses Klein volume. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ}

def CompactIncidence {ι : Type*} (p : ι → X d) (b : ℝ) :=
  ∀ K : Set (X d), IsCompact K → (∀ x ∈ K, Point x) →
    {j | ∃ x ∈ K, L x (p j) ≤ b}.Finite

def GeometricCover {ι : Type*} (q b : ℝ) (p : ι → X d) :=
  (∀ j, 0 < time (p j) ∧ L (p j) (p j) = q) ∧ CompactIncidence p b ∧
    ∀ x, Point x → ∃ j, L x (p j) ≤ b

def CoveringMeasure (q b : ℝ) (ξ : Measure (X d)) :=
  ∃ (ι : Type) (p : ι → X d), GeometricCover q b p ∧
    ∀ s, MeasurableSet s → ξ s = ∑' j, if p j ∈ s then (1:ℝ≥0∞) else 0

def GeometricMean (f : Frame d) (q b : ℝ) (U : Simplex d) : Prop :=
  ∀ (ρ : Measure (Measure (X d))) [IsProbabilityMeasure ρ], InvariantLaw ρ →
    (∀ᵐ ξ ∂ρ, CoveringMeasure q b ξ) → ∀ o, Point o →
      modelDensity f b U ≤ ∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ

def GlobalBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (p : X d) (f : Frame d), Point p → Adapted f p →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      GeometricMean f 1 (cosh r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      GeometricMean f 0 1 U)

end Hyp
