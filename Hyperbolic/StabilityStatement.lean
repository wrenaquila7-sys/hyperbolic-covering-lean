module

public import Hyperbolic.Decomposition
public import Hyperbolic.CoverStatement

/-! Averaging identity and stability (Proposition 12 of the paper), for
the equivariant marked triangulation constructed here. A tile containing
a point means that the point is in its interior. -/

@[expose] public section

noncomputable section
open Set Real MeasureTheory
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ}

def reduced (b : ℝ) (p : Family d) (o : X d) : ℝ≥0∞ :=
  ∑' _ : {v : X d // Retained p v ∧ L o v ≤ b}, (1:ℝ≥0∞)

def deletedMean (ρ : Measure (Family d)) (b : ℝ) (o : X d) :=
  ∫⁻ p, multiplicity b p o - reduced b p o ∂ρ

def Inside (p : Family d) (w : Marks) (o : X d) (P : Simplex d) :=
  P ∈ tiles p w ∧ o ∈ rays P

def sample (g : Simplex d → ℝ≥0∞) (p : Family d) (w : Marks) (o : X d) : ℝ≥0∞ :=
  if h : ∃ P, Inside p w o P then g h.choose else 0

def typical (ρ : Measure (Family d)) (o : X d) (g : Simplex d → ℝ≥0∞) :=
  ∫⁻ p, ∫⁻ w, sample g p w o ∂markLaw ∂ρ

def gain (c : ℝ) (P : Simplex d) :=
  ENNReal.ofReal ((c / edgeMean P) ^ (((d:ℝ)-1)/2))

def edgeError (c : ℝ) (P : Simplex d) :=
  ENNReal.ofReal ((∑ i, ∑ j, if i = j then 0 else (L (P i) (P j) / c - 1)^2) /
    ((d+1:ℝ)*d))

def Averaging (d : ℕ) (q b c : ℝ) (U : Simplex d) : Prop :=
  ∀ (ρ : Measure (Family d)) [IsProbabilityMeasure ρ], Invariant ρ →
    (∀ᵐ p ∂ρ, Cover q b p) → ∀ o, Point o →
    (∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, ∃! P, Inside p w o P) ∧
    (∫⁻ p, multiplicity b p o ∂ρ) =
      deletedMean ρ b o + typical ρ o (localDensity b) ∧
    density b U * typical ρ o (gain c) ≤ typical ρ o (localDensity b) ∧
    1 + ENNReal.ofReal (((d:ℝ)-1)/8) * typical ρ o (edgeError c) ≤ typical ρ o (gain c)

def Stability : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      Averaging d 1 (cosh r) (edgeAt d r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      Averaging d 0 1 (idealEdge d) U)

end Hyp
