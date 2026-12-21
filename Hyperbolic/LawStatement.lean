module

public import Hyperbolic.GlobalStatement
public import Hyperbolic.EqualityStatement

/-! The averaging and equality results directly for invariant laws on
counting measures. A Borel listing is proved to exist. Every such
listing works. The marks are independent uniforms on the listed copies. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ}

def Listing (ρ : Measure (Measure (X d))) (F : Measure (X d) → Family d) :=
  Measurable F ∧ ∀ᵐ ξ ∂ρ, configuration (F ξ) = ξ

def LawAveraging (f : Frame d) (q b c : ℝ) (U : Simplex d) :=
  ∀ (ρ : Measure (Measure (X d))) [IsProbabilityMeasure ρ], InvariantLaw ρ →
    (∀ᵐ ξ ∂ρ, CoveringMeasure q b ξ) →
    (∃ F, Listing ρ F) ∧ ∀ F, Listing ρ F → ∀ o, Point o →
      let D := modelDensity f b U
      let Δ := ∫⁻ ξ, ξ {v | L o v ≤ b} ∂ρ
      let μ := ρ.map F
      (∀ᵐ ξ ∂ρ, ∀ᵐ w ∂markLaw, Tiling (F ξ) b U (tiles (F ξ) w) ∧
        ∃! P, Inside (F ξ) w o P) ∧
      Δ = deletedMean μ b o + typical μ o (localDensity b) ∧
      D * typical μ o (gain c) ≤ typical μ o (localDensity b) ∧
      1 + ENNReal.ofReal (((d:ℝ)-1)/8) * typical μ o (edgeError c) ≤ typical μ o (gain c) ∧
      (Δ = D ↔ ∀ᵐ ξ ∂ρ, ∀ᵐ w ∂markLaw, AllRegular (F ξ) w c)

def LawStability : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (p : X d) (f : Frame d), Point p → Adapted f p →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      LawAveraging f 1 (cosh r) (edgeAt d r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      LawAveraging f 0 1 (idealEdge d) U)

end Hyp
