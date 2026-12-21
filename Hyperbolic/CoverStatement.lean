module

public import Hyperbolic.Statement
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! The invariant-mean assertion in Theorem 1. Configurations are enumerated
with repetitions. Invariance is imposed only on observables independent
of the enumeration. No triangulation or marks occur in the statement. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ}
abbrev Family (d : ℕ) := ℕ → X d
def Future (x : X d) := 0 < time x ∧ 0 < L x x
def rays (P : Simplex d) := {x | ∀ i, 0 < P.repr x i}

/-- On future timelike rays this says the unit representative belongs
to the closed ball (b = cosh r) or horoball (b = 1). -/
def member (b : ℝ) (p : X d) :=
  {x | 0 < L p x ∧ (L p x)^2 ≤ b^2 * L x x}

/-- Volume on rays times the same universal radial constant at each occurrence. -/
def coneMeasure (d : ℕ) : Measure (X d) :=
  (volume.restrict {x | Future x}).withDensity (fun x => ENNReal.ofReal (exp (-L x x/2)))

/-- The regular density from the intersections in equation (1). -/
def density (b : ℝ) (U : Simplex d) : ℝ≥0∞ :=
  (∑ i, coneMeasure d (rays U ∩ member b (U i))) / coneMeasure d (rays U)

/-- Local finiteness in bounded sublevels at the time axis. -/
def Cover (q b : ℝ) (p : Family d) :=
  (∀ j, 0 < time (p j) ∧ L (p j) (p j) = q) ∧
  (∀ R : ℝ, {j | time (p j) ≤ R}.Finite) ∧
  ∀ x, Point x → ∃ j, L x (p j) ≤ b

def Motion (e : X d ≃ₗ[ℝ] X d) :=
  (∀ x y, L (e x) (e y) = L x y) ∧ ∀ x, Point (e x) ↔ Point x

def Invariant (ρ : Measure (Family d)) :=
  ∀ e : X d ≃ₗ[ℝ] X d, Motion e →
  ∀ F : Family d → ℝ≥0∞, Measurable F →
    (∀ p (σ : Equiv.Perm ℕ), F (p ∘ σ) = F p) →
    (∫⁻ p, F (e ∘ p) ∂ρ) = ∫⁻ p, F p ∂ρ

def multiplicity (b : ℝ) (p : Family d) (o : X d) : ℝ≥0∞ :=
  ∑' j, if L o (p j) ≤ b then 1 else 0

def MeanBound (d : ℕ) (q b : ℝ) (U : Simplex d) : Prop :=
  ∀ (ρ : Measure (Family d)) [IsProbabilityMeasure ρ], Invariant ρ →
    (∀ᵐ p ∂ρ, Cover q b p) → ∀ o, Point o →
      density b U ≤ ∫⁻ p, multiplicity b p o ∂ρ

def CoveringBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      MeanBound d 1 (cosh r) U) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      MeanBound d 0 1 U)

end Hyp
