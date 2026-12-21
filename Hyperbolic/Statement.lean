module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-! Local simplex bounds in curvature −1. The time axis in ℝ^(d+1) is
the unit vector (1,…,1)/√(d+1). A basis means independent columns.
All cone integrals use ambient Lebesgue measure. Boundaries can be omitted. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Module
namespace Hyp

abbrev Idx (d : ℕ) := Fin (d+1)
abbrev X (d : ℕ) := Idx d → ℝ
abbrev Simplex (d : ℕ) := Basis (Idx d) ℝ (X d)
variable {d : ℕ}

def time (x : X d) := (∑ i, x i) / √(d+1 : ℝ)
def L (x y : X d) := 2 * time x * time y - ∑ i, x i * y i
def Point (x : X d) := 0 < time x ∧ L x x = 1
def FiniteVerts (P : Simplex d) := ∀ i, Point (P i)
def IdealVerts (P : Simplex d) := ∀ i, 0 < time (P i) ∧ L (P i) (P i) = 0
def Common (P : Simplex d) (b : ℝ) := ∃ z, Point z ∧ ∀ i, L z (P i) ≤ b
def Regular (P : Simplex d) (c : ℝ) := ∀ i j, i ≠ j → L (P i) (P j) = c
def edgeMean (P : Simplex d) :=
  exp ((∑ i, ∑ j, if i = j then 0 else log (L (P i) (P j))) / ((d+1 : ℝ)*d))
def edgeAt (d : ℕ) (r : ℝ) := 1 + ((d+1 : ℝ)/d) * sinh r ^ 2
def idealEdge (d : ℕ) := (d+1 : ℝ)/d

/-- Hyperbolic volume by radial disintegration on the future timelike cone. -/
def radial (k : ℕ) := ∫ t : ℝ in Ioi 0, t^k * exp (-(t^2)/2)
def vol (P : Simplex d) :=
  (∫ x in {x | ∀ i, 0 < P.repr x i}, exp (-L x x / 2)) / radial d

/-- Leave one coefficient free to keep just the incident half-spaces. -/
def link (P : Simplex d) (i : Idx d) := {x | ∀ j, j ≠ i → 0 < P.repr x j}

/-- Ordinary solid angle. For s = L(p,x) the tangent component x − sp has
squared Euclidean length s² − L(x,x). The extra normal coordinate has
unit mass ∫₀^∞ exp(−s) ds. -/
def angle (P : Simplex d) (i : Idx d) :=
  (∫ x in {x ∈ link P i | 0 < L (P i) x},
    exp (-L (P i) x - ((L (P i) x)^2 - L x x)/2)) / radial (d-1)
def ratio (P : Simplex d) := (∑ i, angle P i) / vol P

/-- Horoball L(p,u) ≤ 1 for u = x / √L(x,x), inside the incident half-spaces. -/
def horoSector (P : Simplex d) (i : Idx d) :=
  (∫ x in {x ∈ link P i | 0 < L (P i) x ∧ (L (P i) x)^2 ≤ L x x},
    exp (-L x x / 2)) / radial d
def horoRatio (P : Simplex d) := (∑ i, horoSector P i) / vol P

/-- Theorem 6, first assertion. -/
def FixedMean : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ P U : Simplex d, FiniteVerts P → FiniteVerts U →
    Regular U (edgeMean P) →
    0 < vol P ∧ 0 < ratio U ∧ ratio U ≤ ratio P ∧
      (ratio P = ratio U ↔ Regular P (edgeMean P))

/-- Theorem 6, enclosing ball and equality at the regular value. -/
def BallBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ r : ℝ, 0 < r → ∀ P U : Simplex d,
    FiniteVerts P → Common P (cosh r) → FiniteVerts U → Regular U (edgeAt d r) →
    0 < vol P ∧ 0 < ratio U ∧ edgeMean P ≤ edgeAt d r ∧
    (edgeAt d r / edgeMean P) ^ (((d:ℝ)-1)/2) * ratio U ≤ ratio P ∧
    (ratio P = ratio U ↔ Regular P (edgeAt d r))

/-- Theorem 9. The scale of each ideal column specifies its horoball. -/
def IdealBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ P U : Simplex d,
    IdealVerts P → Common P 1 → IdealVerts U → Regular U (idealEdge d) →
    0 < vol P ∧ 0 < horoRatio U ∧ edgeMean P ≤ idealEdge d ∧
    (idealEdge d / edgeMean P) ^ (((d:ℝ)-1)/2) * horoRatio U ≤ horoRatio P ∧
    (horoRatio P = horoRatio U ↔ Regular P (idealEdge d))

end Hyp
