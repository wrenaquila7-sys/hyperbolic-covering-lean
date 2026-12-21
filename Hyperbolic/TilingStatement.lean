module

public import Hyperbolic.ClosedSimplex

/-! The decomposition in Theorem 1 of the paper. All incidence tests are
geometric. Ideal vertices carry the scales of their horoballs. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ}

/-- A retained vertex is a column of minimum positive scale on its ray.
Equal copies give just one geometric vertex. -/
def Retained (p : Family d) (v : X d) :=
  v ∈ range p ∧ ∀ k (a : ℝ), 0 < a → p k = a • v → 1 ≤ a

def closedLink (P : Simplex d) (i : Idx d) := {x | ∀ j, j ≠ i → 0 ≤ P.repr x j}

/-- The face of P spanned by the columns shared with Q. -/
def sharedFace (P Q : Simplex d) :=
  {x ∈ closedRays P | ∀ i, 0 < P.repr x i → P i ∈ range Q}

structure Tiling (p : Family d) (b : ℝ) (U : Simplex d) (S : Set (Simplex d)) : Prop where
  countable : S.Countable
  locally_finite : ∀ K : Set (X d), IsCompact K → (∀ x ∈ K, Point x) →
    {P ∈ S | ∃ x ∈ K, x ∈ closedRays P}.Finite
  covers : ∀ x, Point x → ∃ P ∈ S, x ∈ closedRays P
  faces : ∀ P ∈ S, ∀ Q ∈ S, closedRays P ∩ closedRays Q = sharedFace P Q
  interiors : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint (rays P) (rays Q)
  vertices : ∀ P ∈ S, ∀ i, Retained p (P i)
  common : ∀ P ∈ S, Common P b
  comparison : ∀ P ∈ S, density b U ≤ localDensity b P
  links : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → ∀ i j, P i = Q j → Disjoint (link P i) (link Q j)
  fill : ∀ v, Retained p v → ∀ x, Point x →
    ∃ P ∈ S, ∃ i, P i = v ∧ x ∈ closedLink P i

def DecompositionBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    (∀ r : ℝ, 0 < r → ∀ U : Simplex d, FiniteVerts U → Regular U (edgeAt d r) →
      ∀ p : Family d, Cover 1 (cosh r) p → ∃ S, Tiling p (cosh r) U S) ∧
    (∀ U : Simplex d, IdealVerts U → Regular U (idealEdge d) →
      ∀ p : Family d, Cover 0 1 p → ∃ S, Tiling p 1 U S)

end Hyp
