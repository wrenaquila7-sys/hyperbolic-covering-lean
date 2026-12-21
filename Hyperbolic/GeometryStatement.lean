module

public import Hyperbolic.CoverStatement
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Comparison to standard volume and angle conventions. The chart
sends z in the open unit ball to the positive ray through f(1,z). -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Set Real
open scoped ENNReal
namespace Hyp

abbrev Spatial (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Frame (d : ℕ) := (ℝ × Spatial d) ≃ₗ[ℝ] X d
variable {d : ℕ}

structure Adapted (f : Frame d) (p : X d) : Prop where
  origin : f (1,0) = p
  normal : ∀ t z, L p (f (t,z)) = t
  square : ∀ t z, L (f (t,z)) (f (t,z)) = t^2 - ‖z‖^2
  volume : MeasurePreserving f MeasureTheory.volume MeasureTheory.volume

/-- Area on the tangent unit sphere cut out by the incident facets. -/
def sphereArea (f : Frame d) (P : Simplex d) (i : Idx d) :=
  (volume : Measure (Spatial d)).toSphere.real
    {w : sphere (0 : Spatial d) 1 | f (0,w.val) ∈ link P i}

/-- Volume of a set of rays in the Klein ball chart, with volume element
(1 − ‖z‖²)^{−(d+1)/2} dz. -/
def kleinVolume (f : Frame d) (s : Set (X d)) : ℝ≥0∞ :=
  ∫⁻ z : Spatial d in {z | ‖z‖ < 1 ∧ f (1,z) ∈ s},
    ENNReal.ofReal ((√(1 - ‖z‖^2))⁻¹ ^ (d+1))

def Homogeneous (s : Set (X d)) :=
  ∀ x, ∀ a : ℝ, 0 < a → (a • x ∈ s ↔ x ∈ s)

end Hyp
