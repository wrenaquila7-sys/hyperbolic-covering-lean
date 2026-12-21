module

public import Hyperbolic.MetricGlobalStatement

/-! The local ideal comparison in metric volume. The incident sector
may extend across the opposite facet. Each horoball includes its scale. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
namespace Hyp
variable {d : ℕ}

def horoballRatio (f : Frame d) (P : Simplex d) :=
  (∑ i, (volumeOf f ({x | x.val ∈ link P i} ∩ horoball (P i))).toReal) /
    (volumeOf f (simplexOf f P)).toReal

def MetricIdealBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (p : X d) (f : Frame d), Point p → Adapted f p →
  ∀ (P U : Simplex d), IdealVerts P → (∃ x, ∀ i, x ∈ horoball (P i)) →
    IdealVerts U → IdealReference U →
    let D := (intersectionDensity f U (fun i => horoball (U i))).toReal
    edgeMean P ≤ idealEdge d ∧
    (idealEdge d / edgeMean P) ^ (((d:ℝ)-1)/2) * D ≤ horoballRatio f P ∧
    (horoballRatio f P = D ↔
      ∃ e : HyperPoint d ≃ᵢ HyperPoint d, ∀ i x, x ∈ horoball (P i) ↔ e x ∈ horoball (U i))

end Hyp
