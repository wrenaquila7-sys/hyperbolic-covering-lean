module

public import Hyperbolic.MetricStatement
public import Hyperbolic.MetricCovers
public import Hyperbolic.CountStatement

/-! The global comparison with the intersection density on the closed
regular simplex. The observables of a configuration are counts of
Borel sets of centres, or of lightlike columns for horoballs. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Metric Real
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ}

def volumeOf (f : Frame d) (S : Set (HyperPoint d)) :=
  ∫⁻ z : Spatial d in {z | ‖z‖ < 1 ∧ ∃ x ∈ S, x.val = kleinMap f z},
    ENNReal.ofReal (√(metricMatrix f z).det)

def simplexOf (f : Frame d) (P : Simplex d) :=
  {x : HyperPoint d | projectTo f x.val ∈ simplexHull f P}

def intersectionDensity (f : Frame d) (U : Simplex d) (A : Idx d → Set (HyperPoint d)) :=
  (∑ i, volumeOf f (simplexOf f U ∩ A i)) / volumeOf f (simplexOf f U)

def IdealReference (U : Simplex d) :=
  (∃ c, Regular U c) ∧ ∃ z : HyperPoint d, ∀ i, L z.val (U i) = 1

def Records {ι : Type*} (ξ : Measure (X d)) (p : ι → X d) :=
  ∀ s, MeasurableSet s → ξ s = ∑' j, if p j ∈ s then (1:ℝ≥0∞) else 0

def BallConfiguration (r : ℝ) (ξ : Measure (X d)) :=
  ∃ (ι : Type) (v : ι → HyperPoint d), MetricCover (fun i => closedBall (v i) r) ∧
    Records ξ (fun i => (v i).val)

def HoroConfiguration (ξ : Measure (X d)) :=
  ∃ (ι : Type) (p : ι → X d), (∀ i, Lightlike (p i)) ∧
    MetricCover (fun i => horoball (p i)) ∧ Records ξ p

def MetricInvariant (ρ : Measure (Measure (X d))) :=
  ∀ g : HyperPoint d ≃ᵢ HyperPoint d, ∃ e : X d ≃ₗ[ℝ] X d,
    Motion e ∧ (∀ x : HyperPoint d, e x.val = (g x).val) ∧ ρ.map (fun ξ => ξ.map e) = ρ

def MetricGlobalBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (p : X d) (f : Frame d), Point p → Adapted f p →
  ∀ (ρ : Measure (Measure (X d))) [IsProbabilityMeasure ρ], MetricInvariant ρ →
  ∀ o : HyperPoint d,
    (∀ r : ℝ, 0 < r → (∀ᵐ ξ ∂ρ, BallConfiguration r ξ) →
      ∀ (U : Simplex d) (h : FiniteVerts U), RegularAtRadius h r →
        intersectionDensity f U (fun i => closedBall (vertex h i) r) ≤
          ∫⁻ ξ, ξ {v | ∃ hv : Point v, o ∈ closedBall ⟨v,hv⟩ r} ∂ρ) ∧
    ((∀ᵐ ξ ∂ρ, HoroConfiguration ξ) →
      ∀ U : Simplex d, IdealVerts U → IdealReference U →
        intersectionDensity f U (fun i => horoball (U i)) ≤
          ∫⁻ ξ, ξ {v | Lightlike v ∧ o ∈ horoball v} ∂ρ)

end Hyp
