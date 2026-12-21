module

public import Hyperbolic.Circumcentre
public import Hyperbolic.KleinInterior
public import Hyperbolic.RayAngle
public import Hyperbolic.ChartVolume

/-! Metric version of the finite local theorem. For volume we use the
interior of the Klein convex hull and the tensor of the hyperbolic
metric. The solid angle counts directions of entering geodesics. -/

@[expose] public section

noncomputable section
open Real Metric Set MeasureTheory
namespace Hyp
variable {d : ℕ} {P : Simplex d}

def simplexHull (f : Frame d) (P : Simplex d) :=
  convexHull ℝ (range (fun i => projectTo f (P i)))

def ContainsSimplex (f : Frame d) (P : Simplex d) (r : ℝ) :=
  ∃ z : HyperPoint d, ∀ x : HyperPoint d, projectTo f x.val ∈ simplexHull f P →
    x ∈ closedBall z r

def metricVolume (f : Frame d) (P : Simplex d) :=
  ∫⁻ z : Spatial d in {z | ‖z‖ < 1 ∧ z ∈ interior (simplexHull f P)},
    ENNReal.ofReal (√(metricMatrix f z).det)

def solidRatio (f : Frame d) (g : Idx d → Frame d) (P : Simplex d) :=
  (∑ i, geodesicAngle (g i) P i) / (metricVolume f P).toReal

def meanCosh (h : FiniteVerts P) :=
  exp ((∑ i, ∑ j, if i = j then 0 else log (cosh (dist (vertex h i) (vertex h j)))) /
    ((d+1 : ℝ)*d))

def MetricBallBound : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ r : ℝ, 0 < r → ∀ (p : X d) (f : Frame d), Point p → Adapted f p →
  ∀ (P U : Simplex d) (h : FiniteVerts P) (k : FiniteVerts U),
    ContainsSimplex f P r → RegularAtRadius k r →
  ∀ g a : Idx d → Frame d, (∀ i, Adapted (g i) (P i)) → (∀ i, Adapted (a i) (U i)) →
    0 < (metricVolume f P).toReal ∧ 0 < solidRatio f a U ∧
    meanCosh h ≤ edgeAt d r ∧
    (edgeAt d r / meanCosh h) ^ (((d:ℝ)-1)/2) * solidRatio f a U ≤ solidRatio f g P ∧
    (solidRatio f g P = solidRatio f a U ↔
      ∃ e : HyperPoint d ≃ᵢ HyperPoint d, ∀ i, e (vertex h i) = vertex k i)

end Hyp
