module

public import Hyperbolic.MetricSpeed
public import Hyperbolic.MetricDensity

/-! On homogeneous sets, integrate the normalised hyperboloid chart
with the volume form of the tensor defined by infinitesimal distance. -/

@[expose] public section

noncomputable section
open Real Filter Topology MeasureTheory Set
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {z : Spatial d}

theorem klein_speed (hp : Point p) (hf : Adapted f p) (hz : ‖z‖ < 1) (u : Spatial d) :
    Tendsto (fun t : ℝ => hyperDist (kleinMap f (z + t • u)) (kleinMap f z) / |t|)
      (𝓝[≠] (0:ℝ)) (𝓝 (√(kleinMetric f z u u))) := by
  let g := fun t : ℝ => z + t • u
  have he : g 0 = z := by simp [g]
  have hg : HasDerivAt g u 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z)
  have hm : HasFDerivAt (kleinMap f) (fderiv ℝ (kleinMap f) z) (g 0) := by
    rw [he]; exact (klein_differentiable f hz).hasFDerivAt
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), Point (kleinMap f (g t)) := by
    have ht := hg.continuousAt.norm
    filter_upwards [ht.eventually (gt_mem_nhds (show ‖g 0‖ < 1 by rwa [he]))] with t ht'
    exact klein_point hp hf ht'
  have h := metric_speed (hm.comp_hasDerivAt 0 hg) hh
  simp only [Function.comp_apply,he] at h
  exact h

def inducedVolume (f : Frame d) (s : Set (X d)) :=
  ∫⁻ z : Spatial d in {z | ‖z‖ < 1 ∧ kleinMap f z ∈ s},
    ENNReal.ofReal (√(metricMatrix f z).det)

theorem induced_volume (hf : Adapted f p) {s : Set (X d)} (hs : Homogeneous s) :
    kleinVolume f s = inducedVolume f s := by
  have he : {z : Spatial d | ‖z‖ < 1 ∧ f (1,z) ∈ s} = {z | ‖z‖ < 1 ∧ kleinMap f z ∈ s} := by
    ext z
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hz => (hs _ _ (inv_pos.mpr (sqrt_pos.mpr (norm_gap hz)))).symm
  rw [klein_as_metric_volume hf,he]
  rfl

#print axioms klein_speed
#print axioms induced_volume
end Hyp
