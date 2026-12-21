module

public import Hyperbolic.SphereArea
public import Hyperbolic.Rays
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Metric directions at a vertex. A unit spatial direction in the
adapted frame determines a unit speed geodesic with that velocity. -/

@[expose] public section

noncomputable section
open Real Metric Set
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {w : Spatial d}

def radialLine (f : Frame d) (w : Spatial d) (t : ℝ) := f (cosh t,sinh t • w)

lemma radial_eq (hf : Adapted f p) (w : Spatial d) (t : ℝ) :
    radialLine f w t = geodesic p (f (1,w)) t := by
  rw [radialLine,geodesic,← hf.origin,← map_smul,← map_smul,← map_add]
  exact congrArg f (Prod.ext (by simp [← cosh_sub_sinh]) (by simp))

lemma unit_light (hp : Point p) (hf : Adapted f p) (hw : ‖w‖ = 1) :
    RayData p (f (1,w)) := by
  have h := hf.normal 1 w
  exact ⟨hp,light_sign hp (by rw [hf.square,hw,sub_self]) h,h⟩

theorem radial_isometry (hp : Point p) (hf : Adapted f p) (hw : ‖w‖ = 1) :
    ∃ γ : ℝ → HyperPoint d, Isometry γ ∧ ∀ t, (γ t).val = radialLine f w t := by
  have h := unit_light hp hf hw
  exact ⟨h.curve,Isometry.of_dist_eq h.distance,fun t => (radial_eq hf w t).symm⟩

theorem radial_velocity (f : Frame d) (w : Spatial d) :
    HasDerivAt (radialLine f w) (f (0,w)) 0 := by
  have h : HasDerivAt (fun t : ℝ => (cosh t,sinh t • w)) (0,w) 0 := by
    simpa using (hasDerivAt_cosh 0).prodMk ((hasDerivAt_sinh 0).smul_const w)
  exact f.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem radial_complete (hf : Adapted f p) {γ : ℝ → HyperPoint d} (hr : UnitSpeedRay γ)
    (ho : (γ 0).val = p) :
    ∃ w : Spatial d, ‖w‖ = 1 ∧ ∀ t, 0 ≤ t → (γ t).val = radialLine f w t := by
  obtain ⟨v,hv,he⟩ := hr.recover
  rw [ho] at hv he
  obtain ⟨⟨s,w⟩,rfl⟩ := f.surjective v
  have hs : s = 1 := (hf.normal s w).symm.trans hv.pairing
  subst s
  have heq := (hf.square 1 w).symm.trans hv.light.2
  refine ⟨w,by nlinarith [norm_nonneg w],fun t ht => ?_⟩
  exact (he t ht).trans (radial_eq hf w t).symm

end Hyp
