module

public import Hyperbolic.MetricMembers
public import Mathlib.Topology.MetricSpace.Thickening

/-! Metric distance to a horoball (Section 5.1 of the paper). -/

@[expose] public section

noncomputable section
open Real Set Metric Filter
namespace Hyp
variable {d : ℕ} {v : X d}

lemma log_pair_le (hv : Lightlike v) (x y : HyperPoint d) :
    log (L x.val v) ≤ dist x y + log (L y.val v) := by
  obtain ⟨u,hu⟩ := hv.origin
  have hx := busemann_limit (γ := hu.curve) x hu (fun _ _ => rfl)
  have hy := busemann_limit (γ := hu.curve) y hu (fun _ _ => rfl)
  apply le_of_tendsto_of_tendsto' hx (hy.const_add (dist x y))
  intro t
  linarith [dist_triangle x y (hu.curve t)]

lemma closest_in_horoball (hv : Lightlike v) (x : HyperPoint d) :
    ∃ y ∈ horoball v, dist x y = max 0 (log (L x.val v)) := by
  let a := L x.val v
  have ha : 0 < a := point_pair_pos x.point hv.1 hv.2.ge
  rcases le_or_gt a 1 with h|h
  · exact ⟨x,h,(dist_self _).trans (max_eq_left (log_nonpos ha.le h)).symm⟩
  let u := a⁻¹ • v
  have hu : RayData x.val u := by
    refine ⟨x.point,⟨?_,?_⟩,?_⟩
    · unfold u; rw [time_smul]; exact mul_pos (inv_pos.mpr ha) hv.1
    · unfold u; rw [L_smul,L_smul_right,hv.2,mul_zero,mul_zero]
    · unfold u; rw [L_smul_right];exact inv_mul_cancel₀ ha.ne'
  have hn : 0 ≤ log a := log_nonneg h.le
  refine ⟨hu.curve (log a),?_,?_⟩
  · change L (geodesic x.val u (log a)) v ≤ 1
    have hz : L u v = 0 := by unfold u;rw [L_smul,hv.2,mul_zero]
    rw [geodesic,L_add,L_smul,L_smul,hz,mul_zero,add_zero,exp_neg,exp_log ha]
    exact (inv_mul_cancel₀ ha.ne').le
  have he : hu.curve 0 = x := HyperPoint.ext (by simp [RayData.curve,geodesic])
  have he' := hu.distance 0 (log a)
  rw [he,zero_sub,abs_neg,abs_of_nonneg hn] at he'
  exact he'.trans (max_eq_right hn).symm

theorem horoball_distance (hv : Lightlike v) (x : HyperPoint d) :
    infDist x (horoball v) = max 0 (log (L x.val v)) := by
  obtain ⟨y,hy,he⟩ := closest_in_horoball hv x
  refine le_antisymm ((infDist_le_dist_of_mem hy).trans_eq he)
    ((le_infDist ⟨y,hy⟩).mpr fun z hz => max_le dist_nonneg ?_)
  exact (log_pair_le hv x z).trans
    (add_le_of_nonpos_right (log_nonpos (point_pair_pos z.point hv.1 hv.2.ge).le hz))

#print axioms horoball_distance
end Hyp
