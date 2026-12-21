module

public import Hyperbolic.GeometryStatement
public import Hyperbolic.Reflection
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Euclidean coordinates with one distinguished time direction. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Module WithLp
open scoped InnerProductSpace
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d}

lemma euclidean_norm (x : X d) :
    ‖toLp 2 x‖^2 = ∑ i, x i * x i := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq]

lemma axis_norm (d : ℕ) : ‖toLp 2 (axis d)‖^2 = 1 := by
  rw [euclidean_norm]
  have h := (axis_point d).2
  rw [L,axis_time] at h
  linarith

lemma axis_rotation (d : ℕ) :
    ∃ R : WithLp 2 (ℝ × Spatial d) ≃ₗᵢ[ℝ] Spatial (d+1),
      R (toLp 2 (1,0)) = toLp 2 (axis d) := by
  have hdim : finrank ℝ (WithLp 2 (ℝ × Spatial d)) = d+1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × Spatial d)).finrank_eq,finrank_prod]
    simp [Spatial,add_comm]
  let A := ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Spatial d))).reindex
    (finCongr hdim)).repr
  let x := A (toLp 2 (1,0))
  let y := toLp 2 (axis d)
  have hn : ‖x‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show x = A _ from rfl,A.norm_map,WithLp.prod_norm_sq_eq_of_L2,axis_norm]
    simp
  exact ⟨A.trans (Submodule.reflection (ℝ ∙ (x-y))ᗮ),Submodule.reflection_sub hn⟩

lemma axis_frame (d : ℕ) : ∃ f : Frame d, Adapted f (axis d) := by
  obtain ⟨R,hr⟩ := axis_rotation d
  let f : Frame d := ((WithLp.linearEquiv 2 ℝ (ℝ × Spatial d)).symm.trans
    R.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ (X d))
  have ho : f (1,0) = axis d := congrArg ofLp hr
  have he (t : ℝ) (z : Spatial d) : (∑ i, f (t,z) i * f (t,z) i) = t^2 + ‖z‖^2 := by
    rw [← euclidean_norm]
    change ‖R (toLp 2 (t,z))‖^2 = _
    rw [R.norm_map,WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs,sq_abs]
  have ht (t : ℝ) (z : Spatial d) : time (f (t,z)) = t := by
    have ha := he (t+1) z
    rw [show (t+1,z) = (t,z)+(1,0) from Prod.ext rfl (add_zero z).symm,
      map_add,ho] at ha
    have hax := axis_norm d
    rw [euclidean_norm] at hax
    have hy := axis_pair (f (t,z))
    rw [L,axis_time] at hy
    simp only [Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib] at ha
    have hc : (∑ i, f (t,z) i * axis d i) = ∑ i, axis d i * f (t,z) i :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    linarith [he t z]
  refine ⟨f,ho,fun t z => by rw [axis_pair,ht],fun t z => ?_,?_⟩
  · rw [L,ht,he]; ring
  exact (PiLp.volume_preserving_ofLp (Idx d)).comp
    (R.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (Spatial d)))

theorem exists_frame (hp : Point p) : ∃ f : Frame d, Adapted f p := by
  obtain ⟨f,hf⟩ := axis_frame d
  obtain ⟨e,he,hi,ho⟩ := swap_points (axis_point d) hp
  refine ⟨f.trans e,by rw [LinearEquiv.trans_apply,hf.origin,ho],fun t z => ?_,
    fun t z => ?_,(inv_preserves hi).comp hf.volume⟩
  · rw [LinearEquiv.trans_apply,← ho,he.1,hf.normal]
  rw [LinearEquiv.trans_apply,he.1,hf.square]

lemma frame_embedding (f : Frame d) : MeasurableEmbedding f :=
  f.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

lemma Adapted.future (hp : Point p) (hf : Adapted f p) (t : ℝ) (z : Spatial d) :
    Future (f (t,z)) ↔ 0 < t ∧ ‖z‖ < t := by
  constructor
  · intro h
    have ht := point_pair_pos hp h.1 h.2.le
    rw [hf.normal] at ht
    exact ⟨ht,(sq_lt_sq₀ (norm_nonneg _) ht.le).mp (sub_pos.mp ((hf.square t z) ▸ h.2))⟩
  rintro ⟨ht,hz⟩
  have hs : 0 < L (f (t,z)) (f (t,z)) := by
    rw [hf.square,sub_pos]
    exact (sq_lt_sq₀ (norm_nonneg _) ht.le).mpr hz
  exact ⟨orientation hp hs (by rwa [hf.normal]),hs⟩

end Hyp
