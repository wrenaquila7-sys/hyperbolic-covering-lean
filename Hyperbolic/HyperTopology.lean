module

public import Hyperbolic.HyperDistance
public import Hyperbolic.Frames

/-! The metric and the ambient coordinate topology coincide. -/

@[expose] public section

noncomputable section
open Real Set Filter Topology
namespace Hyp
variable {d : ℕ} {f : Frame d}

lemma frame_coordinates {u : HyperPoint d} (hf : Adapted f u.val) (v : HyperPoint d) :
    (f.symm v.val).1 = cosh (dist v u) ∧ ‖(f.symm v.val).2‖ = sinh (dist v u) := by
  have h : f ((f.symm v.val).1,(f.symm v.val).2) = v.val := f.apply_symm_apply _
  have ht := hf.normal (f.symm v.val).1 (f.symm v.val).2
  rw [h,L_comm,← cosh_hyperDist v.point u.point] at ht
  refine ⟨ht.symm,?_⟩
  have hs := hf.square (f.symm v.val).1 (f.symm v.val).2
  rw [h,v.point.2,← ht] at hs
  apply (sq_eq_sq₀ (norm_nonneg _) (sinh_nonneg_iff.mpr dist_nonneg)).mp
  change 1 = cosh (dist v u)^2 - _ at hs
  linarith [cosh_sq_sub_sinh_sq (dist v u)]

theorem hyper_val_continuous : Continuous (HyperPoint.val (d := d)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  obtain ⟨f,hf⟩ := exists_frame u.point
  have ht : Tendsto (fun v => dist v u) (𝓝 u) (𝓝 0) := by
    simpa using (continuous_id.dist (continuous_const (y := u))).tendsto u
  have h1 : Tendsto (fun v => (f.symm (HyperPoint.val v)).1) (𝓝 u) (𝓝 1) := by
    simp_rw [fun v => (frame_coordinates hf v).1]
    simpa [Function.comp_def] using (Real.continuous_cosh.tendsto 0).comp ht
  have h2 : Tendsto (fun v => (f.symm (HyperPoint.val v)).2) (𝓝 u) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [fun v => (frame_coordinates hf v).2]
    simpa [Function.comp_def] using (Real.continuous_sinh.tendsto 0).comp ht
  have hv : Tendsto (fun v => f.symm (HyperPoint.val v)) (𝓝 u) (𝓝 (1,0)) :=
    h1.prodMk_nhds h2
  simpa [ContinuousAt,Function.comp_def,hf.origin] using
    ((f.toLinearMap.continuous_of_finiteDimensional.tendsto (1,0)).comp hv)

def hyperboloidHomeomorph (d : ℕ) : HyperPoint d ≃ₜ {x : X d // Point x} where
  toFun x := ⟨x.val,x.point⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := hyper_val_continuous.subtype_mk _
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hc : Continuous (fun v : {x : X d // Point x} => L u.val v.val) :=
      (pair_cont _).comp continuous_subtype_val
    have hh : Continuous (fun v : {x : X d // Point x} => arcosh (L u.val v.val)) :=
      continuousOn_arcosh.comp_continuous hc fun v => u.property.one_le v.property
    have ht := hh.tendsto u
    rw [u.property.2,Real.arcosh_zero] at ht
    exact ht.congr' (Eventually.of_forall fun v => congrArg arcosh (L_comm _ _))

end Hyp
