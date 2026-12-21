module

public import Hyperbolic.ConeMeasure

/-! A volume-preserving Lorentz transformation interchanges any two
points. This avoids any normalisation of Haar measure on the group. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ} {x y v : X d}

def reflect (v : X d) : X d →ₗ[ℝ] X d where
  toFun z := z - (2*L z v / L v v) • v
  map_add' := by intro z t; rw [L_add]; module
  map_smul' := by intro r z; rw [L_smul,RingHom.id_apply]; module

lemma reflect_apply (v z : X d) : reflect v z = z - (2*L z v / L v v) • v := rfl

lemma reflect_inv (hv : L v v ≠ 0) : Function.Involutive (reflect v) := by
  intro z
  have he : L (reflect v z) v = -L z v := by
    rw [reflect_apply]
    rw [L_sub,L_smul,div_mul_cancel₀ _ hv]
    ring
  change reflect v z - (2 * L (reflect v z) v / L v v) • v = z
  rw [he]
  rw [reflect_apply]
  module

lemma reflect_L (hv : L v v ≠ 0) (u z : X d) :
    L (reflect v u) (reflect v z) = L u z := by
  rw [reflect_apply,reflect_apply]
  simp only [L_sub,L_sub_right,L_smul,L_smul_right,L_comm v z]
  field_simp
  ring

lemma orientation (hx : Point x) (hy : 0 < L y y) (hp : 0 < L x y) : 0 < time y := by
  apply lt_of_not_ge
  intro ht
  have hlt := ht.lt_of_ne (time_ne hy)
  have h := point_pair_pos hx (x := (-1:ℝ) • y) (by rw [time_smul]; linarith)
    (by rw [L_smul,L_smul_right]; linarith)
  rw [L_smul_right] at h
  linarith

lemma swap_points (hx : Point x) (hy : Point y) :
    ∃ e : X d ≃ₗ[ℝ] X d, Motion e ∧ Function.Involutive e ∧ e x = y := by
  by_cases h : x = y
  · exact ⟨LinearEquiv.refl ℝ _,⟨fun _ _ => rfl,fun _ => Iff.rfl⟩,fun _ => rfl,h⟩
  have hv : L (x-y) (x-y) ≠ 0 := by
    intro he
    have h0 : L x (x-y) = 0 := by
      rw [L_sub_right]
      rw [L_sub,L_sub_right,L_sub_right,L_comm y x,hx.2,hy.2] at he
      linarith [hx.2]
    exact (tangent_neg hx h0 (sub_ne_zero.mpr h)).ne he
  let e := LinearEquiv.ofInvolutive (reflect (x-y)) (reflect_inv hv)
  have hl (u z) : L (e u) (e z) = L u z := reflect_L hv u z
  have hi : Function.Involutive e := reflect_inv hv
  have he : e x = y := by
    have heq : 2*L x (x-y) = L (x-y) (x-y) := by
      simp only [L_sub,L_sub_right,L_comm y x,hx.2,hy.2]
      ring
    change x - (2*L x (x-y) / L (x-y) (x-y)) • (x-y) = y
    rw [heq,div_self hv,one_smul,sub_sub_cancel]
  have hp (z) (hz : Point z) : Point (e z) := by
    have h1 := (hl z z).trans hz.2
    refine ⟨orientation hy (by rw [h1]; norm_num) ?_,h1⟩
    rw [← he,hl]
    exact point_pair_pos hx hz.1 (by rw [hz.2]; norm_num)
  refine ⟨e,⟨hl,fun z => ⟨?_,hp z⟩⟩,hi,he⟩
  intro hz
  exact (hi z) ▸ hp _ hz

lemma inv_preserves {e : X d ≃ₗ[ℝ] X d} (hi : Function.Involutive e) :
    MeasurePreserving e volume volume := by
  let f := e.toLinearMap
  have hcomp : f.comp f = LinearMap.id := LinearMap.ext hi
  have hd : (LinearMap.det f)^2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have ha : |LinearMap.det f| = 1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hd,one_pow])
  have hne : LinearMap.det f ≠ 0 := abs_ne_zero.mp (by rw [ha]; exact one_ne_zero)
  change MeasurePreserving f volume volume
  refine ⟨f.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, ha]
  simp

lemma Motion.future {e : X d ≃ₗ[ℝ] X d} (he : Motion e) (x : X d) :
    Future (e x) ↔ Future x := by
  have hf (z : X d) (hz : 0 < L z z) : Future z ↔ Point ((√(L z z))⁻¹ • z) := by
    refine ⟨normed_point,fun h => ⟨?_,hz⟩⟩
    have ht := h.1
    rw [time_smul] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  by_cases h : 0 < L x x
  · rw [hf x h,hf (e x) (by rwa [he.1]),he.1,← map_smul,he.2]
  simp [Future,he.1,h]

lemma Motion.mass {e : X d ≃ₗ[ℝ] X d} (he : Motion e) (hi : Function.Involutive e)
    {s : Set (X d)} (hs : MeasurableSet s) : coneMeasure d (e ⁻¹' s) = coneMeasure d s := by
  have hp := inv_preserves hi
  have hf : e ⁻¹' {x | Future x} = {x | Future x} := Set.ext fun x => he.future x
  have h := hp.setLIntegral_comp_preimage (hs.inter (future_open d).measurableSet)
    (f := fun z => ENNReal.ofReal (exp (-L z z / 2)))
    (by unfold L time; fun_prop)
  simp only [preimage_inter,hf,he.1] at h
  rw [coneMeasure,withDensity_apply _ (hp.measurable hs),withDensity_apply _ hs,
    Measure.restrict_restrict (hp.measurable hs),Measure.restrict_restrict hs]
  exact h

end Hyp
