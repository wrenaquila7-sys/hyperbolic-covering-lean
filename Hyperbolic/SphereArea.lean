module

public import Hyperbolic.Frames

/-! Radial integration on the tangent space and identification with the
surface measure supplied by Mathlib. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Metric
open scoped Classical
namespace Hyp
variable {d : ℕ} {f : Frame d} {P : Simplex d} {i : Idx d}

lemma radial_density (k : ℕ) :
    (∫ x : Ioi (0 : ℝ), exp (-(x.val^2)/2) ∂Measure.volumeIoiPow k) = radial k := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun x => Real.toNNReal (x^k) • exp (-(x^2)/2))]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hx.out.le _),smul_eq_mul]
  exact (measurable_subtype_coe.pow_const k).real_toNNReal

lemma polar_cone (hd : 2 ≤ d) {T : Set (Spatial d)} (hm : MeasurableSet T)
    (h : ∀ z, ∀ a : ℝ, 0 < a → (a • z ∈ T ↔ z ∈ T)) :
    (∫ z in T, exp (-(‖z‖^2)/2)) =
    (volume : Measure (Spatial d)).toSphere.real
      {w : sphere (0 : Spatial d) 1 | w.val ∈ T} * radial (d-1) := by
  have : NeZero d := ⟨by omega⟩
  let S := {w : sphere (0 : Spatial d) 1 | w.val ∈ T}
  let u := S.indicator (fun _ => (1:ℝ))
  let v := fun x : Ioi (0:ℝ) => exp (-(x.val^2)/2)
  let w := T.indicator (fun z => exp (-(‖z‖^2)/2))
  let E := homeomorphUnitSphereProd (Spatial d)
  let μ : Measure (Spatial d) := volume
  have hi : (∫ z, w z ∂μ) =
      ∫ z : ({0}ᶜ : Set (Spatial d)), w z.val ∂μ.comap Subtype.val := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl w,restrict_compl_singleton]
  have ht : MeasurableSet S := measurable_subtype_coe hm
  have he (z : ({0}ᶜ : Set (Spatial d))) : w z.val = u (E z).1 * v (E z).2 := by
    have hz : 0 < ‖z.val‖ := norm_pos_iff.mpr z.property
    have hc : (E z).1 ∈ S ↔ z.val ∈ T := by
      change ((homeomorphUnitSphereProd (Spatial d)) z).1.val ∈ T ↔ z.val ∈ T
      rw [homeomorphUnitSphereProd_apply_fst_coe]
      exact h _ _ (inv_pos.mpr hz)
    have hrad : (E z).2.val = ‖z.val‖ := by simp only [E,homeomorphUnitSphereProd_apply_snd_coe]
    simp only [v,hrad]
    simp only [w,u,indicator,hc]
    split <;> simp
  have hd' : Module.finrank ℝ (Spatial d) = d := finrank_euclideanSpace_fin
  rw [← integral_indicator hm]
  change (∫ z, w z ∂μ) = μ.toSphere.real S * _
  rw [hi]
  refine (integral_congr_ae (Filter.Eventually.of_forall he)).trans ?_
  refine (μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    E.measurableEmbedding (fun z => u z.1 * v z.2)).trans ?_
  rw [integral_prod_mul,hd',radial_density]
  rw [show (∫ z, u z ∂μ.toSphere) = μ.toSphere.real S from integral_indicator_one ht]

lemma link_translate (hf : Adapted f (P i)) (t : ℝ) (z : Spatial d) :
    f (t,z) ∈ link P i ↔ f (0,z) ∈ link P i := by
  have ha : (t,z) = (0,z) + t • ((1:ℝ),(0 : Spatial d)) := by ext <;> simp
  rw [ha,map_add,map_smul,hf.origin]
  exact forall_congr' fun j => forall_congr' fun hj => by simp [hj.symm]

theorem angular_area (hd : 2 ≤ d) (hf : Adapted f (P i)) :
    angle P i = sphereArea f P i := by
  let T := {z : Spatial d | f (0,z) ∈ link P i}
  have hm : MeasurableSet T := (hf.volume.measurable.comp
    (measurable_const.prodMk measurable_id)) (link_meas P i)
  have hh (z : Spatial d) (a : ℝ) (ha : 0 < a) : a • z ∈ T ↔ z ∈ T := by
    simp only [T,mem_ofPred_eq,show ((0:ℝ),a • z) = a • ((0:ℝ),z) by ext <;> simp,
      map_smul,link,Finsupp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left ha]
  let A := {x ∈ link P i | 0 < L (P i) x}
  have ha : f ⁻¹' A = Ioi 0 ×ˢ T := by
    ext ⟨t,z⟩
    simp only [mem_preimage,A,mem_ofPred_eq,hf.normal,link_translate hf,
      mem_prod,mem_Ioi,T,and_comm]
  let g := fun x => exp (-L (P i) x - ((L (P i) x)^2 - L x x)/2)
  have hg : (fun y => g (f y)) =
      (fun y : ℝ × Spatial d => exp (-y.1) * exp (-(‖y.2‖^2)/2)) := by
    funext ⟨t,z⟩
    simp only [g,hf.normal,hf.square,← Real.exp_add]
    congr 1
    ring
  change (∫ x in A, g x) / radial (d-1) = _
  rw [← hf.volume.setIntegral_preimage_emb (frame_embedding f) g A,ha,hg,
    Measure.volume_eq_prod,setIntegral_prod_mul (fun t => exp (-t)) (fun z => exp (-(‖z‖^2)/2)),
    integral_exp_neg_Ioi_zero,one_mul,polar_cone hd hm hh,
    mul_div_cancel_right₀ _ (radial_pos _).ne']
  rfl

end Hyp
