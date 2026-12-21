module

public import Hyperbolic.KleinScale

/-! Identification of the ray measure with the standard volume density
of the Klein ball. All nonnegative integrals here may be infinite. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Module Function
open scoped ENNReal Classical
namespace Hyp

variable {d : ℕ} {p : X d} {f : Frame d} {s : Set (X d)}

def rayWeight (s : Set (X d)) : X d → ℝ≥0∞ :=
  (s ∩ {x | Future x}).indicator (fun x => ENNReal.ofReal (exp (-L x x / 2)))

lemma weight_meas (hs : MeasurableSet s) : Measurable (rayWeight s) := by
  apply Measurable.indicator _ (hs.inter (future_open d).measurableSet)
  unfold L time; fun_prop

lemma frame_mass (hp : Point p) (hf : Adapted f p) (hs : MeasurableSet s) :
    coneMeasure d s = ∫⁻ z : Spatial d, ∫⁻ t : ℝ in Ioi 0,
      ENNReal.ofReal (t^d) * rayWeight s (f (t,t • z)) := by
  have he : coneMeasure d s = ∫⁻ x, rayWeight s x := by
    rw [coneMeasure,withDensity_apply _ hs, Measure.restrict_restrict hs,
      rayWeight,lintegral_indicator (hs.inter (future_open d).measurableSet)]
  let g := rayWeight s ∘ f
  have hm : Measurable g := (weight_meas hs).comp hf.volume.measurable
  rw [he,← hf.volume.lintegral_comp (weight_meas hs)]
  change (∫⁻ x, g x ∂(volume.prod volume)) = _
  rw [lintegral_prod _ hm.aemeasurable]
  let u := fun (t : ℝ) (z : Spatial d) => ENNReal.ofReal (t^d) * g (t,t • z)
  have hu : Measurable (uncurry u) := by
    exact (measurable_fst.pow_const d).ennreal_ofReal.mul
      (hm.comp (measurable_fst.prodMk (measurable_fst.smul measurable_snd)))
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := u)
    (μ := volume.restrict (Ioi (0:ℝ))) (ν := volume) hu.aemeasurable)
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · rw [indicator_of_mem ht]
    have ht' : Measurable (fun z => g (t,z)) := hm.comp (measurable_const.prodMk measurable_id)
    rw [haar_stretch volume ht' ht,finrank_euclideanSpace_fin]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [indicator_of_notMem ht]
  have hg (z : Spatial d) : g (t,z) = 0 := by
    simp only [g, comp_apply, rayWeight]
    apply indicator_of_notMem
    exact fun h => ht ((hf.future hp t z).mp h.2).1
  simp only [hg,lintegral_zero]

lemma weight_scaled (hp : Point p) (hf : Adapted f p) (hh : Homogeneous s)
    {t : ℝ} (ht : 0 < t) (z : Spatial d) :
    rayWeight s (f (t,t • z)) =
      if ‖z‖ < 1 ∧ f (1,z) ∈ s then ENNReal.ofReal (exp (-(t^2*(1-‖z‖^2))/2)) else 0 := by
  have he : f (t,t • z) = t • f (1,z) := by rw [← map_smul]; simp
  have hm : f (t,t • z) ∈ s ∩ {x | Future x} ↔ ‖z‖ < 1 ∧ f (1,z) ∈ s := by
    rw [mem_inter_iff]
    have ha : f (t,t • z) ∈ s ↔ f (1,z) ∈ s := by rw [he,hh _ _ ht]
    simp only [ha,mem_ofPred_eq,hf.future hp,ht,true_and,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    rw [and_comm,mul_lt_iff_lt_one_right ht]
  have hs : L (f (t,t • z)) (f (t,t • z)) = t^2*(1-‖z‖^2) := by
    rw [he,L_smul,L_smul_right,hf.square]; ring
  simp only [rayWeight,indicator,hm,hs]

theorem klein_mass (hp : Point p) (hf : Adapted f p) (hs : MeasurableSet s)
    (hh : Homogeneous s) :
    coneMeasure d s = ENNReal.ofReal (radial d) * kleinVolume f s := by
  let T := {z : Spatial d | ‖z‖ < 1 ∧ f (1,z) ∈ s}
  have ht : MeasurableSet T := (measurableSet_lt measurable_norm measurable_const).inter
    ((hf.volume.measurable.comp (measurable_const.prodMk measurable_id)) hs)
  rw [frame_mass hp hf hs,kleinVolume,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator ht]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ T
  · rw [indicator_of_mem hz]
    have h : 0 < 1-‖z‖^2 := sub_pos.mpr (by
      simpa using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hz.1)
    refine Eq.trans ?_ (radial_scaled d h)
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    change ‖z‖ < 1 ∧ f (1,z) ∈ s at hz
    rw [weight_scaled hp hf hh ht' z,ite_eq_left hz]
  rw [indicator_of_notMem hz]
  change ¬(‖z‖ < 1 ∧ f (1,z) ∈ s) at hz
  refine Eq.trans ?_ (show (∫⁻ _ : ℝ in Ioi 0, (0:ℝ≥0∞)) = 0 by simp)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  rw [weight_scaled hp hf hh ht' z,ite_eq_right hz,mul_zero]

end Hyp
