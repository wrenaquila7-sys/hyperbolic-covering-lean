module

public import Hyperbolic.Frames

/-! The two scalar changes of variables needed for the Klein model. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Module
open scoped ENNReal
namespace Hyp

lemma haar_stretch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ z, f z ∂μ) = ENNReal.ofReal (a ^ finrank ℝ E) * ∫⁻ z, f (a • z) ∂μ := by
  rw [← lintegral_map hf (measurable_const_smul a), Measure.map_addHaar_smul μ ha.ne',
    lintegral_smul_measure,smul_eq_mul,abs_of_pos (by positivity),← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]

lemma stretch_halfline {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : 0 < a) :
    (∫⁻ z in Ioi 0, f z) = ENNReal.ofReal a * ∫⁻ z in Ioi 0, f (a*z) := by
  rw [← lintegral_indicator measurableSet_Ioi,haar_stretch volume
    (hf.indicator measurableSet_Ioi) ha,finrank_self,pow_one,← lintegral_indicator measurableSet_Ioi]
  simp only [smul_eq_mul,indicator,mem_Ioi,mul_pos_iff_of_pos_left ha]

lemma radial_nonneg (d : ℕ) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^d) * ENNReal.ofReal (exp (-(t^2)/2))) =
      ENNReal.ofReal (radial d) := by
  have hi : IntegrableOn (fun t : ℝ => t^d * exp (-(t^2)/2)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (radial_pos d).ne'
  rw [radial,ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (ENNReal.ofReal_mul (pow_nonneg ht.out.le d)).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (pow_nonneg ht.out.le d) (exp_pos _).le

lemma radial_scaled (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^d) *
      ENNReal.ofReal (exp (-(t^2*a)/2))) =
    ENNReal.ofReal (radial d) * ENNReal.ofReal ((√a)⁻¹ ^ (d+1)) := by
  have hh := sqrt_pos.mpr ha
  let g (t : ℝ) := ENNReal.ofReal (t^d) * ENNReal.ofReal (exp (-(t^2)/2))
  let f (t : ℝ) := ENNReal.ofReal (t^d) * ENNReal.ofReal (exp (-(t^2*a)/2))
  have hf : Measurable f := by unfold f; fun_prop
  have he (t : ℝ) : f ((√a)⁻¹*t) = ENNReal.ofReal ((√a)⁻¹ ^ d) * g t := by
    have h : ((√a)⁻¹*t)^2*a = t^2 := by rw [mul_pow,inv_pow,sq_sqrt ha.le]; field_simp
    unfold f g
    rw [h,mul_pow,ENNReal.ofReal_mul (by positivity),mul_assoc]
  rw [stretch_halfline hf (inv_pos.mpr hh)]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,radial_nonneg,
    pow_succ,ENNReal.ofReal_mul (by positivity)]
  ac_rfl

end Hyp
