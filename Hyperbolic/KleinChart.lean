module

public import Hyperbolic.Frames
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The normalised Klein chart and its Fréchet derivative. -/

@[expose] public section

noncomputable section
open Real Set Metric
open scoped InnerProductSpace
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {z : Spatial d}

def kleinMap (f : Frame d) (z : Spatial d) :=
  (√(1 - ‖z‖^2))⁻¹ • f (1,z)

lemma norm_gap (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖^2 := by
  nlinarith [norm_nonneg z]

lemma klein_point (hp : Point p) (hf : Adapted f p) (hz : ‖z‖ < 1) :
    Point (kleinMap f z) := by
  have hh := normed_point ((hf.future hp 1 z).mpr ⟨zero_lt_one,hz⟩)
  rwa [hf.square,one_pow] at hh

theorem klein_chart (hp : Point p) (hf : Adapted f p) :
    BijOn (kleinMap f) {z | ‖z‖ < 1} {x | Point x} := by
  refine ⟨fun _ h => klein_point hp hf h,?_,?_⟩
  · intro z hz w _ he
    have ht := congrArg (L p) he
    simp only [kleinMap,L_smul_right,hf.normal,mul_one] at ht
    unfold kleinMap at he
    rw [← ht] at he
    have he' := congrArg (fun v : X d => √(1 - ‖z‖^2) • v) he
    simp only [smul_inv_smul₀ (sqrt_pos.mpr (norm_gap hz)).ne'] at he'
    exact (Prod.mk.inj (f.injective he')).2
  intro x hx
  change Point x at hx
  obtain ⟨⟨t,w⟩,rfl⟩ := f.surjective x
  have he : t^2 - ‖w‖^2 = 1 := (hf.square t w).symm.trans hx.2
  have ht := (hf.future hp t w).mp ⟨hx.1,zero_lt_one.trans_eq hx.2.symm⟩
  have hs : √(1 - ‖t⁻¹ • w‖^2) = t⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)]
    apply (sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr ht.1)).mpr
    have hh := ht.1
    field_simp; linarith
  refine ⟨t⁻¹ • w,?_,?_⟩
  · change ‖t⁻¹ • w‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1),inv_mul_lt_iff₀ ht.1,mul_one]
    exact ht.2
  rw [kleinMap,hs,inv_inv,← map_smul]
  congr 1
  exact Prod.ext (mul_one t) (smul_inv_smul₀ ht.1.ne' _)

lemma klein_differentiable (f : Frame d) (hz : ‖z‖ < 1) :
    DifferentiableAt ℝ (kleinMap f) z := by
  have hh := norm_gap hz
  have ht := sqrt_pos.mpr hh
  have ha := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_sub 1).sqrt hh.ne'
  have hb := (hasDerivAt_inv ht.ne').comp_hasFDerivAt z ha
  have hc := f.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    ((hasFDerivAt_const (1:ℝ) z).prodMk (hasFDerivAt_id z))
  exact (hb.smul hc).differentiableAt

lemma klein_fderiv (f : Frame d) (hz : ‖z‖ < 1) (w : Spatial d) :
    fderiv ℝ (kleinMap f) z w =
      (√(1 - ‖z‖^2))⁻¹ • f (0,w) +
      ((√(1 - ‖z‖^2))⁻¹ ^ 3 * ⟪z,w⟫_ℝ) • f (1,z) := by
  have hh := norm_gap hz
  have ht := sqrt_pos.mpr hh
  have ha := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq.const_sub 1).sqrt hh.ne'
  have hb := (hasDerivAt_inv ht.ne').comp_hasFDerivAt z ha
  have hc := f.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
    ((hasFDerivAt_const (1:ℝ) z).prodMk (hasFDerivAt_id z))
  have hd := (hb.smul hc).fderiv
  unfold kleinMap
  refine (congrArg (fun F : Spatial d →L[ℝ] X d => F w) hd).trans ?_
  simp only [Function.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,zero_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,neg_apply,
    smul_eq_mul,innerSL_apply_apply,id_eq]
  congr 2
  field_simp; ring

end Hyp
