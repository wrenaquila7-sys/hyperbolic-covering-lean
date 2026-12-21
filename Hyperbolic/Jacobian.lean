module

public import Hyperbolic.Cone

/-! A linear change of variables and the common determinant J. -/

@[expose] public section

noncomputable section
open MeasureTheory Module Real Set
namespace Hyp

variable {d : ℕ} {P : Simplex d}

lemma linear_change (e : X d →ₗ[ℝ] X d) (he : LinearMap.det e ≠ 0)
    {s : Set (X d)} (hs : MeasurableSet s) {f : X d → ℝ} (hf : Continuous f) :
    (∫ t in e ⁻¹' s, f (e t)) = |LinearMap.det e|⁻¹ * ∫ x in s, f x := by
  have hm := setIntegral_map (μ := volume) hs hf.aestronglyMeasurable
    e.continuous_of_finiteDimensional.aemeasurable
  rw [← hm, Measure.map_linearMap_addHaar_eq_smul_addHaar volume he,
    Measure.restrict_smul,integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv,smul_eq_mul]

def J (P : Simplex d) := |LinearMap.det (P.equivFun.symm.toLinearMap)|

lemma J_pos (P : Simplex d) : 0 < J P := abs_pos.mpr P.equivFun.symm.isUnit_det'.ne_zero

lemma basis_change (P : Simplex d) {s : Set (X d)} (hs : MeasurableSet s)
    {f : X d → ℝ} (hf : Continuous f) :
    (∫ x in s, f x) = J P * ∫ t in combine P ⁻¹' s, f (combine P t) := by
  have he := linear_change P.equivFun.symm.toLinearMap P.equivFun.symm.isUnit_det'.ne_zero hs hf
  rw [combine_eq]
  change _ = J P * ∫ t in P.equivFun.symm.toLinearMap ⁻¹' s, f (P.equivFun.symm.toLinearMap t)
  rw [he]
  exact (mul_inv_cancel_left₀ (J_pos P).ne' _).symm

lemma coord_cont (P : Simplex d) (i : Idx d) : Continuous (fun x => P.repr x i) :=
  (P.coord i).continuous_of_finiteDimensional

lemma link_meas (P : Simplex d) (i : Idx d) : MeasurableSet (link P i) := by
  simp only [link, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (coord_cont P j).measurable

lemma vol_formula (P : Simplex d) : vol P = J P * B P / radial d := by
  have hs : MeasurableSet {x | ∀ i, 0 < P.repr x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (coord_cont P i).measurable
  have he : combine P ⁻¹' {x | ∀ i, 0 < P.repr x i} = orth (d+1) := by
    ext t
    simp only [mem_preimage,mem_ofPred_eq,repr_combine,mem_orth]
  have hf : Continuous (fun x : X d => exp (-L x x / 2)) := by
    unfold L time
    fun_prop
  rw [vol,basis_change P hs hf,he]
  simp_rw [B,kernel,quad_gram]
  rfl

lemma Shape.vol_pos {q : ℝ} (hd : 2 ≤ d) (h : Shape P q) : 0 < vol P := by
  rw [vol_formula]
  exact div_pos (mul_pos (J_pos P) (h.B_pos hd)) (radial_pos _)

/-- Change tⱼ to sⱼ tⱼ on the positive orthant. -/
lemma diag_change (s : X d) (hs : ∀ j, 0 < s j) {f : X d → ℝ} (hf : Continuous f) :
    (∫ t, f (fun j => s j * t j) ∂μ (d+1)) = (∏ j, s j)⁻¹ * ∫ t, f t ∂μ (d+1) := by
  let e := Matrix.toLin' (Matrix.diagonal s)
  have hd : LinearMap.det e = ∏ j, s j := by rw [LinearMap.det_toLin',
    Matrix.det_diagonal]
  have hp : 0 < ∏ j, s j := Finset.prod_pos fun j _ => hs j
  have he : ⇑e = fun t j => s j * t j := by
    funext t j
    exact Matrix.mulVec_diagonal s t j
  have hpre : e ⁻¹' orth (d+1) = orth (d+1) := by
    ext t
    simp only [he,mem_preimage,mem_orth,mul_pos_iff_of_pos_left (hs _)]
  have hl := linear_change e (by rw [hd]; exact hp.ne') (open_orth _).measurableSet hf
  rw [hpre,hd,abs_of_pos hp,he] at hl
  exact hl

lemma dilate_B (P : Simplex d) {k : ℝ} (hk : 0 < k) :
    (∫ t, kernel (gram P) ((√k)⁻¹ • t) ∂μ (d+1)) = (√k)^(d+1) * B P := by
  have h := diag_change (fun _ : Idx d => (√k)⁻¹) (fun _ => by positivity)
    (kernel_cont (gram P))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,inv_pow,inv_inv] at h
  exact h

end Hyp
