module

public import Hyperbolic.Dilation

/-! The joint distribution of the normal coordinate and squared tangent
norm under Lebesgue measure on a link. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {P : Simplex d} {i : Idx d} {a b : ℝ}

def coords (p x : X d) := (L p x,tangentSq p x)
def profile (P : Simplex d) (i : Idx d) : Measure (ℝ × ℝ) :=
  (volume.restrict (patch P i)).map (coords (P i))

def angularWeight (z : ℝ × ℝ) := ENNReal.ofReal (exp (-z.1 - z.2/2))
def cut (a b : ℝ) := Iic a ×ˢ Iic b
def unitMass (P : Simplex d) (i) := profile P i (cut 1 1)

lemma coords_cont (p : X d) : Continuous (coords p) :=
  (pair_cont p).prodMk (((pair_cont p).pow 2).sub diagonal_cont)

lemma cut_meas (a b : ℝ) : MeasurableSet (cut a b) :=
  measurableSet_Iic.prod measurableSet_Iic

lemma angular_meas : Measurable angularWeight := by unfold angularWeight; fun_prop

lemma angle_mass (hd : 2 ≤ d) (h : FiniteVerts P) (i) :
    (∫⁻ z, angularWeight z ∂profile P i) = ENNReal.ofReal (radial (d-1)*angle P i) := by
  let f := fun x => exp (-L (P i) x - tangentSq (P i) x / 2)
  have he : radial (d-1)*angle P i = ∫ x in patch P i, f x :=
    mul_div_cancel₀ _ (radial_pos _).ne'
  have hp := mul_pos (radial_pos (d-1)) (angle_pos hd h i)
  rw [he] at hp ⊢
  rw [profile,lintegral_map angular_meas (coords_cont _).measurable,
    ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hp.ne')
      (Eventually.of_forall fun _ => (exp_pos _).le)]
  rfl

lemma profile_finite (hd : 2 ≤ d) (h : FiniteVerts P) (i) (a b : ℝ) :
    profile P i (cut a b) ≠ ∞ := by
  let c := ENNReal.ofReal (exp (-a-b/2))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have hl : c * profile P i (cut a b) ≤ ∫⁻ z, angularWeight z ∂profile P i := by
    rw [← setLIntegral_const]
    refine le_trans ?_ (setLIntegral_le_lintegral (cut a b) angularWeight)
    apply setLIntegral_mono angular_meas
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    change z.1 ≤ a ∧ z.2 ≤ b at hz
    linarith [hz.1,hz.2]
  rw [angle_mass hd h] at hl
  intro he
  rw [he,ENNReal.mul_top hc] at hl
  exact ENNReal.ofReal_ne_top (top_unique hl)

lemma profile_cut (P : Simplex d) (i) (a b : ℝ) :
    profile P i (cut a b) = volume (coords (P i) ⁻¹' cut a b ∩ patch P i) := by
  rw [profile,Measure.map_apply (coords_cont _).measurable (cut_meas _ _),
    Measure.restrict_apply ((coords_cont _).measurable (cut_meas _ _))]

lemma profile_scale (h : FiniteVerts P) (i : Idx d) (ha : 0 < a) (hb : 0 < b) :
    profile P i (cut a (b^2)) = ENNReal.ofReal (a*b^d) * unitMass P i := by
  let D := dilation (P i) a b
  have he : D ⁻¹' (coords (P i) ⁻¹' cut a (b^2) ∩ patch P i) =
      coords (P i) ⁻¹' cut 1 1 ∩ patch P i := by
    ext x
    simp only [D,mem_preimage,mem_inter_iff,dilation_patch h i ha hb,coords,cut,
      mem_prod,mem_Iic,dilation_pair (h i) a hb,dilation_tangent (h i) a hb]
    rw [mul_le_iff_le_one_right ha,mul_le_iff_le_one_right (sq_pos_of_pos hb)]
  have hp := mul_pos ha (pow_pos hb d)
  have hd : LinearMap.det D = a*b^d := dilation_det (h i) a hb
  have hD := Measure.addHaar_preimage_linearMap volume ((hd.trans_ne hp.ne') : LinearMap.det D ≠ 0)
    (coords (P i) ⁻¹' cut a (b^2) ∩ patch P i)
  rw [he,hd,abs_of_pos (inv_pos.mpr hp),ENNReal.ofReal_inv_of_pos hp] at hD
  rw [unitMass,profile_cut,profile_cut,hD,← mul_assoc,ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_mul]

lemma profile_zero (hd : 2 ≤ d) (h : FiniteVerts P) (i) (hab : ¬ (0 < a ∧ 0 < b)) :
    profile P i (cut a b) = 0 := by
  rw [profile_cut]
  have he : coords (P i) ⁻¹' cut a b ∩ patch P i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hab ⟨hx.2.2.trans_le hx.1.1,(tangentSq_pos hd h i hx.2).trans_le hx.1.2⟩
  rw [he,measure_empty]

end Hyp
