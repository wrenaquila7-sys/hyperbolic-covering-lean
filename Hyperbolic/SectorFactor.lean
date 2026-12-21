module

public import Hyperbolic.Proportional

/-! On finite links the volume of a ball sector is a universal multiple
of ordinary solid angle, independent of all simplex data. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {P U : Simplex d}

def ballCut (b : ℝ) := {z : ℝ × ℝ | z.1^2 ≤ b^2 * (z.1^2 - z.2)}
def ballWeight (z : ℝ × ℝ) := ENNReal.ofReal (exp (-(z.1^2-z.2)/2))

lemma sector_mass (h : FiniteVerts P) (b : ℝ) (i) :
    coneMeasure d (sector b P i) =
    ∫⁻ z in ballCut b, ballWeight z ∂profile P i := by
  have hs : MeasurableSet (ballCut b) :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hw : Measurable ballWeight := by unfold ballWeight; fun_prop
  have he : coords (P i) ⁻¹' ballCut b ∩ patch P i = sector b P i := by
    ext x
    simp only [mem_inter_iff,mem_preimage,coords,tangentSq,ballCut,sector,patch,member,
      mem_ofPred_eq,sub_sub_cancel]
    tauto
  have hf := h.shape.sector_future (b := b) i
  rw [profile,setLIntegral_map hs hw (coords_cont _).measurable,
    Measure.restrict_restrict ((coords_cont _).measurable hs),he,
    coneMeasure,withDensity_apply _ (sector_meas _ _ _),Measure.restrict_restrict (sector_meas _ _ _),
    inter_eq_self_of_subset_left hf]
  simp only [ballWeight,coords,tangentSq,sub_sub_cancel]

def sectorFactor (b : ℝ) (U : Simplex d) :=
  coneMeasure d (sector b U 0) / ENNReal.ofReal (angle U 0)

lemma sector_factor (hd : 2 ≤ d) (h : FiniteVerts P) (h' : FiniteVerts U) (b : ℝ) (i) :
    coneMeasure d (sector b P i) = sectorFactor b U * ENNReal.ofReal (angle P i) := by
  obtain ⟨c,hc⟩ := proportional hd h h' i 0
  have he : ENNReal.ofReal (angle P i) = c * ENNReal.ofReal (angle U 0) := by
    have ha := angle_mass hd h i
    rw [hc,lintegral_smul_measure,smul_eq_mul,angle_mass hd h',
      ENNReal.ofReal_mul (radial_pos _).le,ENNReal.ofReal_mul (radial_pos _).le,
      mul_left_comm c] at ha
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (radial_pos _)).ne'
      ENNReal.ofReal_ne_top).mp ha.symm
  rw [he,sectorFactor,mul_left_comm _ c,ENNReal.div_mul_cancel
    (ENNReal.ofReal_pos.mpr (angle_pos hd h' 0)).ne' ENNReal.ofReal_ne_top,
    sector_mass h,sector_mass h',hc,setLIntegral_smul_measure,smul_eq_mul]

lemma finite_density (hd : 2 ≤ d) (h : FiniteVerts P) (h' : FiniteVerts U) (b : ℝ) :
    localDensity b P = (sectorFactor b U / ENNReal.ofReal (radial d)) *
      ENNReal.ofReal (ratio P) := by
  simp_rw [localDensity,sector_factor hd h h' b,h.shape.rays_measure hd]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (angle_pos hd h i).le),
    ENNReal.ofReal_mul (radial_pos _).le,ratio,ENNReal.ofReal_div_of_pos (h.shape.vol_pos hd)]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  ac_rfl

end Hyp
