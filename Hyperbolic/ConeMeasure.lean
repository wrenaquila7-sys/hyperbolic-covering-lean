module

public import Hyperbolic.RegularSector

/-! The measure used for transport on rays. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal
namespace Hyp

variable {d : ℕ} {P : Simplex d} {q : ℝ}

instance (d : ℕ) : SigmaFinite (coneMeasure d) := by
  unfold coneMeasure
  infer_instance

lemma cone_ac (d : ℕ) : coneMeasure d ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

lemma cone_future (d : ℕ) : ∀ᵐ x ∂coneMeasure d, Future x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (future_open d).measurableSet)

lemma measure_rays {s : Set (X d)} (hs : MeasurableSet s) (hf : s ⊆ {x | Future x})
    (hp : 0 < (∫ x in s, exp (-L x x / 2))) :
    coneMeasure d s = ENNReal.ofReal (∫ x in s, exp (-L x x / 2)) := by
  rw [coneMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs, inter_eq_self_of_subset_left hf]
  exact (ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hp.ne')
    (Eventually.of_forall fun _ => (exp_pos _).le)).symm

lemma Shape.rays_measure (hd : 2 ≤ d) (h : Shape P q) :
    coneMeasure d (rays P) = ENNReal.ofReal (radial d * vol P) := by
  have he : radial d * vol P = ∫ x in rays P, exp (-L x x/2) :=
    mul_div_cancel₀ _ (radial_pos d).ne'
  have hp := mul_pos (radial_pos d) (h.vol_pos hd)
  rw [he] at hp ⊢
  exact measure_rays (rays_meas P) (fun _ hx => h.rays_future hd hx) hp

lemma Shape.rays_pos (hd : 2 ≤ d) (h : Shape P q) : 0 < coneMeasure d (rays P) := by
  rw [h.rays_measure hd]
  exact ENNReal.ofReal_pos.mpr (mul_pos (radial_pos d) (h.vol_pos hd))

lemma Shape.rays_finite (hd : 2 ≤ d) (h : Shape P q) : coneMeasure d (rays P) ≠ ∞ := by
  rw [h.rays_measure hd]
  exact ENNReal.ofReal_ne_top

lemma angle_pos (hd : 2 ≤ d) (h : FiniteVerts P) (i) : 0 < angle P i := by
  rw [angle_formula h]
  exact div_pos (mul_pos (J_pos P) (integral_exp_pos (finite_int hd h i))) (radial_pos _)

lemma horo_pos (hd : 2 ≤ d) (h : IdealVerts P) (i) : 0 < horoSector P i := by
  rw [horo_formula hd h]
  exact div_pos (mul_pos (J_pos P) (integral_exp_pos (ideal_int hd P i))) (radial_pos _)

lemma horo_mass (hd : 2 ≤ d) (h : IdealVerts P) (i) :
    coneMeasure d (sector 1 P i) = ENNReal.ofReal (radial d * horoSector P i) := by
  have he : radial d * horoSector P i = ∫ x in sector 1 P i, exp (-L x x/2) := by
    rw [horoSector, mul_div_cancel₀ _ (radial_pos d).ne']
    simp only [sector,member,one_pow,one_mul]
    rfl
  have hp := mul_pos (radial_pos d) (horo_pos hd h i)
  rw [he] at hp ⊢
  exact measure_rays (sector_meas _ _ _) (h.shape.sector_future _) hp

def localDensity (b : ℝ) (P : Simplex d) :=
  (∑ i, coneMeasure d (sector b P i)) / coneMeasure d (rays P)

lemma local_eq_density {b c : ℝ} (h : Shape P q) (hr : Regular P c)
    (hq : q < c) (hb : b^2 < c) : localDensity b P = density b P := by
  simp_rw [localDensity, density, regular_sector h hr hq hb]

lemma ideal_density (hd : 2 ≤ d) (h : IdealVerts P) :
    localDensity 1 P = ENNReal.ofReal (horoRatio P) := by
  simp_rw [localDensity,horo_mass hd h,h.shape.rays_measure hd]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (mul_pos (radial_pos _) (horo_pos hd h i)).le),
    ← Finset.mul_sum, ← ENNReal.ofReal_div_of_pos (mul_pos (radial_pos _) (h.shape.vol_pos hd)),
    mul_div_mul_left _ _ (radial_pos d).ne',horoRatio]

end Hyp
