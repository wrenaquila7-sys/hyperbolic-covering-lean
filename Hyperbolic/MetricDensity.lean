module

public import Hyperbolic.KleinMetric

/-! The volume element used in kleinVolume is the square root of
the determinant computed from the actual derivatives of the chart. -/

@[expose] public section

noncomputable section
open Matrix Real Set MeasureTheory
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {z : Spatial d}

lemma rank_one_det (z : Spatial d) (a : ℝ) :
    (1 + replicateCol Unit (fun i => a^2*z i) * replicateRow Unit (fun i => z i)).det =
      1 + a^2 * ‖z‖^2 := by
  rw [det_one_add_replicateCol_mul_replicateRow,dotProduct,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  ring

theorem klein_volume_element (hf : Adapted f p) (hz : ‖z‖ < 1) :
    √(metricMatrix f z).det = (√(1 - ‖z‖^2))⁻¹ ^ (d+1) := by
  have hs := sqrt_pos.mpr (norm_gap hz)
  have he : 1 + (√(1 - ‖z‖^2))⁻¹ ^ 2 * ‖z‖^2 = (√(1 - ‖z‖^2))⁻¹ ^ 2 := by
    rw [inv_pow,sq_sqrt (norm_gap hz).le]
    have h := norm_gap hz
    field_simp; ring
  rw [klein_matrix hf hz,det_smul,Fintype.card_fin,rank_one_det,he,← pow_succ,← pow_mul,
    mul_comm 2 _,pow_mul,sqrt_sq (by positivity)]

theorem klein_as_metric_volume (hf : Adapted f p) (s : Set (X d)) :
    kleinVolume f s =
      ∫⁻ z : Spatial d in {z | ‖z‖ < 1 ∧ f (1,z) ∈ s},
        ENNReal.ofReal (√(metricMatrix f z).det) := by
  apply lintegral_congr_ae
  have ha := ae_restrict_mem (measurableSet_lt (measurable_id.norm (α := Spatial d))
    (measurable_const (a := (1:ℝ)))) (μ := (volume : Measure (Spatial d)))
  filter_upwards [ae_mono (Measure.restrict_mono (s := {z : Spatial d | ‖z‖ < 1 ∧ f (1,z) ∈ s})
    (fun _ h => h.1) le_rfl) ha] with z hz
  change ‖z‖ < 1 at hz
  rw [klein_volume_element hf hz]

#print axioms klein_as_metric_volume
end Hyp
