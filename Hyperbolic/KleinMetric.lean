module

public import Hyperbolic.KleinChart
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The hyperboloid has the positive metric −L on tangent spaces.
Compute its pullback along the Klein chart. -/

@[expose] public section

noncomputable section
open Real Matrix
open scoped InnerProductSpace
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {z : Spatial d}

lemma Adapted.pair (hf : Adapted f p) (s t : ℝ) (u v : Spatial d) :
    L (f (s,u)) (f (t,v)) = s*t - ⟪u,v⟫_ℝ := by
  have he := hf.square (s+t) (u+v)
  rw [show (s+t,u+v) = (s,u)+(t,v) from rfl,map_add,L_add,L_add_right,L_add_right,
    hf.square,hf.square,L_comm (f (t,v)) (f (s,u)),norm_add_sq_real] at he
  linarith

lemma klein_tangent (hf : Adapted f p) (hz : ‖z‖ < 1) (u : Spatial d) :
    L (kleinMap f z) (fderiv ℝ (kleinMap f) z u) = 0 := by
  rw [klein_fderiv f hz,kleinMap,L_smul,L_add_right,L_smul_right,L_smul_right,hf.square,
    one_pow,hf.pair,mul_zero,zero_sub]
  have h := sqrt_pos.mpr (norm_gap hz)
  generalize ht : √(1 - ‖z‖^2) = t at *
  have he : t^2 = 1 - ‖z‖^2 := by rw [← ht,sq_sqrt (norm_gap hz).le]
  rw [← he]
  field_simp;ring

def kleinMetric (f : Frame d) (z u v : Spatial d) :=
  -L (fderiv ℝ (kleinMap f) z u) (fderiv ℝ (kleinMap f) z v)

theorem klein_metric (hf : Adapted f p) (hz : ‖z‖ < 1) (u v : Spatial d) :
    kleinMetric f z u v =
      (√(1 - ‖z‖^2))⁻¹ ^ 2 * ⟪u,v⟫_ℝ +
      (√(1 - ‖z‖^2))⁻¹ ^ 4 * ⟪z,u⟫_ℝ * ⟪z,v⟫_ℝ := by
  have he : L (f (1,z)) (fderiv ℝ (kleinMap f) z v) = 0 := by
    have ht := klein_tangent hf hz v
    rw [kleinMap,L_smul] at ht
    exact (mul_eq_zero.mp ht).resolve_left (inv_pos.mpr (sqrt_pos.mpr (norm_gap hz))).ne'
  rw [kleinMetric,klein_fderiv f hz u,L_add,L_smul,L_smul,he,mul_zero,add_zero,
    klein_fderiv f hz v,L_add_right,L_smul_right,L_smul_right,hf.pair,hf.pair,
    real_inner_comm z u]
  ring

lemma klein_positive (hf : Adapted f p) (hz : ‖z‖ < 1) {u : Spatial d} (hu : u ≠ 0) :
    0 < kleinMetric f z u u := by
  rw [klein_metric hf hz,real_inner_self_eq_norm_sq,mul_assoc _ (inner ℝ z u),← sq]
  have hr := norm_pos_iff.mpr hu
  have ht := sqrt_pos.mpr (norm_gap hz)
  positivity

def metricMatrix (f : Frame d) (z : Spatial d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    kleinMetric f z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma klein_matrix (hf : Adapted f p) (hz : ‖z‖ < 1) :
    let a := (√(1 - ‖z‖^2))⁻¹
    metricMatrix f z = a^2 • (1 + replicateCol Unit (fun i => a^2*z i) *
      replicateRow Unit (fun i => z i)) := by
  dsimp only
  ext i j
  simp only [metricMatrix,Matrix.of_apply,klein_metric hf hz,
    EuclideanSpace.inner_single_right,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    Matrix.one_apply,Matrix.mul_apply,replicateCol_apply,replicateRow_apply]
  by_cases h : i = j
  · subst j; simp; ring
  simp [h,Ne.symm h]
  ring

end Hyp
