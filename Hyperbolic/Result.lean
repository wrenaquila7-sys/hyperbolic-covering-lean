module

public import Hyperbolic.Comparison

/-! The three statements of Statement.lean. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp

variable {d : ℕ}

lemma ratio_pos (hd : 2 ≤ d) {P : Simplex d} (h : FiniteVerts P) : 0 < ratio P := by
  rw [finite_ratio h]
  exact mul_pos (div_pos (radial_pos _) (radial_pos _))
    (div_pos (h.valid hd).A_pos (h.shape.B_pos hd))

lemma horoRatio_pos (hd : 2 ≤ d) {P : Simplex d} (h : IdealVerts P) : 0 < horoRatio P := by
  rw [ideal_ratio hd h]
  exact div_pos (h.valid hd).A_pos (h.shape.B_pos hd)

lemma edgeAt_eq (hd : 2 ≤ d) (r : ℝ) :
    1 + (d:ℝ)*edgeAt d r = (d+1:ℝ)*(cosh r)^2 := by
  have hn : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [edgeAt,mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hn.ne']
  linear_combination -((d:ℝ)+1) * (cosh_sq_sub_sinh_sq r)

lemma idealEdge_eq (hd : 2 ≤ d) :
    0 + (d:ℝ)*idealEdge d = (d+1:ℝ)*1^2 := by
  have hn : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [idealEdge,mul_div_cancel₀ _ hn.ne',zero_add,one_pow,mul_one]

theorem fixed_mean : FixedMean := by
  intro d hd P U h h' hu
  have hp := h.valid hd
  have hu' := h'.valid hd
  refine ⟨h.shape.vol_pos hd, ratio_pos hd h', ?_,?_⟩
  · have hl := quotient_bound hd hp hu' hu le_rfl
    rw [div_self (edgeMean_pos P).ne', Real.one_rpow,one_mul] at hl
    rw [finite_ratio h, finite_ratio h']
    exact mul_le_mul_of_nonneg_left hl (div_pos (radial_pos _) (radial_pos _)).le
  · rw [finite_ratio h, finite_ratio h',
      mul_right_inj' (div_pos (radial_pos d) (radial_pos (d-1))).ne']
    refine ⟨fun he => ?_,quotient_eq h.shape h'.shape hu⟩
    by_contra hn
    exact (quotient_strict hd hp hu' hu hn).ne he.symm

theorem ball_bound : BallBound := by
  intro d hd r _ P U h hb h' hu
  have hc := edge_finite hd h hb
  refine ⟨h.shape.vol_pos hd, ratio_pos hd h',hc,?_,?_⟩
  · rw [finite_ratio h, finite_ratio h',mul_left_comm]
    exact mul_le_mul_of_nonneg_left (quotient_bound hd (h.valid hd) (h'.valid hd) hu hc)
      (div_pos (radial_pos _) (radial_pos _)).le
  · rw [finite_ratio h, finite_ratio h',
      mul_right_inj' (div_pos (radial_pos d) (radial_pos (d-1))).ne']
    exact quotient_rigid hd (h.valid hd) (h'.valid hd) hu hc hb (edgeAt_eq hd r)

theorem ideal_bound : IdealBound := by
  intro d hd P U h hb h' hu
  have hc := edge_ideal hd h hb
  refine ⟨h.shape.vol_pos hd, horoRatio_pos hd h',hc,?_⟩
  rw [ideal_ratio hd h,ideal_ratio hd h']
  exact ⟨quotient_bound hd (h.valid hd) (h'.valid hd) hu hc,
    quotient_rigid hd (h.valid hd) (h'.valid hd) hu hc hb (idealEdge_eq hd)⟩

#print axioms fixed_mean
#print axioms ball_bound
#print axioms ideal_bound

end Hyp
