module

public import Hyperbolic.SectorFactor

/-! Local comparison using the original constant defined by intersections. -/

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Hyp

variable {d : ℕ} {P U : Simplex d} {q b : ℝ}

def SimplexInequality (q b : ℝ) (U : Simplex d) : Prop :=
  ∀ P : Simplex d, Shape P q → Common P b → density b U ≤ localDensity b P

lemma factor_one (hd : 2 ≤ d) {c m : ℝ} (hp : 0 < m) (hc : m ≤ c) :
    1 ≤ (c / m)^(((d:ℝ)-1)/2) := by
  have : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact one_le_rpow ((one_le_div hp).mpr hc) (by linarith)

theorem finite_sectors (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (h' : FiniteVerts U)
    (hu : Regular U (edgeAt d r)) : SimplexInequality 1 (cosh r) U := by
  intro P h hb
  have hp : FiniteVerts P := fun i => ⟨h.future i,h.diag i⟩
  obtain ⟨_,hpos,hc,hbnd,_⟩ := ball_bound d hd r hr P U hp hb h' hu
  have hl := (le_mul_of_one_le_left hpos.le (factor_one hd (edgeMean_pos P) hc)).trans hbnd
  have hqc := (mean_gt_one hd hp).trans_le hc
  have hbc := reference_gap (d := d) hqc (edgeAt_eq hd r)
  rw [← local_eq_density h'.shape hu hqc hbc,finite_density hd h' h',finite_density hd hp h']
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hl) _

theorem ideal_sectors (hd : 2 ≤ d) (h' : IdealVerts U)
    (hu : Regular U (idealEdge d)) : SimplexInequality 0 1 U := by
  intro P h hb
  have hp : IdealVerts P := fun i => ⟨h.future i,h.diag i⟩
  obtain ⟨_,hpos,hc,hbnd,_⟩ := ideal_bound d hd P U hp hb h' hu
  have hl := (le_mul_of_one_le_left hpos.le (factor_one hd (edgeMean_pos P) hc)).trans hbnd
  have hqc := (edgeMean_pos P).trans_le hc
  have hbc := reference_gap (d := d) hqc (idealEdge_eq hd)
  rw [← local_eq_density h'.shape hu hqc hbc,ideal_density hd h',ideal_density hd hp]
  exact ENNReal.ofReal_le_ofReal hl

#print axioms finite_sectors
#print axioms ideal_sectors

end Hyp
