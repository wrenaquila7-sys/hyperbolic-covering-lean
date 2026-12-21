module

public import Hyperbolic.EdgeError

/-! The gain factor also applies to the volume of actual sectors. -/

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {P U : Simplex d} {q b c : ℝ}

def GainBound (q b c : ℝ) (U : Simplex d) :=
  ∀ P : Simplex d, Shape P q → Common P b →
    density b U * gain c P ≤ localDensity b P

lemma finite_gain (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (h' : FiniteVerts U)
    (hu : Regular U (edgeAt d r)) : GainBound 1 (cosh r) (edgeAt d r) U := by
  intro P h hb
  have hp : FiniteVerts P := fun i => ⟨h.future i,h.diag i⟩
  obtain ⟨_,hpos,hc,hbnd,_⟩ := ball_bound d hd r hr P U hp hb h' hu
  have hqc := (mean_gt_one hd hp).trans_le hc
  have hbc := reference_gap (d := d) hqc (edgeAt_eq hd r)
  rw [← local_eq_density h'.shape hu hqc hbc,finite_density hd h' h',
    finite_density hd hp h',mul_assoc,gain,← ENNReal.ofReal_mul hpos.le,mul_comm (ratio U)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hbnd) _

lemma ideal_gain (hd : 2 ≤ d) (h' : IdealVerts U)
    (hu : Regular U (idealEdge d)) : GainBound 0 1 (idealEdge d) U := by
  intro P h hb
  have hp : IdealVerts P := fun i => ⟨h.future i,h.diag i⟩
  obtain ⟨_,hpos,hc,hbnd,_⟩ := ideal_bound d hd P U hp hb h' hu
  have hqc := (edgeMean_pos P).trans_le hc
  have hbc := reference_gap (d := d) hqc (idealEdge_eq hd)
  rw [← local_eq_density h'.shape hu hqc hbc,ideal_density hd h',ideal_density hd hp,
    gain,← ENNReal.ofReal_mul hpos.le,mul_comm (horoRatio U)]
  exact ENNReal.ofReal_le_ofReal hbnd

end Hyp
