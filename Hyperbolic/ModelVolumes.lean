module

public import Hyperbolic.Klein
public import Hyperbolic.SphereArea
public import Hyperbolic.Congruence

/-! The chart formula for the volume of a simplex and the intersection
density. Every adapted chart gives the same values. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace Hyp

variable {d : ℕ} {p : X d} {f : Frame d} {P U : Simplex d} {q b : ℝ}

lemma rays_homogeneous (P : Simplex d) : Homogeneous (rays P) := by
  intro x a ha
  simp only [rays,mem_ofPred_eq,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left ha]

lemma sector_homogeneous (b : ℝ) (P : Simplex d) (i) : Homogeneous (sector b P i) := by
  intro x a ha
  simp only [sector,link,mem_inter_iff,mem_ofPred_eq,map_smul,Finsupp.smul_apply,
    smul_eq_mul,mul_pos_iff_of_pos_left ha,member_smul _ _ _ ha]

theorem klein_simplex (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p) (h : Shape P q) :
    kleinVolume f (rays P) = ENNReal.ofReal (vol P) := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (radial_pos d)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← klein_mass hp hf (rays_meas _) (rays_homogeneous _),
    h.rays_measure hd, ENNReal.ofReal_mul (radial_pos d).le]

theorem klein_horosector (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (h : IdealVerts P) (i) :
    kleinVolume f (sector 1 P i) = ENNReal.ofReal (horoSector P i) := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (radial_pos d)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← klein_mass hp hf (sector_meas _ _ _) (sector_homogeneous _ _ _),
    horo_mass hd h, ENNReal.ofReal_mul (radial_pos d).le]

def modelDensity (f : Frame d) (b : ℝ) (U : Simplex d) :=
  (∑ i, kleinVolume f (rays U ∩ member b (U i))) / kleinVolume f (rays U)

theorem klein_density (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (h : Shape U q) (b : ℝ) : density b U = modelDensity f b U := by
  have hi (i) : coneMeasure d (rays U ∩ member b (U i)) =
      ENNReal.ofReal (radial d) * kleinVolume f (rays U ∩ member b (U i)) := by
    apply klein_mass hp hf ((rays_meas _).inter (member_meas _ _))
    exact fun x a ha => and_congr (rays_homogeneous U x a ha) (member_smul _ _ _ ha)
  simp only [density, modelDensity,hi,h.rays_measure hd,klein_simplex hd hp hf h,
    ENNReal.ofReal_mul (radial_pos d).le,← Finset.mul_sum,div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    mul_mul_mul_comm,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (radial_pos d)).ne'
      ENNReal.ofReal_ne_top,one_mul]

def modelRatio (f : Frame d) (g : Idx d → Frame d) (P : Simplex d) :=
  (∑ i, sphereArea (g i) P i) / (kleinVolume f (rays P)).toReal

lemma model_ratio (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (h : FiniteVerts P) {g : Idx d → Frame d} (hg : ∀ i, Adapted (g i) (P i)) :
    modelRatio f g P = ratio P := by
  simp only [modelRatio,ratio,klein_simplex hd hp hf h.shape,
    ENNReal.toReal_ofReal (h.shape.vol_pos hd).le, angular_area hd (hg _)]

theorem geometric_ball (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p) {r : ℝ} (hr : 0 < r)
    (h : FiniteVerts P) (hb : Common P (cosh r)) (h' : FiniteVerts U)
    (hu : Regular U (edgeAt d r)) {g k : Idx d → Frame d}
    (hg : ∀ i, Adapted (g i) (P i)) (hk : ∀ i, Adapted (k i) (U i)) :
    edgeMean P ≤ edgeAt d r ∧
    (edgeAt d r / edgeMean P) ^ (((d:ℝ)-1)/2) * modelRatio f k U ≤ modelRatio f g P ∧
    (modelRatio f g P = modelRatio f k U ↔ Congruent P U) := by
  rw [model_ratio hd hp hf h hg, model_ratio hd hp hf h' hk]
  obtain ⟨_,_,hc,hl,_⟩ := ball_bound d hd r hr P U h hb h' hu
  exact ⟨hc,hl,finite_equality hd hr h hb h' hu⟩

theorem geometric_ideal (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (h : IdealVerts P) (hb : Common P 1) (h' : IdealVerts U)
    (hu : Regular U (idealEdge d)) :
    edgeMean P ≤ idealEdge d ∧
    (idealEdge d / edgeMean P) ^ (((d:ℝ)-1)/2) * (modelDensity f 1 U).toReal ≤
      (∑ i, (kleinVolume f (sector 1 P i)).toReal) / (kleinVolume f (rays P)).toReal ∧
    ((∑ i, (kleinVolume f (sector 1 P i)).toReal) / (kleinVolume f (rays P)).toReal =
      (modelDensity f 1 U).toReal ↔ Congruent P U) := by
  obtain ⟨_,hpos,hc,hl,_⟩ := ideal_bound d hd P U h hb h' hu
  have hqc := (edgeMean_pos P).trans_le hc
  have hbc := reference_gap (d := d) hqc (idealEdge_eq hd)
  rw [← klein_density hd hp hf h'.shape,← local_eq_density h'.shape hu hqc hbc,
    ideal_density hd h',ENNReal.toReal_ofReal hpos.le]
  simp only [klein_simplex hd hp hf h.shape,klein_horosector hd hp hf h,
    ENNReal.toReal_ofReal (h.shape.vol_pos hd).le, ENNReal.toReal_ofReal (horo_pos hd h _).le]
  exact ⟨hc,hl,ideal_equality hd h hb h' hu⟩

#print axioms geometric_ball
#print axioms geometric_ideal
end Hyp
