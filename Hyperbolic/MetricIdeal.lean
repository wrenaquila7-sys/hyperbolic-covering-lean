module

public import Hyperbolic.MetricIdealStatement
public import Hyperbolic.MetricGlobal

/-! The decorated equality case is isometry of the assigned horoballs. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {P U : Simplex d}

lemma Motion.light {e : X d ≃ₗ[ℝ] X d} (he : Motion e) (h : Lightlike p) :
    Lightlike (e p) := by
  obtain ⟨y,hy⟩ := h.origin
  exact light_sign ((he.2 y).mpr hy.point) ((he.1 _ _).trans h.2) ((he.1 _ _).trans hy.pairing)

lemma metric_ideal_congruent (hd : 2 ≤ d) (hp : IdealVerts P) (hu : IdealVerts U) :
    Congruent P U ↔
      ∃ e : HyperPoint d ≃ᵢ HyperPoint d, ∀ i x, x ∈ horoball (P i) ↔ e x ∈ horoball (U i) := by
  constructor
  · rintro ⟨e,he,hh⟩
    refine ⟨he.isometry,fun i x => ?_⟩
    change L x.val (P i) ≤ 1 ↔ L (e x.val) (U i) ≤ 1
    rw [← hh,he.1]
  rintro ⟨g,hg⟩
  obtain ⟨e,⟨he,h⟩,_⟩ := extend_isometry hd g
  refine ⟨e,he,fun i => horoball_injective (he.light (hp i)) (hu i) ?_⟩
  ext x
  obtain ⟨y,rfl⟩ := g.surjective x
  rw [← hg]
  change L (g y).val (e (P i)) ≤ 1 ↔ L y.val (P i) ≤ 1
  rw [← h,he.1]

lemma volumeOf_horosector (hp : Point p) (hf : Adapted f p)
    (h : IdealVerts P) (i : Idx d) :
    volumeOf f ({x | x.val ∈ link P i} ∩ horoball (P i)) = kleinVolume f (sector 1 P i) := by
  apply volumeOf_cone hp hf (sector_homogeneous _ _ _)
  intro x
  exact and_congr Iff.rfl (member_point x.point (h i).1 (h i).2.ge zero_lt_one).symm

theorem metric_ideal_bound : MetricIdealBound := by
  intro d hd p f hp hf P U h hP hU hu
  obtain ⟨x,hx⟩ := hP
  have hc : Common P 1 := ⟨x.val,x.point,hx⟩
  have hh := (ideal_reference hd hU).mp hu
  dsimp only
  rw [density_of_members hp hf hU.shape zero_lt_one (A := fun i => horoball (U i))
    (fun _ _ => Iff.rfl),← metric_ideal_congruent hd h hU]
  simp only [horoballRatio,volumeOf_horosector hp hf h,volumeOf_simplex hp hf h.shape]
  exact geometric_ideal hd hp hf h hc hU hh

#print axioms metric_ideal_bound
end Hyp
