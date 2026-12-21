module

public import Hyperbolic.Directions

/-! Solid angle as the area of the unit directions whose geodesics
enter the interior of the simplex at some strictly positive time. -/

@[expose] public section

noncomputable section
open Set Metric Real Filter Topology MeasureTheory
namespace Hyp
variable {d : ℕ} {P : Simplex d} {i : Idx d} {f : Frame d}

def geodesicAngle (f : Frame d) (P : Simplex d) (i : Idx d) :=
  (volume : Measure (Spatial d)).toSphere.real
    {w : sphere (0 : Spatial d) 1 |
      ∃ t : ℝ, 0 < t ∧ radialLine f w.val t ∈ rays P ∧ radialLine f w.val 0 = P i}

lemma radial_link (hf : Adapted f (P i)) (w : Spatial d) {t : ℝ} (ht : 0 < t) :
    radialLine f w t ∈ link P i ↔ f (0,w) ∈ link P i := by
  have hh : ((0:ℝ),sinh t • w) = sinh t • ((0:ℝ),w) := Prod.ext (by simp) rfl
  rw [radialLine,link_translate hf,hh,map_smul]
  simp only [link,mem_ofPred_eq,map_smul,Finsupp.smul_apply,smul_eq_mul,
    mul_pos_iff_of_pos_left (sinh_pos_iff.mpr ht)]

lemma enters_interior (hf : Adapted f (P i)) (w : Spatial d) :
    f (0,w) ∈ link P i ↔
      ∃ t : ℝ, 0 < t ∧ radialLine f w t ∈ rays P ∧ radialLine f w 0 = P i := by
  have ho : radialLine f w 0 = P i := by simp [radialLine,hf.origin]
  constructor
  · intro h
    have hh : 0 < P.repr (radialLine f w 0) i := by simp [ho]
    have hc := (coord_cont P i).continuousAt.comp (radial_velocity f w).continuousAt
    have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < P.repr (radialLine f w t) i :=
      (hc.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,hi⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0) (a := (0:ℝ))).and ha).exists
    refine ⟨t,ht,fun j => ?_,ho⟩
    by_cases hj : j = i
    · rwa [hj]
    exact (radial_link hf w ht).mpr h j hj
  rintro ⟨t,ht,hs,_⟩
  exact (radial_link hf w ht).mp (fun j _ => hs j)

theorem geodesic_angle (hd : 2 ≤ d) (hf : Adapted f (P i)) :
    angle P i = geodesicAngle f P i := by
  rw [angular_area hd hf]
  simp only [sphereArea,geodesicAngle,enters_interior hf]

#print axioms geodesic_angle
end Hyp
