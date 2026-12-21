module

public import Hyperbolic.MetricGlobalStatement
public import Hyperbolic.MetricResults

/-! From homogeneous Borel sets to actual sets of metric points. Facets
can be included in all reference intersections. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {q b : ℝ} {P : Simplex d}

lemma volumeOf_cone (hp : Point p) (hf : Adapted f p) {s : Set (X d)}
    (hs : Homogeneous s) {S : Set (HyperPoint d)} (h : ∀ x, x ∈ S ↔ x.val ∈ s) :
    volumeOf f S = kleinVolume f s := by
  have he : {z : Spatial d | ‖z‖ < 1 ∧ ∃ x ∈ S, x.val = kleinMap f z} =
      {z | ‖z‖ < 1 ∧ kleinMap f z ∈ s} := by
    ext z
    simp only [mem_ofPred_eq]
    refine and_congr_right fun hz => ⟨?_,fun hh => ?_⟩
    · rintro ⟨x,hx,he⟩
      exact he ▸ (h x).mp hx
    exact ⟨⟨_,klein_point hp hf hz⟩,(h _).mpr hh,rfl⟩
  rw [volumeOf,he,induced_volume hf hs]
  rfl

lemma klein_ae (hp : Point p) (hf : Adapted f p) {s t : Set (X d)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : Homogeneous s) (hv : Homogeneous t)
    (he : s =ᵐ[coneMeasure d] t) : kleinVolume f s = kleinVolume f t := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (radial_pos d)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← klein_mass hp hf hs hu,← klein_mass hp hf ht hv,measure_congr he]

lemma closed_measurable (P : Simplex d) : MeasurableSet (closedRays P) := by
  simp only [closedRays,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (coord_cont P i).measurable

lemma closed_homogeneous (P : Simplex d) : Homogeneous (closedRays P) := by
  intro x a ha
  simp only [closedRays,mem_ofPred_eq,map_smul,Finsupp.smul_apply,smul_eq_mul,
    mul_nonneg_iff_of_pos_left ha]

lemma volumeOf_simplex (hp : Point p) (hf : Adapted f p) (h : Shape P q) :
    volumeOf f (simplexOf f P) = kleinVolume f (rays P) := by
  refine (volumeOf_cone hp hf (closed_homogeneous P) (projected_mem hp hf h)).trans ?_
  exact klein_ae hp hf (closed_measurable P) (rays_meas P) (closed_homogeneous P)
    (rays_homogeneous P) (closed_ae P)

lemma intersection_volume (hp : Point p) (hf : Adapted f p) (h : Shape P q)
    {s : Set (X d)} (hs : MeasurableSet s) (hu : Homogeneous s)
    {A : Set (HyperPoint d)} (ha : ∀ x, x ∈ A ↔ x.val ∈ s) :
    volumeOf f (simplexOf f P ∩ A) = kleinVolume f (rays P ∩ s) := by
  have hh : Homogeneous (closedRays P ∩ s) :=
    fun x a hx => and_congr (closed_homogeneous P x a hx) (hu x a hx)
  refine (volumeOf_cone hp hf hh (fun x => and_congr (projected_mem hp hf h x) (ha x))).trans ?_
  refine klein_ae hp hf ((closed_measurable P).inter hs) ((rays_meas P).inter hs) hh
    (fun x a hx => and_congr (rays_homogeneous P x a hx) (hu x a hx)) ?_
  filter_upwards [closed_ae P] with x hx
  exact and_congr hx Iff.rfl

lemma density_of_members (hp : Point p) (hf : Adapted f p) (h : Shape P q) (hb : 0 < b)
    {A : Idx d → Set (HyperPoint d)} (ha : ∀ i x, x ∈ A i ↔ L x.val (P i) ≤ b) :
    intersectionDensity f P A = modelDensity f b P := by
  rw [intersectionDensity,volumeOf_simplex hp hf h,modelDensity]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact intersection_volume hp hf h (member_meas _ _) (fun x _ ht => member_smul _ x _ ht)
    (fun x => (ha i x).trans (member_point x.point (h.future i) (h.all i i) hb).symm)

end Hyp
