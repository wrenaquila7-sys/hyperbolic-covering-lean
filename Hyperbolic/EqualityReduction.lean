module

public import Hyperbolic.RegularLabels
public import Hyperbolic.TightRays
public import Hyperbolic.Visible

/-! The mean is the comparison density exactly when almost every marked
decomposition uses all labels and has every simplex regular with the
comparison pairing c (Regular P c, where c is edgeAt d r for balls and
idealEdge d, that is (d+1)/d, for horoballs), so that every simplex is
congruent to T_r with its members. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
namespace Hyp
variable {d : ℕ} {U : Simplex d} {q b c : ℝ} {p : Family d} {w : Marks}

lemma tight_all (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b)
    (hs : SharpSectors q b c U) (h : Cover q b p) (hw : SimpleMarks p w)
    (ht : ∀ᵐ x ∂coneMeasure d, Tight U b (unitRay x) p w) : AllRegular p w c := by
  have hb' := zero_lt_one.trans_le hb
  refine ⟨fun _ hP => tight_regular hd hq hb' hs h hw ht hP,fun j => ?_⟩
  obtain ⟨x,hx,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (member_pos hq hb hlt (h.1 j)).ne' (ae_restrict_of_ae ht)
  have hl : 0 ≤ L (p j) (p j) := by rw [(h.1 j).2];rcases hq with rfl|rfl <;> norm_num
  have hf := member_future (h.1 j).1 hl hx
  have hu : Point (unitRay x) := normed_point hf
  exact all_present hd hq hb h hw hu he.2
    ((member_point hu (h.1 j).1 hl hb').mp ((unitRay_member _ _ hf).mpr hx))

theorem mean_equality (hd : 2 ≤ d) (hU : Shape U q) (hq : q = 0 ∨ q = 1)
    (hb : 1 ≤ b) (hlt : q < b) (hu : SimplexInequality q b U) (hs : SharpSectors q b c U) :
    MeanEquality d q b c U := by
  intro ρ hρ hi hc o ho
  have hb' := zero_lt_one.trans_le hb
  constructor
  · intro he
    filter_upwards [hc,tight_rays hd hU hq hb' hu hi hc ho he] with p hp ht
    filter_upwards [simple_ae p,ht] with w hw ht'
    exact tight_all hd hq hb hlt hs hp hw ht'
  intro ha
  rw [averaging_identity hd hU hq hb' hi hc ho,no_deletion ha,zero_add]
  refine Eq.trans ?_ (show (∫⁻ _ : Family d, ∫⁻ _ : Marks, density b U ∂markLaw ∂ρ) =
    density b U by simp)
  apply lintegral_congr_ae
  filter_upwards [hc,no_wall hd hU hi ho,ha] with p hp hx hall
  apply lintegral_congr_ae
  filter_upwards [simple_ae p,hall] with w hw hr
  obtain ⟨P,hP,_⟩ := hp.unique_tile hq hb' hw ho hx
  rw [hP.sample_eq hw]
  obtain ⟨I,hI⟩ := hP.1
  exact (hs P (hI.cols.shape hp hq) (hI.common hp hb')).mpr (hr.1 P hP.1)

theorem equality_reduction : EqualityReduction := by
  intro d hd
  constructor
  · intro r hr U hU hu
    have h : 1 < cosh r := one_lt_cosh.mpr hr.ne'
    exact mean_equality hd hU.shape (.inr rfl) h.le h
      (finite_sectors hd hr hU hu) (sharp_finite hd hr hU hu)
  intro U hU hu
  exact mean_equality hd hU.shape (.inl rfl) le_rfl zero_lt_one
    (ideal_sectors hd hU hu) (sharp_ideal hd hU hu)

#print axioms equality_reduction
end Hyp
