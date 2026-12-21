module

public import Hyperbolic.NullFaces

/-! Each generic point has one source tile. Its incoming incidences
are in bijection with the distinct retained members containing it. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {p : Family d} {o : X d} {w : Marks}
  {P Q : Simplex d} {q b : ℝ} {I : Tuple d}

lemma Inside.eq (hw : SimpleMarks p w) (h : Inside p w o P) (h' : Inside p w o Q) : P = Q := by
  obtain ⟨⟨I,hc⟩,hx⟩ := h
  obtain ⟨⟨J,hc'⟩,hx'⟩ := h'
  have he := hc.disjoint hw.inj hc' hx hx'
  subst J
  exact hc.cols.unique hc'.cols

lemma Inside.sample_eq (hw : SimpleMarks p w) (h : Inside p w o P) (g : Simplex d → ℝ≥0∞) :
    sample g p w o = g P := by
  have he : ∃ Q, Inside p w o Q := ⟨P,h⟩
  rw [sample,dite_eq_left he,h.eq hw he.choose_spec]

lemma Cover.unique_tile (h : Cover q b p) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (hw : SimpleMarks p w) (ho : Point o) (hx : OffWalls p o) :
    ∃! P, Inside p w o P := by
  obtain ⟨P,⟨I,hc⟩,hr⟩ := h.every_ray (by rcases hq with rfl|rfl <;> norm_num) hb hw
    ⟨ho.1,zero_lt_one.trans_eq ho.2.symm⟩
  have hi : Inside p w o P := ⟨⟨I,hc⟩,fun i => (hr i).lt_of_ne (hx I P hc.cols i).symm⟩
  exact ⟨P,hi,fun _ h' => h'.eq hw hi⟩

lemma cell_out_eq (hw : SimpleMarks p w) (hc : Cell p w I P) (hx : o ∈ rays P) (b : ℝ) :
    (∫⁻ y, flow b p w o y ∂coneMeasure d) = localDensity b P := by
  unfold flow
  rw [lintegral_tsum (f := fun t y => parcel b p w o y t)
    (fun t => (parcel_meas b measurable_const measurable_const
      measurable_const measurable_id t).aemeasurable),
    tsum_prod (f := fun J i => ∫⁻ y, parcel b p w o y (J,i) ∂coneMeasure d),tsum_eq_single I]
  · have hi (i) : (∫⁻ y, parcel b p w o y (I,i) ∂coneMeasure d) =
        (coneMeasure d (rays P))⁻¹ * coneMeasure d (sector b P i) := by
      simp only [hc.parcel_eq b,hx,true_and]
      exact lintegral_indicator_const (sector_meas _ _ _) _
    simp_rw [tsum_fintype,hi,← Finset.mul_sum,localDensity,div_eq_mul_inv]
    exact mul_comm _ _
  intro J hJ
  have hz (i : Idx d) (y) : parcel b p w o y (J,i) = 0 := by
    unfold parcel
    split
    next h =>
      obtain ⟨⟨Q,hq⟩,hr,_⟩ := h
      rw [hq.cols.ray] at hr
      exact (hJ (hq.disjoint hw.inj hc hr hx)).elim
    · rfl
  simp only [hz,lintegral_zero,tsum_zero]

lemma incoming_eq (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (h : Cover q b p) (hw : SimpleMarks p w) (ho : Point o) (hx : OffWalls p o) :
    (∫⁻ x, flow b p w x o ∂coneMeasure d) = reduced b p o := by
  let F := received b p w o
  let S := Function.support F
  let T := {v : X d | Retained p v ∧ L o v ≤ b}
  let V (t : Inc d) := p (t.1 t.2)
  have hi (t : S) : V t.val ∈ T ∧ F t.val = 1 := by
    obtain ⟨⟨I,i⟩,ht⟩ := t
    obtain ⟨P,hc,hs⟩ := received_support ht
    have hp := hc.cols.shape h hq
    have hh := (member_point ho (hp.future i) (hp.all i i) hb).mp hs.2
    exact ⟨show p (I i) ∈ T by rw [← hc.cols i];exact ⟨hc.retained i,hh⟩,
      received_one hd hp hc hs⟩
  let f : S → T := fun t => ⟨_,(hi t).1⟩
  have he : Injective f := by
    rintro ⟨⟨I,i⟩,ht⟩ ⟨⟨J,j⟩,hu⟩ h'
    obtain ⟨P,hc,_⟩ := received_support ht
    obtain ⟨Q,hq',_⟩ := received_support hu
    have hcol : p (I i) = p (J j) := congrArg Subtype.val h'
    exact receives_once (b := b) (y := o) hw.inj
      (hc.same_index hq' (i := i) (j := j) (by rw [hc.cols,hq'.cols,hcol]))
  have ho' : Surjective f := by
    rintro ⟨v,hv,hl⟩
    obtain ⟨P,⟨I,hc⟩,i,he',hr⟩ := h.fill hq hb hw hv ho
    have hp := hc.cols.shape h hq
    have hs : o ∈ sector b P i := by
      refine ⟨fun j hj => (hr _ hj).lt_of_ne (hx I P hc.cols j).symm,?_⟩
      exact (member_point ho (hp.future i) (hp.all i i) hb).mpr (by rwa [he'])
    have ht : F (I,i) = 1 := received_one hd hp hc hs
    exact ⟨⟨(I,i),ht.trans_ne one_ne_zero⟩,Subtype.ext ((hc.cols i).symm.trans he')⟩
  unfold flow
  rw [lintegral_tsum (f := fun t x => parcel b p w x o t)
    (fun t => (parcel_meas b measurable_const measurable_const
      measurable_id measurable_const t).aemeasurable)]
  change ∑' t, F t = ∑' _ : T, (1:ℝ≥0∞)
  rw [← tsum_subtype_eq_of_support_subset (Set.Subset.refl (Function.support F))]
  exact (tsum_congr fun t => (hi t).2).trans
    ((Equiv.ofBijective f ⟨he,ho'⟩).tsum_eq (fun _ => (1:ℝ≥0∞)))

end Hyp
