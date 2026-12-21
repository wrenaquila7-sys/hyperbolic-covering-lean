module

public import Hyperbolic.Kernel
public import Hyperbolic.Fan
public import Hyperbolic.SectorBound

/-! Outgoing and incoming integrals for a fixed marked family. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {p : Family d} {P U : Simplex d} {I : Tuple d}
  {w : Marks} {b q : ℝ} {x y : X d}

lemma cell_out (hc : Cell p w I P) (hx : x ∈ rays P) (b : ℝ) :
    localDensity b P ≤ ∫⁻ y, flow b p w x y ∂coneMeasure d := by
  let f (t : Inc d) := ∫⁻ y, parcel b p w x y t ∂coneMeasure d
  have h (i) : f (I,i) = (coneMeasure d (rays P))⁻¹ * coneMeasure d (sector b P i) := by
    unfold f
    simp only [hc.parcel_eq b,hx,true_and]
    exact lintegral_indicator_const (sector_meas b P i) _
  unfold flow
  rw [lintegral_tsum (f := fun t y => parcel b p w x y t) (fun t => (parcel_meas b measurable_const measurable_const
    measurable_const measurable_id t).aemeasurable)]
  have hi : Function.Injective (fun i : Idx d => (I,i)) := fun _ _ h => (Prod.mk.inj h).2
  have he := tsum_comp_le_tsum_of_injective hi f
  rw [tsum_fintype] at he
  simp_rw [h,← Finset.mul_sum] at he
  rw [localDensity,div_eq_mul_inv,mul_comm]
  exact he

theorem outgoing (hq : q = 0 ∨ q = 1) (hb : 0 < b) (hu : SimplexInequality q b U)
    (h : Cover q b p) (hw : SimpleMarks p w) :
    ∀ᵐ x ∂coneMeasure d, density b U ≤ ∫⁻ y, flow b p w x y ∂coneMeasure d := by
  filter_upwards [generic_ae p,cone_future d] with x hg hx
  obtain ⟨I,P,hc,hr⟩ := h.cell_at (by rcases hq with rfl|rfl <;> norm_num) hb hw hx hg
  exact (hu P (hc.cols.shape h hq) (hc.common h hb)).trans (cell_out hc hr b)

def received (b : ℝ) (p : Family d) (w : Marks) (y : X d) (t : Inc d) :=
  ∫⁻ x, parcel b p w x y t ∂coneMeasure d

lemma received_support {t : Inc d} (ht : received b p w y t ≠ 0) :
    ∃ P, Cell p w t.1 P ∧ y ∈ sector b P t.2 := by
  by_contra hn
  apply ht
  have hz (x) : parcel b p w x y t = 0 := by
    unfold parcel
    split
    next h =>
      obtain ⟨⟨P,hc⟩,_,hy⟩ := h
      rw [hc.cols.sect] at hy
      exact (hn ⟨P,hc,hy⟩).elim
    · rfl
  simp [received,hz]

lemma received_one (hd : 2 ≤ d) (h : Shape P q) (hc : Cell p w I P) {i}
    (hy : y ∈ sector b P i) : received b p w y (I,i) = 1 := by
  unfold received
  simp only [hc.parcel_eq b,hy,and_true]
  exact (lintegral_indicator_const (rays_meas P) _).trans
    (ENNReal.inv_mul_cancel (h.rays_pos hd).ne' (h.rays_finite hd))

lemma receives_once (hw : Function.Injective w) :
    Function.Injective (fun t : Function.support (received b p w y) => t.val.1 t.val.2) := by
  rintro ⟨⟨I,i⟩,ht⟩ ⟨⟨J,j⟩,hs⟩ he
  obtain ⟨P,hc,hy⟩ := received_support ht
  obtain ⟨Q,hc',hy'⟩ := received_support hs
  have hIJ : I = J := hc.link_unique hw hc' he hy.1 hy'.1
  subst J
  have hij : i = j := hc.cols.inj he
  subst j
  rfl

theorem incoming (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (h : Cover q b p) (hw : SimpleMarks p w) (hy : Point y) :
    (∫⁻ x, flow b p w x y ∂coneMeasure d) ≤ multiplicity b p y := by
  unfold flow
  rw [lintegral_tsum (f := fun t x => parcel b p w x y t) (fun t => (parcel_meas b measurable_const measurable_const
    measurable_id measurable_const t).aemeasurable)]
  let f := received b p w y
  let g := fun j => if L y (p j) ≤ b then (1:ℝ≥0∞) else 0
  change ∑' t, f t ≤ ∑' j, g j
  rw [← tsum_subtype_eq_of_support_subset (Set.Subset.refl (Function.support f))]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (receives_once
    (b := b) (p := p) (y := y) hw.inj) g)
  apply tsum_le_tsum
  rintro ⟨⟨I,i⟩,ht⟩
  obtain ⟨P,hc,hs⟩ := received_support ht
  have hp := hc.cols.shape h hq
  have hh := (member_point hy (hp.future i) (hp.all i i) hb).mp hs.2
  rw [hc.cols i] at hh
  change received b p w y (I,i) ≤ if L y (p (I i)) ≤ b then 1 else 0
  rw [received_one hd hp hc hs,ite_eq_left hh]

end Hyp
