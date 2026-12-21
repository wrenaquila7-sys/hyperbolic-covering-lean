module

public import Hyperbolic.Incidence
public import Hyperbolic.Balance

/-! At a unit point equality in the incoming estimate forces each
covering label at that point to occur in a marked simplex. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Function
open scoped ENNReal Classical
namespace Hyp
variable {d : ℕ} {q b c : ℝ} {o : X d} {p : Family d} {w : Marks}

def present (b : ℝ) (p : Family d) (o : X d) := {j | L o (p j) ≤ b}

lemma present_finite (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b)
    (hp : Cover q b p) (ho : Point o) : (present b p o).Finite := by
  have hh := (compact_incidence_iff hq hb hp.1).mpr hp.2.1
  exact (hh {o} isCompact_singleton (by rintro _ rfl; exact ho)).subset
    (fun j hj => ⟨o,rfl,hj⟩)

lemma present_count (b : ℝ) (p : Family d) (o : X d) :
    multiplicity b p o = ∑' _ : present b p o, (1:ℝ≥0∞) := by
  let f (j : ℕ) := if L o (p j) ≤ b then (1:ℝ≥0∞) else 0
  have h : support f ⊆ present b p o := by
    intro j hj
    by_contra hn
    exact hj (ite_eq_right hn)
  change (∑' j, f j) = _
  rw [← tsum_subtype_eq_of_support_subset h]
  exact tsum_congr fun j => ite_eq_left j.property

lemma received_count (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (h : Cover q b p) :
    incomingAt b o p w = ∑' _ : support (received b p w o), (1:ℝ≥0∞) := by
  unfold incomingAt flow
  rw [lintegral_tsum (f := fun t x => parcel b p w x o t)
    (fun t => (parcel_meas b measurable_const measurable_const
      measurable_id measurable_const t).aemeasurable)]
  change (∑' t, received b p w o t) = _
  rw [← tsum_subtype_eq_of_support_subset (Set.Subset.refl (support (received b p w o)))]
  apply tsum_congr
  rintro ⟨⟨I,i⟩,ht⟩
  obtain ⟨P,hc,hs⟩ := received_support ht
  exact received_one hd (hc.cols.shape h hq) hc hs

lemma all_present (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b)
    (h : Cover q b p) (hw : SimpleMarks p w) (ho : Point o)
    (he : incomingAt b o p w = multiplicity b p o) {j} (hj : L o (p j) ≤ b) :
    ∃ I P, Cell p w I P ∧ j ∈ range I := by
  let S := support (received b p w o)
  let T := present b p o
  have hi (t : S) : t.val.1 t.val.2 ∈ T := by
    obtain ⟨⟨I,i⟩,ht⟩ := t
    obtain ⟨P,hc,hs⟩ := received_support ht
    have hp := hc.cols.shape h hq
    change L o (p (I i)) ≤ b
    rw [← hc.cols i]
    exact (member_point ho (hp.future i) (hp.all i i) (zero_lt_one.trans_le hb)).mp hs.2
  let f : S → T := fun t => ⟨_,hi t⟩
  have hin : Injective f := fun _ _ h' => receives_once (b := b) (y := o) hw.inj
    (congrArg Subtype.val h')
  let : Fintype T := (present_finite hq hb h ho).fintype
  let : Fintype S := Fintype.ofInjective f hin
  rw [received_count hd hq h,present_count] at he
  change (∑' _ : S, (1:ℝ≥0∞)) = ∑' _ : T, (1:ℝ≥0∞) at he
  have hc : Fintype.card S = Fintype.card T := by simpa [tsum_fintype] using he
  obtain ⟨⟨⟨I,i⟩,ht⟩,he'⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hin,hc⟩).2 ⟨j,hj⟩
  obtain ⟨P,hc',_⟩ := received_support ht
  exact ⟨I,P,hc',i,congrArg Subtype.val he'⟩

end Hyp
