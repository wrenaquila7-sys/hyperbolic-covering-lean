module

public import Hyperbolic.Selection

/-! Mass sent along each simplex–vertex incidence. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {p : Family d} {P : Simplex d} {I : Tuple d} {w : Marks} {b : ℝ}

abbrev Inc (d : ℕ) := Tuple d × Idx d

def parcel (b : ℝ) (p : Family d) (w : Marks) (x y : X d) (t : Inc d) : ℝ≥0∞ :=
  if chosen p w t.1 ∧ x ∈ rayAt p t.1 ∧ y ∈ sectorAt b p t.1 t.2
    then (coneMeasure d (rayAt p t.1))⁻¹ else 0

def flow (b : ℝ) (p : Family d) (w : Marks) (x y : X d) : ℝ≥0∞ :=
  ∑' t : Inc d, parcel b p w x y t

variable {α : Type*} [MeasurableSpace α] {u : α → Family d} {v : α → Marks} {x y : α → X d}

lemma parcel_meas (b : ℝ) (hu : Measurable u) (hv : Measurable v)
    (hx : Measurable x) (hy : Measurable y) (t : Inc d) :
    Measurable fun z => parcel b (u z) (v z) (x z) (y z) t := by
  apply Measurable.ite _ ((mass_meas t.1).comp hu).inv measurable_const
  exact (chosen_meas hu hv t.1).inter
    ((ray_meas hu t.1 hx).inter (sectorAt_meas b hu t.1 t.2 hy))

lemma flow_meas (b : ℝ) (hu : Measurable u) (hv : Measurable v)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => flow b (u z) (v z) (x z) (y z) :=
  Measurable.tsum (parcel_meas b hu hv hx hy)

lemma Cell.parcel_eq (hc : Cell p w I P) (b : ℝ) (x y : X d) (i) :
    parcel b p w x y (I,i) =
      if x ∈ rays P ∧ y ∈ sector b P i then (coneMeasure d (rays P))⁻¹ else 0 := by
  have hh : chosen p w I := ⟨P,hc⟩
  simp only [parcel,hh,hc.cols.ray,hc.cols.sect,true_and]

end Hyp
