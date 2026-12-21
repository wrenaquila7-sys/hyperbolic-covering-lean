module

public import Hyperbolic.ExactMeans

/-! Exchange the quantifiers to obtain tight estimates at almost all
rays of almost every marked realisation. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Function Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {P U : Simplex d} {q b c : ℝ} {o : X d} {ρ : Measure (Family d)}
  {p : Family d} {w : Marks}

def unitRay (x : X d) := (√(L x x))⁻¹ • x

lemma unitRay_meas : Measurable (unitRay (d := d)) :=
  diagonal_cont.measurable.sqrt.inv.smul measurable_id

lemma unitRay_member (b : ℝ) (v : X d) {x} (hx : Future x) :
    unitRay x ∈ member b v ↔ x ∈ member b v :=
  member_smul _ _ _ (inv_pos.mpr (sqrt_pos.mpr hx.2))

lemma mult_joint {α : Type*} [MeasurableSpace α] (b : ℝ) {u : α → Family d} {t : α → X d}
    (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun z => multiplicity b (u z) (t z)) := by
  apply Measurable.tsum
  intro j
  have hm : Measurable (fun z => L (t z) (u z j)) := by
    unfold L time; fun_prop
  exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const measurable_const

lemma tight_meas {α : Type*} [MeasurableSpace α] (U : Simplex d) (b : ℝ)
    {u : α → Family d} {v : α → Marks} {t : α → X d}
    (hu : Measurable u) (hv : Measurable v) (ht : Measurable t) :
    MeasurableSet {z | Tight U b (t z) (u z) (v z)} := by
  have h1 : Measurable (fun z => outgoingAt b (t z) (u z) (v z)) :=
    (flow_meas b (hu.comp measurable_fst) (hv.comp measurable_fst)
      (ht.comp measurable_fst) measurable_snd).lintegral_prod_right'
  have h2 : Measurable (fun z => incomingAt b (t z) (u z) (v z)) :=
    (flow_meas b (hu.comp measurable_fst) (hv.comp measurable_fst)
      measurable_snd (ht.comp measurable_fst)).lintegral_prod_right'
  exact (measurableSet_eq_fun h1 (measurable_const (a := density b U))).inter
    (measurableSet_eq_fun h2 (mult_joint b hu ht))

lemma triple_exchange {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {τ : Measure γ} [SFinite μ] [SFinite ν] [SFinite τ]
    (P : α → β → γ → Prop) (hm : MeasurableSet {z : α × (β × γ) | P z.1 z.2.1 z.2.2})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ᵐ z ∂τ, P x y z) :
    ∀ᵐ y ∂ν, ∀ᵐ z ∂τ, ∀ᵐ x ∂μ, P x y z := by
  have ha : ∀ᵐ x ∂μ, ∀ᵐ u ∂ν.prod τ, P x u.1 u.2 := by
    filter_upwards [h] with x hx
    exact (Measure.ae_prod_iff_ae_ae (p := fun u : β × γ => P x u.1 u.2)
      ((measurable_const (a := x)).prodMk measurable_id hm)).mpr hx
  exact Measure.ae_ae_of_ae_prod (p := fun u => ∀ᵐ x ∂μ, P x u.1 u.2)
    ((Measure.ae_ae_comm (p := fun x (u : β × γ) => P x u.1 u.2) hm).mp ha)

theorem tight_rays [IsProbabilityMeasure ρ] (hd : 2 ≤ d) (hU : Shape U q)
    (hq : q = 0 ∨ q = 1) (hb : 0 < b) (hu : SimplexInequality q b U) (hi : Invariant ρ)
    (hc : ∀ᵐ p ∂ρ, Cover q b p) (ho : Point o)
    (he : (∫⁻ p, multiplicity b p o ∂ρ) = density b U) :
    ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, ∀ᵐ x ∂coneMeasure d, Tight U b (unitRay x) p w := by
  refine triple_exchange (fun x p w => Tight U b (unitRay x) p w) ?_ ?_
  · exact tight_meas U b measurable_snd.fst measurable_snd.snd (unitRay_meas.comp measurable_fst)
  filter_upwards [cone_future d] with x hx
  have hp : Point (unitRay x) := normed_point hx
  exact mean_tight hd hU hq hb hu hi hc hp ((hi.mean_eq b hp ho).trans he)

lemma tight_regular (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (hs : SharpSectors q b c U) (h : Cover q b p) (hw : SimpleMarks p w)
    (ht : ∀ᵐ x ∂coneMeasure d, Tight U b (unitRay x) p w) (hP : P ∈ tiles p w) :
    Regular P c := by
  obtain ⟨I,hc⟩ := hP
  have hp := hc.cols.shape h hq
  obtain ⟨x,hx,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hp.rays_pos hd).ne'
    (ae_restrict_of_ae ht)
  have hpos := inv_pos.mpr (sqrt_pos.mpr (hp.rays_future hd hx).2)
  have hr : unitRay x ∈ rays P := fun i => by
    rw [unitRay,map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact mul_pos hpos (hx i)
  exact (hs P hp (hc.common h hb)).mp ((cell_out_eq hw hc hr b).symm.trans he.1)

end Hyp
