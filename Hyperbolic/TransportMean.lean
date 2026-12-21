module

public import Hyperbolic.Expectation
public import Hyperbolic.Accounting

/-! The invariant mean, including infinite expectation and repeated
members, using only Tonelli and reflections. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {q b : ℝ} {U : Simplex d} {ρ : Measure (Family d)} [IsProbabilityMeasure ρ]

lemma ae_lower_expectation {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν]
    {g : α → β → ℝ≥0∞} {D : ℝ≥0∞} (hm : Measurable (uncurry g))
    (h : ∀ᵐ a ∂μ, ∀ᵐ x ∂ν, D ≤ g a x) :
    ∀ᵐ x ∂ν, D ≤ ∫⁻ a, g a x ∂μ := by
  have hh : ∀ᵐ x ∂ν, ∀ᵐ a ∂μ, D ≤ g a x :=
    (Measure.ae_ae_comm (p := fun a x => D ≤ g a x)
      (measurableSet_le measurable_const hm)).mp h
  filter_upwards [hh] with x hx
  exact (show D = ∫⁻ _ : α, D ∂μ by simp).trans_le (lintegral_mono_ae hx)

lemma mean_out (hq : q = 0 ∨ q = 1) (hb : 0 < b) (hu : SimplexInequality q b U)
    (h : ∀ᵐ p ∂ρ, Cover q b p) :
    ∀ᵐ x ∂coneMeasure d, density b U ≤ ∫⁻ y, expected ρ b x y ∂coneMeasure d := by
  let g (p : Family d) (w : Marks) (x : X d) := ∫⁻ y, flow b p w x y ∂coneMeasure d
  have hg {α : Type} [MeasurableSpace α] {u : α → Family d} {v : α → Marks} {t : α → X d}
      (hu : Measurable u) (hv : Measurable v) (ht : Measurable t) :
      Measurable fun z => g (u z) (v z) (t z) := by
    apply Measurable.lintegral_prod_right
    exact flow_meas b (hu.comp measurable_fst) (hv.comp measurable_fst)
      (ht.comp measurable_fst) measurable_snd
  have hm : Measurable (uncurry fun p x => ∫⁻ w, g p w x ∂markLaw) := by
    change Measurable fun z : Family d × X d => ∫⁻ w, g z.1 w z.2 ∂markLaw
    apply Measurable.lintegral_prod_right
    exact hg measurable_fst.fst measurable_snd measurable_fst.snd
  have hh : ∀ᵐ p ∂ρ, ∀ᵐ x ∂coneMeasure d, density b U ≤ ∫⁻ w, g p w x ∂markLaw := by
    filter_upwards [h] with p hp
    apply ae_lower_expectation (g := g p) (hg measurable_const measurable_fst measurable_snd)
    exact (simple_ae p).mono fun _ hw => outgoing hq hb hu hp hw
  filter_upwards [ae_lower_expectation hm hh] with x hx
  exact hx.trans_eq (swap_expectation ρ (fun p w => flow b p w x)
    (flow_meas b measurable_fst.fst measurable_fst.snd measurable_const measurable_snd))

lemma mean_in (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (h : ∀ᵐ p ∂ρ, Cover q b p) {x} (hx : Point x) :
    (∫⁻ y, expected ρ b y x ∂coneMeasure d) ≤ ∫⁻ p, multiplicity b p x ∂ρ := by
  refine (swap_expectation ρ (fun p w y => flow b p w y x)
    (flow_meas b measurable_fst.fst measurable_fst.snd measurable_snd measurable_const)).symm.trans_le ?_
  apply lintegral_mono_ae
  filter_upwards [h] with p hp
  refine (lintegral_mono_ae ((simple_ae p).mono fun _ hw =>
    incoming hd hq hb hp hw hx)).trans ?_
  simp

theorem transport_mean (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (hU : Shape U q) (hu : SimplexInequality q b U) : MeanBound d q b U := by
  intro ρ hρ hi hc o ho
  obtain ⟨x,hx,hout⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hU.rays_pos hd).ne'
    (ae_restrict_of_ae (mean_out hq hb hu hc))
  have hf := hU.rays_future hd hx
  have hp := normed_point hf
  refine hout.trans (le_trans ?_ ((mean_in hd hq hb hc hp).trans_eq (hi.mean_eq b hp ho)))
  exact le_of_eq (lintegral_congr_ae ((cone_future d).mono fun _ hy => hi.exchange b hf hy))

theorem covering_bound : CoveringBound := by
  intro d hd
  constructor
  · intro r hr U hU hu
    exact transport_mean hd (.inr rfl) (Real.cosh_pos r) hU.shape (finite_sectors hd hr hU hu)
  intro U hU hu
  exact transport_mean hd (.inl rfl) zero_lt_one hU.shape (ideal_sectors hd hU hu)

#print axioms covering_bound

end Hyp
