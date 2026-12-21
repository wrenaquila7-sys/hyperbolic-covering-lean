module

public import Hyperbolic.ExactCharges

/-! Equality of incoming and outgoing mass at a specified observation
point, including infinite expectations. -/

@[expose] public section

noncomputable section
open MeasureTheory Function Set Real
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {p : Family d} {o : X d} {ρ : Measure (Family d)}
  {U : Simplex d} {q b : ℝ}

def incomingAt (b : ℝ) (o : X d) (p : Family d) (w : Marks) :=
  ∫⁻ x, flow b p w x o ∂coneMeasure d

def outgoingAt (b : ℝ) (o : X d) (p : Family d) (w : Marks) :=
  ∫⁻ x, flow b p w o x ∂coneMeasure d

lemma incoming_meas (b : ℝ) (o : X d) : Measurable (uncurry (incomingAt b o)) :=
  (flow_meas b measurable_fst.fst measurable_fst.snd measurable_snd
    measurable_const).lintegral_prod_right'

lemma outgoing_meas (b : ℝ) (o : X d) : Measurable (uncurry (outgoingAt b o)) :=
  (flow_meas b measurable_fst.fst measurable_fst.snd measurable_const
    measurable_snd).lintegral_prod_right'

lemma reduced_eq (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (h : Cover q b p) (ho : Point o) (hx : OffWalls p o) :
    reduced b p o = ∫⁻ w, incomingAt b o p w ∂markLaw := by
  refine Eq.trans (show reduced b p o = ∫⁻ _ : Marks, reduced b p o ∂markLaw by simp) ?_
  exact lintegral_congr_ae ((simple_ae p).mono fun _ hw => (incoming_eq hd hq hb h hw ho hx).symm)

lemma reduced_le (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (h : Cover q b p) (ho : Point o) (hx : OffWalls p o) :
    reduced b p o ≤ multiplicity b p o := by
  obtain ⟨w,hw⟩ := (simple_ae p).exists
  rw [← incoming_eq hd hq hb h hw ho hx]
  exact incoming hd hq hb h hw ho

lemma sample_density (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (h : Cover q b p) (ho : Point o) (hx : OffWalls p o) :
    ∀ᵐ w ∂markLaw, sample (localDensity b) p w o = outgoingAt b o p w := by
  filter_upwards [simple_ae p] with w hw
  obtain ⟨P,hP,_⟩ := h.unique_tile hq hb hw ho hx
  rw [hP.sample_eq hw]
  obtain ⟨⟨I,hc⟩,hr⟩ := hP
  exact (cell_out_eq hw hc hr b).symm

lemma Invariant.balance [SFinite ρ] (hi : Invariant ρ) (b : ℝ) (ho : Point o) :
    (∫⁻ p, ∫⁻ w, incomingAt b o p w ∂markLaw ∂ρ) =
      ∫⁻ p, ∫⁻ w, outgoingAt b o p w ∂markLaw ∂ρ := by
  unfold incomingAt outgoingAt
  rw [swap_expectation ρ (fun p w x => flow b p w x o)
        (flow_meas b measurable_fst.fst measurable_fst.snd measurable_snd measurable_const),
      swap_expectation ρ (fun p w x => flow b p w o x)
        (flow_meas b measurable_fst.fst measurable_fst.snd measurable_const measurable_snd)]
  apply lintegral_congr_ae
  filter_upwards [cone_future d] with x hx
  have hf : Future o := ⟨ho.1,zero_lt_one.trans_eq ho.2.symm⟩
  have he := (hi.exchange b hf hx).symm
  rw [ho.2,sqrt_one,inv_one,one_smul] at he
  exact he

variable [IsProbabilityMeasure ρ]

theorem averaging_identity (hd : 2 ≤ d) (hU : Shape U q) (hq : q = 0 ∨ q = 1)
    (hb : 0 < b) (hi : Invariant ρ) (hc : ∀ᵐ p ∂ρ, Cover q b p) (ho : Point o) :
    (∫⁻ p, multiplicity b p o ∂ρ) = deletedMean ρ b o + typical ρ o (localDensity b) := by
  have hw := no_wall hd hU hi ho
  have he : (fun p => reduced b p o) =ᵐ[ρ] (fun p => ∫⁻ w, incomingAt b o p w ∂markLaw) := by
    filter_upwards [hc,hw] with p hp hx
    exact reduced_eq hd hq hb hp ho hx
  have hm : AEMeasurable (fun p => reduced b p o) ρ :=
    (incoming_meas b o).lintegral_prod_right'.aemeasurable.congr he.symm
  have hdif : (fun p => multiplicity b p o) =ᵐ[ρ]
      fun p => (multiplicity b p o - reduced b p o) + reduced b p o := by
    filter_upwards [hc,hw] with p hp hx
    exact (tsub_add_cancel_of_le (reduced_le hd hq hb hp ho hx)).symm
  rw [lintegral_congr_ae hdif,lintegral_add_right' _ hm,lintegral_congr_ae he,hi.balance b ho]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hc,hw] with p hp hx
  exact (lintegral_congr_ae (sample_density hq hb hp ho hx)).symm

#print axioms averaging_identity
end Hyp
