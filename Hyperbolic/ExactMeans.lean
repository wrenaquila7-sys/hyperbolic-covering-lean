module

public import Hyperbolic.SectorEquality
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! At equality the incoming and outgoing estimates are tight almost
surely at the observation point. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Function
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {P U : Simplex d} {q b : ℝ} {o : X d} {ρ : Measure (Family d)}
  [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
lemma nested_match {f g : Family d → Marks → ℝ≥0∞}
    (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g))
    (h : ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, f p w ≤ g p w)
    (hfin : (∫⁻ p, ∫⁻ w, f p w ∂markLaw ∂ρ) ≠ ∞)
    (he : (∫⁻ p, ∫⁻ w, g p w ∂markLaw ∂ρ) ≤ ∫⁻ p, ∫⁻ w, f p w ∂markLaw ∂ρ) :
    ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, f p w = g p w := by
  have hh : uncurry f ≤ᵐ[ρ.prod markLaw] uncurry g :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le hf hg)).mpr h
  have hhf : (∫⁻ x, uncurry f x ∂ρ.prod markLaw) = ∫⁻ p, ∫⁻ w, f p w ∂markLaw ∂ρ :=
    lintegral_prod _ hf.aemeasurable
  have hhg : (∫⁻ x, uncurry g x ∂ρ.prod markLaw) = ∫⁻ p, ∫⁻ w, g p w ∂markLaw ∂ρ :=
    lintegral_prod _ hg.aemeasurable
  rw [← hhf] at hfin he
  rw [← hhg] at he
  have ha := ae_eq_of_ae_le_of_lintegral_le hh hfin hg.aemeasurable he
  exact Measure.ae_ae_of_ae_prod (p := fun z => f z.1 z.2 = g z.1 z.2) ha

def Tight (U : Simplex d) (b : ℝ) (o : X d) (p : Family d) (w : Marks) :=
  outgoingAt b o p w = density b U ∧ incomingAt b o p w = multiplicity b p o

lemma mean_tight (hd : 2 ≤ d) (hU : Shape U q) (hq : q = 0 ∨ q = 1)
    (hb : 0 < b) (hu : SimplexInequality q b U) (hi : Invariant ρ)
    (hc : ∀ᵐ p ∂ρ, Cover q b p) (ho : Point o)
    (he : (∫⁻ p, multiplicity b p o ∂ρ) = density b U) :
    ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, Tight U b o p w := by
  have hf := density_finite hd hU b
  have ho' : ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, density b U ≤ outgoingAt b o p w := by
    filter_upwards [hc,no_wall hd hU hi ho] with p hp hx
    filter_upwards [simple_ae p] with w hw
    obtain ⟨P,⟨⟨I,hc'⟩,hr⟩,_⟩ := hp.unique_tile hq hb hw ho hx
    exact (hu P (hc'.cols.shape hp hq) (hc'.common hp hb)).trans (cell_out hc' hr _)
  have hi' : ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, incomingAt b o p w ≤ multiplicity b p o := by
    filter_upwards [hc] with p hp
    exact (simple_ae p).mono fun w hw => incoming hd hq hb hp hw ho
  have hh : (∫⁻ p, ∫⁻ w, incomingAt b o p w ∂markLaw ∂ρ) = density b U := by
    refine le_antisymm ((lintegral_mono_ae ?_).trans_eq he) ?_
    · filter_upwards [hi'] with p hp
      exact (lintegral_mono_ae hp).trans_eq (by simp)
    rw [hi.balance b ho]
    refine (show density b U = ∫⁻ _ : Family d, density b U ∂ρ by simp).trans_le
      (lintegral_mono_ae ?_)
    filter_upwards [ho'] with p hp
    exact (show density b U = ∫⁻ _ : Marks, density b U ∂markLaw by simp).trans_le
      (lintegral_mono_ae hp)
  have ha := nested_match (f := fun _ _ => density b U) measurable_const (outgoing_meas b o)
    ho' (by simpa using hf) (by rw [← hi.balance b ho,hh];simp)
  have hb' := nested_match (g := fun p _ => multiplicity b p o) (incoming_meas b o)
    ((multiplicity_meas b o).comp measurable_fst) hi' (hh.trans_ne hf) (by simp [he,hh])
  filter_upwards [ha,hb'] with p h1 h2
  filter_upwards [h1,h2] with w h3 h4
  exact ⟨h3.symm,h4⟩

end Hyp
