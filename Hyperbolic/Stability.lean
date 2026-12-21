module

public import Hyperbolic.Quantitative
public import Hyperbolic.Balance

/-! Integrate the local gain on the unique tile at the observation point. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {q b c : ℝ} {U : Simplex d} {ρ : Measure (Family d)}
  [IsProbabilityMeasure ρ] {o : X d}

lemma sample_lower {g f : Simplex d → ℝ≥0∞} {a t : ℝ≥0∞}
    (hd : 2 ≤ d) (hU : Shape U q) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (hi : Invariant ρ) (hc : ∀ᵐ p ∂ρ, Cover q b p) (ho : Point o)
    (h : ∀ P, Shape P q → Common P b → a + t * f P ≤ g P) :
    a + t * typical ρ o f ≤ typical ρ o g := by
  have hl {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
      (u : α → ℝ≥0∞) : a + t * (∫⁻ x, u x ∂μ) ≤ ∫⁻ x, a + t * u x ∂μ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
    exact add_le_add_right (lintegral_const_mul_le t u) a
  unfold typical
  refine (hl (μ := ρ) _).trans (lintegral_mono_ae ?_)
  filter_upwards [hc,no_wall hd hU hi ho] with p hp hx
  refine (hl (μ := markLaw) _).trans (lintegral_mono_ae ?_)
  filter_upwards [simple_ae p] with w hw
  obtain ⟨P,hP,_⟩ := hp.unique_tile hq hb hw ho hx
  rw [hP.sample_eq hw,hP.sample_eq hw]
  obtain ⟨I,hc⟩ := hP.1
  exact h P (hc.cols.shape hp hq) (hc.common hp hb)

theorem averaging (hd : 2 ≤ d) (hU : Shape U q) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (he : q + d*c = (d+1:ℝ)*b^2) (hbc : b^2 < c) (hg : GainBound q b c U) :
    Averaging d q b c U := by
  intro ρ hρ hi hc o ho
  refine ⟨?_,averaging_identity hd hU hq hb hi hc ho,?_,
    sample_lower hd hU hq hb hi hc ho (fun _ h h' => gain_lower hd h h' he hbc)⟩
  · filter_upwards [hc,no_wall hd hU hi ho] with p hp hx
    exact (simple_ae p).mono fun _ hw => hp.unique_tile hq hb hw ho hx
  simpa only [zero_add] using
    sample_lower (g := localDensity b) (f := gain c) (a := 0) (t := density b U) hd hU hq hb
      hi hc ho (fun P h h' => by rw [zero_add];exact hg P h h')

theorem stability : Stability := by
  intro d hd
  obtain ⟨i,hi⟩ := exists_other hd (0 : Idx d)
  constructor
  · intro r hr U hU hu
    have h : 1 < edgeAt d r := (gram_gt_one hU hi).trans_eq (hu _ _ hi)
    exact averaging hd hU.shape (.inr rfl) (cosh_pos r) (edgeAt_eq hd r)
      (reference_gap (d := d) h (edgeAt_eq hd r)) (finite_gain hd hr hU hu)
  intro U hU hu
  have h : 0 < idealEdge d := (gram_ideal_pos hU hi).trans_eq (hu _ _ hi)
  exact averaging hd hU.shape (.inl rfl) zero_lt_one (idealEdge_eq hd)
    (reference_gap (d := d) h (idealEdge_eq hd)) (ideal_gain hd hU hu)

#print axioms stability
end Hyp
