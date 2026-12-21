module

public import Hyperbolic.Equivariance
public import Hyperbolic.Marks

/-! The exchange identity on rays for the expected kernel. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function Real
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {b : ℝ} {ρ : Measure (Family d)} {x y : X d}

def averaged (b : ℝ) (x y : X d) (p : Family d) :=
  ∫⁻ w, flow b p w x y ∂markLaw

def expected (ρ : Measure (Family d)) (b : ℝ) (x y : X d) :=
  ∫⁻ p, averaged b x y p ∂ρ

lemma averaged_meas {α : Type*} [MeasurableSpace α] {u : α → Family d} {v t : α → X d}
    (b : ℝ) (hu : Measurable u) (hv : Measurable v) (ht : Measurable t) :
    Measurable fun z => averaged b (v z) (t z) (u z) := by
  apply Measurable.lintegral_prod_right
  exact flow_meas b (hu.comp measurable_fst) measurable_snd
    (hv.comp measurable_fst) (ht.comp measurable_fst)

lemma averaged_perm (b : ℝ) (x y : X d) (p : Family d) (σ : Equiv.Perm ℕ) :
    averaged b x y (p ∘ σ) = averaged b x y p := by
  have hm : Measurable fun w => flow b (p ∘ σ) w x y :=
    flow_meas b measurable_const measurable_id measurable_const measurable_const
  unfold averaged
  rw [← (permute_marks σ).lintegral_comp hm]
  simp only [flow_relabel]

lemma Invariant.symmetric (h : Invariant ρ) (b : ℝ) (hx : Point x) (hy : Point y) :
    expected ρ b x y = expected ρ b y x := by
  obtain ⟨e,he,hi,hxy⟩ := swap_points hx hy
  have hyx : e y = x := by rw [← hxy,hi x]
  have hh := h e he (averaged b (e x) (e y))
    (averaged_meas b measurable_id measurable_const measurable_const) (averaged_perm _ _ _)
  have ht (p : Family d) : averaged b (e x) (e y) (e ∘ p) = averaged b x y p := by
    simp only [averaged,he.flow_eq hi]
  simp only [ht] at hh
  rwa [hxy,hyx] at hh

lemma expected_scale (ρ : Measure (Family d)) (b : ℝ) (x y : X d) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    expected ρ b (s • x) (t • y) = expected ρ b x y := by
  simp only [expected,averaged,flow_scale _ _ _ _ _ hs ht]

lemma Invariant.exchange (h : Invariant ρ) (b : ℝ) (hx : Future x) (hy : Future y) :
    expected ρ b x y = expected ρ b y ((√(L x x))⁻¹ • x) := by
  have hs := inv_pos.mpr (sqrt_pos.mpr hx.2)
  have ht := inv_pos.mpr (sqrt_pos.mpr hy.2)
  refine (expected_scale ρ b x y hs ht).symm.trans
    ((h.symmetric b (normed_point hx) (normed_point hy)).trans ?_)
  simpa only [one_smul] using expected_scale ρ b y ((√(L x x))⁻¹ • x) ht zero_lt_one

lemma multiplicity_meas (b : ℝ) (x : X d) :
    Measurable fun p : Family d => multiplicity b p x := by
  apply Measurable.tsum
  intro j
  exact Measurable.ite (measurableSet_le
    ((pair_cont x).measurable.comp (measurable_pi_apply j)) measurable_const)
      measurable_const measurable_const

lemma Invariant.mean_eq (h : Invariant ρ) (b : ℝ) (hx : Point x) (hy : Point y) :
    (∫⁻ p, multiplicity b p x ∂ρ) = ∫⁻ p, multiplicity b p y ∂ρ := by
  obtain ⟨e,he,_,heq⟩ := swap_points hx hy
  let F := fun p : Family d => multiplicity b p y
  have hp (p) (σ : Equiv.Perm ℕ) : F (p ∘ σ) = F p :=
    σ.tsum_eq (fun j => if L y (p j) ≤ b then (1:ℝ≥0∞) else 0)
  have hF (p : Family d) : F (e ∘ p) = multiplicity b p x := by
    simp only [F,multiplicity,comp_apply,← heq,he.1]
  exact (lintegral_congr fun p => (hF p).symm).trans (h e he F (multiplicity_meas b y) hp)

lemma swap_expectation (ρ : Measure (Family d)) [SFinite ρ]
    (g : Family d → Marks → X d → ℝ≥0∞)
    (hm : Measurable (fun z : (Family d × Marks) × X d => g z.1.1 z.1.2 z.2)) :
    (∫⁻ p, ∫⁻ w, ∫⁻ y, g p w y ∂coneMeasure d ∂markLaw ∂ρ) =
      ∫⁻ y, ∫⁻ p, ∫⁻ w, g p w y ∂markLaw ∂ρ ∂coneMeasure d := by
  have hl : Measurable (fun z : Family d × Marks => ∫⁻ y, g z.1 z.2 y ∂coneMeasure d) :=
    hm.lintegral_prod_right'
  rw [← lintegral_prod _ hl.aemeasurable,
    lintegral_lintegral_swap (f := fun z : Family d × Marks => g z.1 z.2) hm.aemeasurable]
  refine lintegral_congr fun y => lintegral_prod _ ?_
  exact (hm.comp (measurable_id.prodMk measurable_const)).aemeasurable

end Hyp
