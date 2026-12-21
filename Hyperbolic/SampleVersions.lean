module

public import Hyperbolic.Stability

/-! Joint Borel versions of all simplex statistics in the averaging
identity. They agree pointwise for all injective mark sequences. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Function
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {g : Simplex d → ℝ≥0∞}

def BorelSample (g : Simplex d → ℝ≥0∞) :=
  ∃ F : (Family d × Marks) × X d → ℝ≥0∞, Measurable F ∧
    ∀ p w o, Injective w → sample g p w o = F ((p,w),o)

lemma borel_of_tuple (k : Tuple d → Family d → ℝ≥0∞) (hm : ∀ I, Measurable (k I))
    (he : ∀ I p P, Columns p I P → g P = k I p) : BorelSample g := by
  let F := fun z : (Family d × Marks) × X d => ∑' I : Tuple d,
    if chosen z.1.1 z.1.2 I ∧ z.2 ∈ rayAt z.1.1 I then k I z.1.1 else 0
  refine ⟨F,?_,fun p w o hw => ?_⟩
  · exact Measurable.tsum fun I => Measurable.ite
      ((chosen_meas measurable_fst.fst measurable_fst.snd I).inter
        (ray_meas measurable_fst.fst I measurable_snd))
      ((hm I).comp measurable_fst.fst) measurable_const
  unfold sample F
  split
  next h =>
    obtain ⟨⟨I,hc⟩,hr⟩ := h.choose_spec
    rw [tsum_eq_single I]
    · have ht : chosen p w I ∧ o ∈ rayAt p I := ⟨⟨_,hc⟩,by rwa [hc.cols.ray]⟩
      rw [ite_eq_left ht,he _ _ _ hc.cols]
    intro J hj
    apply ite_eq_right
    rintro ⟨⟨Q,hq⟩,hz⟩
    rw [hq.cols.ray] at hz
    exact hj (hq.disjoint hw hc hz hr)
  next h =>
    symm
    refine Eq.trans ?_ (show (∑' _ : Tuple d, (0:ℝ≥0∞)) = 0 from tsum_zero)
    apply tsum_congr
    intro I
    apply ite_eq_right
    rintro ⟨⟨Q,hq⟩,hz⟩
    rw [hq.cols.ray] at hz
    exact h ⟨Q,⟨I,hq⟩,hz⟩

lemma sector_mass_meas (b : ℝ) (I : Tuple d) (i) :
    Measurable fun p : Family d => coneMeasure d (sectorAt b p I i) := by
  have hm : Measurable (fun p : Family d =>
      ∫⁻ x, (sectorAt b p I i).indicator (fun _ => (1:ℝ≥0∞)) x ∂coneMeasure d) := by
    apply Measurable.lintegral_prod_right
    exact Measurable.ite (sectorAt_meas b measurable_fst I i measurable_snd)
      measurable_const measurable_const
  have he (p : Family d) :
      (∫⁻ x, (sectorAt b p I i).indicator (fun _ => (1:ℝ≥0∞)) x ∂coneMeasure d) =
      coneMeasure d (sectorAt b p I i) :=
    lintegral_indicator_one (sectorAt_meas b (u := fun _ : X d => p)
      measurable_const I i measurable_id)
  simp_rw [he] at hm
  exact hm

theorem borel_density (d : ℕ) (b : ℝ) : BorelSample (localDensity (d := d) b) := by
  apply borel_of_tuple (fun I p => (∑ i, coneMeasure d (sectorAt b p I i)) / coneMeasure d (rayAt p I))
  · exact fun I => (Finset.measurable_fun_sum _ fun i _ => sector_mass_meas b I i).div (mass_meas I)
  intro I p P hc
  simp only [localDensity,hc.ray,hc.sect]

lemma borel_edges (φ : ℝ → ℝ) (hφ : Measurable φ) (ψ : ℝ → ℝ≥0∞) (hψ : Measurable ψ) :
    BorelSample (d := d) (fun P => ψ ((∑ i, ∑ j, if i = j then 0 else φ (L (P i) (P j))) /
      ((d+1:ℝ)*d))) := by
  refine borel_of_tuple (fun I p => ψ ((∑ i, ∑ j, if i = j then 0 else φ (L (p (I i)) (p (I j)))) /
    ((d+1:ℝ)*d))) (fun I => ?_) (fun I p P hc => ?_)
  · apply hψ.comp
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i _
    apply Finset.measurable_fun_sum
    intro j _
    by_cases hi : i = j
    · simp [hi]
    simp only [ite_eq_right hi]
    have hm : Measurable (fun p : Family d => L (p (I i)) (p (I j))) := by
      unfold L time; fun_prop
    exact hφ.comp hm
  have he (i) : P i = p (I i) := hc i
  simp only [he]

theorem borel_gain (d : ℕ) (c : ℝ) : BorelSample (gain (d := d) c) :=
  borel_edges log Real.measurable_log
    (fun x => ENNReal.ofReal ((c / exp x)^(((d:ℝ)-1)/2))) (by fun_prop)

theorem borel_error (d : ℕ) (c : ℝ) : BorelSample (edgeError (d := d) c) :=
  borel_edges (fun x => (x / c - 1)^2) (by fun_prop) ENNReal.ofReal ENNReal.measurable_ofReal

theorem BorelSample.mean (h : BorelSample g) (o : X d) :
    Measurable (fun p => ∫⁻ w, sample g p w o ∂markLaw) := by
  obtain ⟨F,hF,he⟩ := h
  have hh (p) : (∫⁻ w, sample g p w o ∂markLaw) = ∫⁻ w, F ((p,w),o) ∂markLaw :=
    lintegral_congr_ae (marks_injective.mono fun w hw => he p w o hw)
  simp_rw [hh]
  apply Measurable.lintegral_prod_right
  exact hF.comp (measurable_id.prodMk measurable_const)

end Hyp
