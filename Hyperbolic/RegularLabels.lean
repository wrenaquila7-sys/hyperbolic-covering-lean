module

public import Hyperbolic.CompleteLabels
public import Hyperbolic.EqualityStatement

/-! If every label is used, then distinct labels give distinct retained
columns and the deletion term vanishes. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Function
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {c : ℝ} {p : Family d} {w : Marks}

lemma AllRegular.injective (h : AllRegular p w c) : Injective p := by
  intro j k hj
  obtain ⟨I,P,hI,i,rfl⟩ := h.2 j
  obtain ⟨J,Q,hJ,l,rfl⟩ := h.2 k
  exact hI.same_index hJ (i := i) (j := l) (by rw [hI.cols,hJ.cols,hj])

lemma AllRegular.kept (h : AllRegular p w c) (j) : Retained p (p j) := by
  obtain ⟨I,P,hI,i,rfl⟩ := h.2 j
  rw [← hI.cols i]
  exact hI.retained i

lemma AllRegular.reduced (h : AllRegular p w c) (b : ℝ) (o : X d) :
    multiplicity b p o = reduced b p o := by
  let S := present b p o
  let T := {v | Retained p v ∧ L o v ≤ b}
  let f : S → T := fun j => ⟨p j.val,h.kept _,j.property⟩
  have hi : Injective f := fun _ _ e => Subtype.ext (h.injective (congrArg Subtype.val e))
  have hs : Surjective f := by
    rintro ⟨v,⟨⟨j,rfl⟩,_⟩,hv⟩
    exact ⟨⟨j,hv⟩,rfl⟩
  rw [present_count]
  exact (Equiv.ofBijective f ⟨hi,hs⟩).tsum_eq (fun _ => (1:ℝ≥0∞))

lemma no_deletion {ρ : Measure (Family d)} (h : ∀ᵐ p ∂ρ, ∀ᵐ w ∂markLaw, AllRegular p w c)
    (b : ℝ) (o : X d) : deletedMean ρ b o = 0 := by
  refine Eq.trans ?_ (show (∫⁻ _ : Family d, (0:ℝ≥0∞) ∂ρ) = 0 by simp)
  apply lintegral_congr_ae
  filter_upwards [h] with p hp
  obtain ⟨w,hw⟩ := hp.exists
  rw [hw.reduced,tsub_self]

end Hyp
