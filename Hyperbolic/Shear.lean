module

public import Hyperbolic.Jacobian
public import Mathlib.MeasureTheory.Group.Prod

/-! Translation in one coefficient by a measurable function of the
remaining coefficients preserves ambient volume. -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Real
namespace Hyp

variable {d : ℕ}

def slide (i : Idx d) (g : X d → ℝ) (t : X d) : X d :=
  fun j => if j = i then g (rest i t) + t i else t j

set_option backward.isDefEq.respectTransparency false in
lemma slide_preserving (i : Idx d) {g : X d → ℝ} (hg : Measurable g) :
    MeasurePreserving (slide i g) volume volume := by
  let e : X d ≃ᵐ ℝ × Vec d := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let a := fun v : Vec d => e.symm (0,v)
  have ha : Measurable a := e.symm.measurable.comp (measurable_const.prodMk measurable_id)
  have he (s : ℝ) (v : Vec d) : e.symm (s,v) i = s :=
    Fin.insertNth_apply_same (α := fun _ => ℝ) i s v
  have ho (s : ℝ) (v : Vec d) (j : Fin d) :
      e.symm (s,v) (i.succAbove j) = v j := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i s v j
  have hrest (t : X d) : a (e t).2 = rest i t := by
    apply funext
    rw [Fin.forall_iff_succAbove i]
    refine ⟨?_,fun j => ?_⟩
    · rw [show a (e t).2 = e.symm (0,(e t).2) from rfl, he, rest, ite_eq_left rfl]
    rw [show a (e t).2 = e.symm (0,(e t).2) from rfl, ho,rest,ite_eq_right (Fin.succAbove_ne i j)]
    rfl
  let S := fun p : Vec d × ℝ => (p.1, g (a p.1) + p.2)
  have hs : MeasurePreserving S (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun v y => g (a v) + y)
      ((hg.comp (ha.comp measurable_fst)).add measurable_snd)
      (Eventually.of_forall fun _ => map_add_left_eq_self volume _)
  have hm := hp.symm.comp (measurePreserving_swap.comp
    (hs.comp (measurePreserving_swap.comp hp)))
  have hfun : (e.symm ∘ Prod.swap ∘ S ∘ Prod.swap ∘ e) = slide i g := by
    funext t
    simp only [Function.comp_apply, S, Prod.swap, hrest]
    apply funext
    rw [Fin.forall_iff_succAbove i]
    refine ⟨?_,fun j => ?_⟩
    · rw [he,slide,ite_eq_left rfl]; rfl
    rw [ho,slide,ite_eq_right (Fin.succAbove_ne i j)]
    rfl
  rwa [hfun] at hm

lemma slide_integral (i : Idx d) {g : X d → ℝ} (hg : Measurable g)
    {s : Set (X d)} (hs : MeasurableSet s) {f : X d → ℝ} (hf : Continuous f)
    (hpre : ∀ t, t i ≠ 0 → (slide i g t ∈ s ↔ t ∈ orth (d+1))) :
    (∫ t in s, f t) = ∫ t, f (slide i g t) ∂μ (d+1) := by
  have hm := slide_preserving i hg
  have h := setIntegral_map (μ := volume) hs hf.aestronglyMeasurable hm.measurable.aemeasurable
  rw [hm.map_eq] at h
  rw [h]
  apply setIntegral_congr_set
  filter_upwards [Measure.ae_eval_ne (fun _ : Idx d => (volume : Measure ℝ)) i 0] with t ht
  exact hpre t ht

lemma slide_combine (P : Simplex d) (i : Idx d) (g : X d → ℝ) (t : X d) :
    combine P (slide i g t) = combine P (rest i t) + (g (rest i t) + t i) • P i := by
  have e (j) : slide i g t j • P j = rest i t j • P j +
      if j = i then (g (rest i t) + t i) • P i else 0 := by
    by_cases he : j = i <;> simp [slide,rest,he]
  simp [combine,e,Finset.sum_add_distrib]

lemma slide_link (P : Simplex d) (i : Idx d) (g : X d → ℝ) (t : X d) :
    combine P (slide i g t) ∈ link P i ↔ ∀ j, j ≠ i → 0 < t j := by
  simp only [link,mem_ofPred_eq,repr_combine]
  exact forall_congr' fun j => forall_congr' fun h => by rw [slide,ite_eq_right h]

end Hyp
