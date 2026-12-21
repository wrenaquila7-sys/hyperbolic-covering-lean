module

public import Hyperbolic.LinkData

/-! The finite link. The component in the normal direction is translated
to the free coordinate; its mass is independent of the tangent part. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ} {P : Simplex d} {i : Idx d}

lemma combine_cont (P : Simplex d) : Continuous (combine P) := by
  rw [combine_eq]
  exact P.equivFun.symm.toLinearMap.continuous_of_finiteDimensional

lemma pair_cont (p : X d) : Continuous (L p) := by
  change Continuous (fun x => 2 * time p * time x - ∑ i, p i*x i)
  unfold time
  fun_prop

lemma diagonal_cont : Continuous (fun x : X d => L x x) := by
  unfold L time
  fun_prop

def along (P : Simplex d) (i : Idx d) (t : X d) := L (P i) (combine P t)

lemma along_cont (P : Simplex d) (i : Idx d) : Continuous (along P i) :=
  (pair_cont _).comp (combine_cont _)

def adjust (P : Simplex d) (i : Idx d) (t : X d) := -along P i t

lemma adjust_pair (h : FiniteVerts P) (t : X d) :
    L (P i) (combine P (slide i (adjust P i) t)) = t i := by
  rw [slide_combine,L_add_right,L_smul_right,(h i).2,adjust,along]
  ring

lemma adjust_tangent (h : FiniteVerts P) (t : X d) :
    (t i)^2 - L (combine P (slide i (adjust P i) t)) (combine P (slide i (adjust P i) t)) =
      (along P i (rest i t))^2 - quad (gram P) (rest i t) := by
  rw [slide_combine,quad_gram]
  simp only [L_add,L_add_right,L_smul,L_smul_right,(h i).2,
    L_comm (combine P (rest i t)) (P i),adjust,along]
  ring

lemma finite_domain (h : FiniteVerts P) (i : Idx d) (t : X d) :
    (combine P (slide i (adjust P i) t) ∈ {x ∈ link P i | 0 < L (P i) x} ↔
     t ∈ orth (d+1)) := by
  simp only [mem_ofPred_eq,slide_link,adjust_pair h,mem_orth]
  constructor
  · rintro ⟨ht,hi⟩ j
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    exact ht j hj
  · exact fun ht => ⟨fun j _ => ht j, ht i⟩

def angleRaw (P : Simplex d) (i : Idx d) (t : X d) :=
  exp (-t i - ((along P i (rest i t))^2 - quad (gram P) (rest i t))/2)

lemma angle_raw_cont (P : Simplex d) (i) : Continuous (angleRaw P i) := by
  have h1 : Continuous (fun t => along P i (rest i t)) := (along_cont P i).comp (rest_cont i)
  have h2 : Continuous (quad (gram P)) := by unfold quad; fun_prop
  have h3 : Continuous (fun t => quad (gram P) (rest i t)) := h2.comp (rest_cont i)
  unfold angleRaw
  fun_prop

lemma link_change (P : Simplex d) (i : Idx d) (g : X d → ℝ) (hg : Measurable g)
    (s : Set (X d)) (hs : MeasurableSet s) (f : X d → ℝ) (hf : Continuous f)
    (hpre : ∀ t, t i ≠ 0 → (combine P (slide i g t) ∈ s ↔ t ∈ orth (d+1)))
    (r : X d → ℝ) (hr : ∀ t, (∀ j, 0 < t j) → f (combine P (slide i g t)) = r t) :
    (∫ x in s, f x) = J P * ∫ t, r t ∂μ (d+1) := by
  have he := slide_integral (f := fun t => f (combine P t)) i hg
    (hs.preimage (combine_cont P).measurable) (hf.comp (combine_cont P)) hpre
  exact (basis_change P hs hf).trans (congrArg (J P * ·)
    (he.trans (integral_congr_ae ((pos_ae (d+1)).mono hr))))

lemma angle_rescaled (h : FiniteVerts P) (i : Idx d) :
    (∫ t, angleRaw P i t ∂μ (d+1)) = ∫ t, piece 1 (gram P) i t ∂μ (d+1) := by
  apply h.shape.change_link i (angle_raw_cont P i)
  intro t _
  rw [angleRaw,rescale_self,along,h.shape.rescale_pair,quad_gram,rescale_norm,bias]
  congr 1
  ring


lemma angle_formula (h : FiniteVerts P) (i : Idx d) :
    angle P i = J P * (∫ t, piece 1 (gram P) i t ∂μ (d+1)) / radial (d-1) := by
  let f := fun x : X d => exp (-L (P i) x - ((L (P i) x)^2 - L x x)/2)
  let s := {x ∈ link P i | 0 < L (P i) x}
  have hf : Continuous f := by unfold f L time; fun_prop
  have hs : MeasurableSet s := (link_meas P i).inter
    (measurableSet_lt (measurable_const (a := 0)) (pair_cont (P i)).measurable)
  have hg : Measurable (adjust P i) := (along_cont P i).neg.measurable
  have he := link_change P i (adjust P i) hg s hs f hf (fun t _ => finite_domain h i t)
    (angleRaw P i) (by
      intro t _
      simp only [f,adjust_pair h,adjust_tangent h,angleRaw])
  rw [angle_rescaled h i] at he
  exact congrArg (· / radial (d-1)) he

lemma finite_ratio (h : FiniteVerts P) :
    ratio P = (radial d / radial (d-1)) * (A 1 P / B P) := by
  simp_rw [ratio,angle_formula h,vol_formula,A,← Finset.sum_div,← Finset.mul_sum]
  have hj := J_pos P
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

end Hyp
