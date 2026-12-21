module

public import Hyperbolic.AngleFormula

/-! At a lightlike column the Lorentz square depends affinely on its
coefficient. Its new lower endpoint comes from the horoball, not a facet. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ} {P : Simplex d} {i : Idx d}

def endpoint (P : Simplex d) (i : Idx d) (t : X d) :=
  ((along P i t)^2 - L (combine P t) (combine P t)) / (2 * along P i t)

lemma endpoint_meas (P : Simplex d) (i : Idx d) : Measurable (endpoint P i) :=
  (((along_cont P i).pow 2).sub (diagonal_cont.comp (combine_cont P))).measurable.div
    (continuous_const.mul (along_cont P i)).measurable

lemma shift_pair (h : IdealVerts P) (t : X d) :
    L (P i) (combine P (slide i (endpoint P i) t)) = along P i (rest i t) := by
  rw [slide_combine,L_add_right,L_smul_right,(h i).2,mul_zero,add_zero,along]

lemma shift_sq (h : IdealVerts P) (t : X d) (ht : 0 < along P i (rest i t)) :
    L (combine P (slide i (endpoint P i) t)) (combine P (slide i (endpoint P i) t)) =
    (along P i (rest i t))^2 + 2 * along P i (rest i t) * t i := by
  rw [slide_combine]
  simp only [L_add,L_add_right,L_smul,L_smul_right,(h i).2,
    L_comm (combine P (rest i t)) (P i),endpoint,← show along P i (rest i t) =
      L (P i) (combine P (rest i t)) from rfl]
  field_simp
  ring

lemma along_pos (hd : 2 ≤ d) (h : IdealVerts P) (i : Idx d) {t : X d}
    (ht : ∀ j, j ≠ i → 0 < t j) : 0 < along P i (rest i t) := by
  rw [along,combine,L_sum_right]
  obtain ⟨j,hj⟩ := exists_other hd i
  have hn (k) (hk : k ≠ i) : 0 < L (P i) (rest i t k • P k) := by
    rw [L_smul_right,rest,ite_eq_right hk]
    exact mul_pos (ht k hk) (gram_ideal_pos h hk.symm)
  refine Finset.sum_pos' ?_ ⟨j,Finset.mem_univ _,hn j hj.symm⟩
  intro k _
  by_cases he : k = i
  · rw [L_smul_right,rest,ite_eq_left he,zero_mul]
  exact (hn k he).le

lemma ideal_domain (hd : 2 ≤ d) (h : IdealVerts P) (i : Idx d) (t : X d) (hi : t i ≠ 0) :
    (combine P (slide i (endpoint P i) t) ∈
      {x ∈ link P i | 0 < L (P i) x ∧ (L (P i) x)^2 ≤ L x x} ↔ t ∈ orth (d+1)) := by
  simp only [mem_ofPred_eq,slide_link,shift_pair h,mem_orth]
  constructor
  · rintro ⟨ht,hp,hl⟩ j
    by_cases hj : j = i
    · subst j
      rw [shift_sq h t hp,le_add_iff_nonneg_right] at hl
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hl (by positivity)) hi.symm
    exact ht j hj
  · intro ht
    have hp := along_pos hd h i (t := t) fun j _ => ht j
    refine ⟨fun j _ => ht j,hp,?_⟩
    rw [shift_sq h t hp,le_add_iff_nonneg_right]
    exact mul_nonneg (by positivity) (ht i).le

def horoRaw (P : Simplex d) (i : Idx d) (t : X d) :=
  exp (-((along P i (rest i t))^2 + 2 * along P i (rest i t) * t i) / 2)

lemma horo_rescaled (h : IdealVerts P) (i : Idx d) :
    (∫ t, horoRaw P i t ∂μ (d+1)) = ∫ t, piece 0 (gram P) i t ∂μ (d+1) := by
  have hc : Continuous (horoRaw P i) := by
    have h1 : Continuous (fun t => along P i (rest i t)) := (along_cont P i).comp (rest_cont i)
    unfold horoRaw
    fun_prop
  apply h.shape.change_link i hc
  intro t _
  rw [horoRaw,rescale_self,along,h.shape.rescale_pair,bias]
  congr 1
  ring

lemma horo_formula (hd : 2 ≤ d) (h : IdealVerts P) (i : Idx d) :
    horoSector P i = J P * (∫ t, piece 0 (gram P) i t ∂μ (d+1)) / radial d := by
  let f := fun x : X d => exp (-L x x / 2)
  let s := {x ∈ link P i | 0 < L (P i) x ∧ (L (P i) x)^2 ≤ L x x}
  have hf : Continuous f := by unfold f L time; fun_prop
  have hs : MeasurableSet s := (link_meas P i).inter
    ((measurableSet_lt (measurable_const (a := 0)) (pair_cont (P i)).measurable).inter
      (measurableSet_le ((pair_cont (P i)).pow 2).measurable diagonal_cont.measurable))
  have he := link_change P i (endpoint P i) (endpoint_meas P i) s hs f hf
    (ideal_domain hd h i) (horoRaw P i) (by
      intro t ht
      have hp := along_pos hd h i (t := t) fun j _ => ht j
      simp only [f,shift_sq h t hp,horoRaw])
  rw [horo_rescaled h i] at he
  exact congrArg (· / radial d) he

lemma ideal_ratio (hd : 2 ≤ d) (h : IdealVerts P) : horoRatio P = A 0 P / B P := by
  simp_rw [horoRatio,horo_formula hd h,vol_formula,A,← Finset.sum_div,← Finset.mul_sum]
  have hj := J_pos P
  have hr := radial_pos d
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

end Hyp
