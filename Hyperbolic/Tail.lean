module

public import Hyperbolic.Orthant
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Integrability with a vanishing Gram diagonal. Away from a bounded
box, integrate every variable except one large coordinate t first. The
remaining bound is a constant times t^(-d), integrable for d ≥ 2. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Filter
namespace Hyp

variable {d : ℕ} {c : ℝ}

lemma radial_pos (k : ℕ) : 0 < radial k := by
  let f := fun t : ℝ => t^k * exp (-(t^2)/2)
  have hi : IntegrableOn f (Ioi 0) := by
    have hs : (-1:ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have e (t : ℝ) : -(t^2)/2 = -(1/2:ℝ)*t^2 := by ring
    simp_rw [f,e]
    simpa only [Real.rpow_natCast] using
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) hs
  have hh : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), 0 < f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_pos (pow_pos ht _) (exp_pos _)
  have : NeZero (volume (Ioi (0:ℝ))) := ⟨by simp⟩
  simpa only [radial,f,integral_zero,Pi.zero_apply] using
    (strict_integral (f := fun _ => 0) (integrable_zero _ _ _) hi hh)

def productExp (d : ℕ) (c : ℝ) (x : Vec d) := exp (-(c * ∑ j, x j))

lemma product_exp (hc : 0 < c) (d : ℕ) :
    Integrable (productExp d c) (μ d) ∧
    (∫ x, productExp d c x ∂μ d) = (c⁻¹)^d := by
  let f : ℝ → ℝ := fun x => exp (-(c*x))
  have hi : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff (fun t => exp (-t)) 0 hc).mpr
    exact integrableOn_exp_neg_Ioi _
  have he : (∫ x in Ioi 0, f x) = c⁻¹ := by
    simpa only [mul_zero,integral_exp_neg_Ioi_zero, smul_eq_mul,mul_one] using
      integral_comp_mul_left_Ioi (fun t => exp (-t)) 0 hc
  have hp : productExp d c = fun x => ∏ j, f (x j) := by
    funext x
    rw [productExp,Finset.mul_sum,← Finset.sum_neg_distrib,Real.exp_sum]
  rw [hp,mu_prod]
  constructor
  · exact Integrable.fintype_prod (f := fun _ => f) fun _ => hi
  · rw [integral_fintype_prod_eq_pow,he,Fintype.card_fin]

lemma tail_prod (hd : 2 ≤ d) (hc : 0 < c) :
    Integrable (fun p : ℝ × Vec d => productExp d (c*p.1) p.2)
      ((volume.restrict (Ioi 1)).prod (μ d)) := by
  have hd' : -(d:ℝ) < -1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ht := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))
  have hc' : ∀ᵐ t ∂(volume.restrict (Ioi (1:ℝ))), 0 < c*t :=
    ht.mono fun t h => mul_pos hc (zero_lt_one.trans h)
  have hcont : Continuous (fun p : ℝ × Vec d => productExp d (c*p.1) p.2) := by
    unfold productExp
    fun_prop
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨hc'.mono (fun _ h => (product_exp h d).1),?_⟩
  refine ((integrableOn_Ioi_rpow_of_lt hd' zero_lt_one).const_mul ((c⁻¹)^d)).congr ?_
  filter_upwards [ht,hc'] with t ht' h
  have ht0 := zero_lt_one.trans (mem_Ioi.mp ht')
  have hn (x : Vec d) : ‖productExp d (c*t) x‖ = productExp d (c*t) x :=
    Real.norm_of_nonneg (exp_pos _).le
  simp only [hn, (product_exp h d).2, Real.rpow_neg ht0.le, Real.rpow_natCast,
    mul_inv, mul_pow,inv_pow]

def tailSet (i : Idx d) : Set (X d) :=
  univ.pi (fun j => Ioi (if j = i then 1 else 0))

def rest (i : Idx d) (t : X d) (j : Idx d) : ℝ := if j = i then 0 else t j
def others (i : Idx d) (t : X d) := ∑ j, rest i t j

lemma others_eq (i : Idx d) (t : X d) : others i t = ∑ j, t (i.succAbove j) := by
  rw [others, Fin.sum_univ_succAbove _ i]
  simp [rest,Fin.succAbove_ne]

set_option backward.isDefEq.respectTransparency false in
lemma tail_int (hd : 2 ≤ d) (hc : 0 < c) (i : Idx d) :
    IntegrableOn (fun x => exp (-(c*x i * others i x))) (tailSet i) := by
  let v := fun j : Idx d => (volume : Measure ℝ).restrict (Ioi (if j = i then 1 else 0))
  have he : volume.restrict (tailSet i) = Measure.pi v :=
    Measure.restrict_pi_pi (fun _ => volume) _
  rw [IntegrableOn,he,
    ← ((measurePreserving_piFinSuccAbove v i).symm).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
  have vi : v i = volume.restrict (Ioi 1) := by simp [v]
  have vo : Measure.pi (fun j => v (i.succAbove j)) = μ d := by
    simp [v,mu_prod,Fin.succAbove_ne]
  rw [vi,vo]
  simp only [Function.comp_def,others_eq, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact tail_prod hd hc

theorem integrable_of_tail (hd : 2 ≤ d) (hc : 0 < c)
    {f : X d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, (∀ i, 0 < x i) → ∀ i, f x ≤ exp (-(c*x i * others i x))) :
    Integrable f (μ (d+1)) := by
  have hi (i : Idx d) : IntegrableOn f (tailSet i) := by
    have hm : MeasurableSet (tailSet i) :=
      MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioi
    apply (tail_int hd hc i).mono_nonneg hf.aestronglyMeasurable (Eventually.of_forall hn)
    filter_upwards [ae_restrict_mem hm] with x hx
    apply hb x _ i
    intro j
    exact lt_of_le_of_lt (show (0:ℝ) ≤ if j = i then 1 else 0 by split <;> norm_num) (hx j trivial)
  have h := (hf.continuousOn.integrableOn_compact (μ := volume)
    (rect_compact (d+1) 0 1)).union (integrableOn_finite_iUnion.mpr hi)
  apply h.mono_set
  intro x hx
  have hx' := mem_orth.mp hx
  by_cases h1 : ∃ i, 1 < x i
  · obtain ⟨i,hi⟩ := h1
    right
    refine mem_iUnion.mpr ⟨i,fun j _ => ?_⟩
    by_cases hj : j = i
    · subst j; simpa using hi
    simpa [hj] using hx' j
  · push Not at h1
    exact Or.inl fun j _ => ⟨(hx' j).le,h1 j⟩

end Hyp
