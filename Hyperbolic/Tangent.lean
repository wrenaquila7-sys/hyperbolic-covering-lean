module

public import Hyperbolic.LinkData

/-! Compactness provides a positive lower bound on the squared tangent
length when the coefficients other than i have sum one. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ} {P : Simplex d} {i : Idx d} {t : X d}

lemma rest_nonneg (ht : ∀ j, 0 ≤ t j) (i j) : 0 ≤ rest i t j := by
  unfold rest
  split
  · exact le_rfl
  · exact ht j

lemma total_eq (i : Idx d) (t : X d) : ∑ j, t j = t i + others i t := by
  rw [others_eq,Fin.sum_univ_succAbove _ i]

lemma rest_rest (i : Idx d) (t : X d) : rest i (rest i t) = rest i t := by
  funext j
  by_cases e : j = i <;> simp [rest,e]

lemma rest_smul (r : ℝ) (i : Idx d) (t : X d) : rest i (r • t) = r • rest i t := by
  funext j
  by_cases e : j = i <;> simp [rest,e]

lemma scatter_scale (M : Table d) (i : Idx d) (t : X d) (r : ℝ) :
    scatter M i (r • rest i t) = r^2 * scatter M i t := by
  rw [scatter, rest_smul,rest_rest,quad_scale,scatter]

lemma scatter_lt (h : FiniteVerts P) (ht : others i t = 1) :
    scatter (gram P) i t < 1 := by
  let w := combine P (rest i (rescale P i t))
  have hw : L (P i) w = 1 := (h.shape.rescale_pair _ _).trans ht
  have hn : w - P i ≠ 0 := by
    intro he
    have hc := congrArg (fun v => P.repr v i) (sub_eq_zero.mp he)
    simp [w,repr_combine,rest] at hc
  have hneg := tangent_neg (h i) (by rw [L_sub_right,hw,(h i).2,sub_self]) hn
  rw [L_sub,L_sub_right,L_sub_right,L_comm w (P i),hw,(h i).2] at hneg
  rw [← rescale_norm]
  change L w w < _
  linarith

def base (i : Idx d) := rect (d+1) (Icc 0 1) ∩ {x | others i x = 1}

lemma base_compact (i : Idx d) : IsCompact (base i) :=
  (rect_compact _ _ _).inter_right (isClosed_eq (others_cont i) continuous_const)

lemma base_mem (i : Idx d) (ht : ∀ j, 0 ≤ t j) (ho : 0 < others i t) :
    (others i t)⁻¹ • rest i t ∈ base i := by
  have hr := rest_nonneg ht i
  constructor
  · intro j _
    change (others i t)⁻¹ * rest i t j ∈ Icc (0:ℝ) 1
    refine ⟨mul_nonneg (inv_nonneg.mpr ho.le) (hr j),?_⟩
    rw [inv_mul_le_iff₀ ho, mul_one]
    exact Finset.single_le_sum (f := rest i t) (fun k _ => hr k) (Finset.mem_univ _)
  · change others i _ = 1
    rw [others,rest_smul,rest_rest]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ ho.ne'

lemma positive_gap (hd : 2 ≤ d) (h : FiniteVerts P) (i : Idx d) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : X d, (∀ j, 0 < t j) →
      c * (others i t)^2 ≤ (others i t)^2 - scatter (gram P) i t := by
  let t₀ : X d := fun _ => 1
  have h₀ : 0 < others i t₀ := others_pos hd i fun _ _ => zero_lt_one
  have hm := base_mem i (t := t₀) (fun _ => zero_le_one) h₀
  obtain ⟨x,hx,hmax⟩ := (base_compact i).exists_isMaxOn ⟨_,hm⟩
    (scatter_cont (gram P) i).continuousOn
  refine ⟨1 - scatter (gram P) i x, sub_pos.mpr (scatter_lt h hx.2),?_⟩
  intro t ht
  have ho := others_pos hd i (t := t) fun j _ => ht j
  have hle := hmax (base_mem i (fun j => (ht j).le) ho)
  change scatter _ _ _ ≤ _ at hle
  rw [scatter_scale,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ho)] at hle
  linarith

lemma finite_int (hd : 2 ≤ d) (h : FiniteVerts P) (i : Idx d) :
    Integrable (piece 1 (gram P) i) (μ (d+1)) := by
  obtain ⟨c,hc,hg⟩ := positive_gap hd h i
  let a := min (c/2) 1
  have ha : 0 < a := lt_min (half_pos hc) zero_lt_one
  have hi := (product_exp ha (d+1)).1.const_mul (exp (a - cost (gram P) i))
  apply hi.mono_nonneg (piece_cont _ _ _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
  filter_upwards [pos_ae (d+1)] with t ht
  have h1 : a*t i ≤ t i := mul_le_of_le_one_left (ht i).le (min_le_right _ _)
  have h2 := mul_le_mul_of_nonneg_right (show a ≤ c/2 from min_le_left _ _) (sq_nonneg (others i t))
  have h3 := mul_nonneg ha.le (sq_nonneg (others i t - 1/2))
  simp only [piece,bias,productExp,← exp_add,exp_le_exp,total_eq i t]
  linarith [hg t ht]

end Hyp
