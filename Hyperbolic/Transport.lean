module

public import Hyperbolic.Quantile

/-! Multiplicative Prékopa–Leindler on a compact interval, with
arbitrarily many functions and equal weights. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real
namespace Hyp

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
lemma gm_curve {q : α → ℝ → ℝ} {v : α → ℝ} {u : ℝ}
    (hq : ∀ i, HasDerivAt (q i) (v i) u) (hp : ∀ i, 0 < q i u) :
    HasDerivAt (fun t => gm (fun i => q i t))
      (gm (fun i => q i u) * av (fun i => v i / q i u)) u := by
  unfold gm av
  apply HasDerivAt.exp
  apply HasDerivAt.div_const
  exact HasDerivAt.fun_sum fun i _ => (hq i).log (hp i).ne'

lemma speed_le {x m y : α → ℝ} {h : ℝ}
    (hx : ∀ i, 0 < x i) (hm : ∀ i, 0 < m i) (hy : ∀ i, 0 < y i)
    (hcmp : gm y ≤ h) :
    gm m ≤ h * (gm x * av (fun i => m i / y i / x i)) := by
  have hv := fun i => div_pos (div_pos (hm i) (hy i)) (hx i)
  have hv' := gm_le hv
  rw [gm_div (fun i => div_pos (hm i) (hy i)) hx, gm_div hm hy] at hv'
  have hh := (gm_pos y).trans_le hcmp
  calc
    gm m = gm y * (gm x * (gm m / gm y / gm x)) := by
      field_simp [(gm_pos y).ne', (gm_pos x).ne']
    _ ≤ h * (gm x * (gm m / gm y / gm x)) :=
      mul_le_mul_of_nonneg_right hcmp (by have := gm_pos x; have := gm_pos y
                                          have := gm_pos m; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv' (gm_pos x).le) hh.le

theorem transport_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : α → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) (hp : ∀ i x, 0 < f i x) (hg : Continuous g)
    (h : ∀ x : α → ℝ, (∀ i, x i ∈ Icc a b) → gm (fun i => f i (x i)) ≤ g (gm x)) :
    gm (fun i => ∫ t in Icc a b, f i t) ≤ ∫ t in Icc a b, g t := by
  choose q qc q0 q1 qm qd using fun i => quantile hab (hf i) (hp i)
  let m := fun i => ∫ t in Icc a b, f i t
  have hm (i) : 0 < m i := mass_pos hab (hf i) (hp i)
  let w := fun t => gm (fun i => q i t)
  have qp (u) (hu : u ∈ Icc (0:ℝ) 1) (i) : 0 < q i u := ha.trans_le (qm i hu).1
  have cw : ContinuousOn w (Icc 0 1) := by
    unfold w gm av
    apply Real.continuous_exp.comp_continuousOn
    apply ContinuousOn.div_const
    exact continuousOn_finsetSum _ fun i _ => (qc i).log (fun u hu => (qp u hu i).ne')
  let H := primitive a g ∘ w
  have hc : ContinuousOn H (Icc 0 1) :=
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous.comp_continuousOn cw
  have hs (u : ℝ) (hu : u ∈ interior (Icc (0:ℝ) 1)) :
      gm m ≤ deriv H u := by
    rw [interior_Icc] at hu
    have hpq := qp u (Ioo_subset_Icc_self hu)
    have hd := gm_curve (fun i => qd i u hu) hpq
    rw [show deriv H u = _ from ((primitive_deriv (a := a) hg (w u)).comp u hd).deriv]
    exact speed_le hpq hm (fun i => hp i (q i u)) (h _ fun i => qm i (Ioo_subset_Icc_self hu))
  have hd : DifferentiableOn ℝ H (interior (Icc 0 1)) :=
    fun u hu => (differentiableAt_of_deriv_ne_zero
      ((gm_pos m).trans_le (hs u hu)).ne').differentiableWithinAt
  have hh := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv hc hd hs
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : w 0 = a := by simp_rw [w, q0, gm_const ha]
  have h1 : w 1 = b := by simp_rw [w, q1, gm_const (ha.trans hab)]
  simp only [H, Function.comp_apply, h0, h1, primitive_end hab.le, sub_zero, mul_one,
    show primitive a g a = 0 from intervalIntegral.integral_same] at hh
  exact hh

end Hyp
