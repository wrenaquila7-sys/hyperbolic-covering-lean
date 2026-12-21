module

public import Hyperbolic.Tangent

/-! Integrability of every vertex contribution, and strict positivity. -/

@[expose] public section

noncomputable section
open MeasureTheory Real
namespace Hyp

variable {d : ℕ} {P : Simplex d} {q : ℝ}

lemma ideal_tail (hd : 2 ≤ d) (i : Idx d) :
    Integrable (fun t => exp (bias 0 i t)) (μ (d+1)) := by
  have hc : Continuous (fun t => exp (bias 0 i t)) := by
    have := others_cont i
    unfold bias
    fun_prop
  apply integrable_of_tail hd (show (0:ℝ) < 1/2 by norm_num) hc (fun _ => (exp_pos _).le)
  intro t ht j
  have ho (k) := others_pos hd k (t := t) fun l _ => ht l
  have hn := mul_pos (ht i) (ho i)
  rw [exp_le_exp,bias]
  by_cases e : j = i
  · subst j
    nlinarith [sq_nonneg (others i t)]
  have htj : t j ≤ others i t := by
    have h := Finset.single_le_sum (f := rest i t)
      (fun l _ => rest_nonneg (fun k => (ht k).le) i l) (Finset.mem_univ j)
    rwa [show rest i t j = t j from ite_eq_right e] at h
  have hrest : others j t ≤ t i + others i t := by
    linarith [total_eq i t,total_eq j t,ht j]
  have h := mul_le_mul htj hrest (ho j).le (ho i).le
  linarith

lemma ideal_int (hd : 2 ≤ d) (P : Simplex d) (i : Idx d) :
    Integrable (piece 0 (gram P) i) (μ (d+1)) := by
  unfold piece
  simpa only [zero_div,mul_zero,add_zero,exp_sub] using
    (ideal_tail hd i).div_const (exp (cost (gram P) i))

def Valid (P : Simplex d) (q : ℝ) : Prop :=
  Shape P q ∧ ∀ i, Integrable (piece q (gram P) i) (μ (d+1))

lemma FiniteVerts.valid (hd : 2 ≤ d) (h : FiniteVerts P) : Valid P 1 :=
  ⟨h.shape, finite_int hd h⟩

lemma IdealVerts.valid (hd : 2 ≤ d) (h : IdealVerts P) : Valid P 0 :=
  ⟨h.shape, ideal_int hd P⟩

lemma Valid.A_pos (h : Valid P q) : 0 < A q P :=
  Finset.sum_pos (fun i _ => integral_exp_pos (h.2 i)) Finset.univ_nonempty

lemma A_eq_of_gram {U : Simplex d} (h : gram P = gram U) : A q P = A q U := by
  rw [A,A,h]

end Hyp
