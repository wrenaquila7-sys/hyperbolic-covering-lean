module

public import Hyperbolic.Permutation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The Lorentz square of the sum bounds the arithmetic mean of all
off-diagonal entries. Equality also locates the common centre. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp

variable {d : ℕ} {P : Simplex d} {q b : ℝ}

structure Shape (P : Simplex d) (q : ℝ) : Prop where
  future : ∀ i, 0 < time (P i)
  diag : ∀ i, gram P i i = q
  nonneg : 0 ≤ q
  pos : ∀ i j, i ≠ j → 0 < gram P i j

lemma FiniteVerts.shape (h : FiniteVerts P) : Shape P 1 :=
  ⟨fun i => (h i).1, fun i => (h i).2, zero_le_one,
    fun _ _ hij => zero_lt_one.trans (gram_gt_one h hij)⟩

lemma IdealVerts.shape (h : IdealVerts P) : Shape P 0 :=
  ⟨fun i => (h i).1, fun i => (h i).2, le_rfl, fun _ _ => gram_ideal_pos h⟩

lemma Shape.all (h : Shape P q) (i j) : 0 ≤ gram P i j := by
  by_cases e : i = j
  · subst j; rw [h.diag]; exact h.nonneg
  exact (h.pos _ _ e).le

lemma Shape.table (h : Shape P q) {c : ℝ} (hr : Regular P c) :
    gram P = model d q c := by
  funext i j
  by_cases e : i = j
  · subst j; simp [model,h.diag]
  exact (hr i j e).trans (ite_eq_right e).symm

lemma gram_total (P : Simplex d) :
    ∑ i, ∑ j, gram P i j = L (∑ i, P i) (∑ i, P i) := by
  rw [L_sum]
  simp_rw [L_sum_right,gram]

lemma sum_lower (hd : 2 ≤ d) (h : Shape P q) :
    (d+1:ℝ) * (q + d * edgeMean P) ≤ L (∑ i, P i) (∑ i, P i) := by
  obtain ⟨j,hj⟩ := exists_other hd (0 : Idx d)
  rw [← gram_total, perm_total h.diag hj, ← mean_gram P hj]
  have hm := gm_le (fun σ : Sym d => h.pos _ _ (σ.injective.ne hj))
  gcongr

lemma enclosure (hd : 2 ≤ d) (h : Shape P q) (hb : Common P b) :
    q + d * edgeMean P ≤ (d+1:ℝ) * b^2 := by
  obtain ⟨z,hz,hb⟩ := hb
  have hsum : L z (∑ i, P i) ≤ (d+1:ℝ)*b := by
    rw [L_sum_right]
    simpa [Idx] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hn : 0 ≤ L z (∑ i, P i) := by
    rw [L_sum_right]
    apply Finset.sum_nonneg
    intro i _
    exact (point_pair_pos hz (h.future i) (h.all i i)).le
  have hh := (sum_lower hd h).trans ((reverse_sq hz _).trans (pow_le_pow_left₀ hn hsum 2))
  apply le_of_mul_le_mul_left _ (show 0 < (d+1:ℝ) by positivity)
  exact hh.trans_eq (by ring)

lemma edge_finite (hd : 2 ≤ d) (h : FiniteVerts P) {r : ℝ} (hb : Common P (cosh r)) :
    edgeMean P ≤ edgeAt d r := by
  have hn : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he := enclosure hd h.shape hb
  unfold edgeAt
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hn.ne']
  nlinarith [congrArg (fun x : ℝ => (d+1:ℝ)*x) (cosh_sq_sub_sinh_sq r)]

lemma edge_ideal (hd : 2 ≤ d) (h : IdealVerts P) (hb : Common P 1) :
    edgeMean P ≤ idealEdge d := by
  have hn : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply (le_div_iff₀ hn).mpr
  simpa [mul_comm] using enclosure hd h.shape hb

lemma mean_gt_one (hd : 2 ≤ d) (h : FiniteVerts P) : 1 < edgeMean P := by
  obtain ⟨j,hj⟩ := exists_other hd (0 : Idx d)
  have hl (σ : Sym d) : 0 < log (gram P (σ 0) (σ j)) :=
    log_pos (gram_gt_one h (σ.injective.ne hj))
  have hav := av_strict (fun i => (hl i).le) ⟨1,hl 1⟩
  rw [av_const,mean_log hj] at hav
  exact (log_pos_iff (edgeMean_pos P).le).mp hav

end Hyp
