module

public import Hyperbolic.Lorentz
public import Mathlib.GroupTheory.Perm.Fin

/-! Averaging over the full symmetric group. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp

abbrev Sym (d : ℕ) := Equiv.Perm (Idx d)
abbrev Table (d : ℕ) := Idx d → Idx d → ℝ
variable {d : ℕ} {P : Simplex d} {i j : Idx d}

def model (d : ℕ) (q c : ℝ) : Table d := fun i j => if i = j then q else c

lemma model_row (q c : ℝ) (i : Idx d) : ∑ j, model d q c i j = q + d*c := by
  have e (j : Idx d) : model d q c i j = c + (if i = j then q-c else 0) := by
    by_cases he : i = j <;> simp [model,he]
  simp_rw [e, Finset.sum_add_distrib]
  simp [Idx]
  ring

lemma model_total (d : ℕ) (q c : ℝ) :
    ∑ i, ∑ j, model d q c i j = (d+1:ℝ) * (q + d*c) := by
  simp [model_row,Idx]
  ring

lemma perm_pair {k l : Idx d} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Sym d, σ i = k ∧ σ j = l := by
  let τ := Equiv.swap i k
  have ht : τ i = k := Equiv.swap_apply_left _ _
  have hn : k ≠ τ j := by rw [← ht]; exact τ.injective.ne hij
  refine ⟨τ.trans (Equiv.swap (τ j) l), ?_, ?_⟩
  · change Equiv.swap (τ j) l (τ i) = k
    rw [ht,Equiv.swap_apply_of_ne_of_ne hn hkl]
  · exact Equiv.swap_apply_left _ _

lemma perm_table (M : Table d) (σ : Sym d) :
    (∑ i, ∑ j, M (σ i) (σ j)) = ∑ i, ∑ j, M i j := by
  have h (i) : ∑ j, M (σ i) (σ j) = ∑ j, M (σ i) j := Equiv.sum_comp σ _
  simp_rw [h]
  exact Equiv.sum_comp σ (fun i => ∑ j, M i j)

lemma perm_total {M : Table d} {q : ℝ} (hdiag : ∀ i, M i i = q) (hij : i ≠ j) :
    ∑ k, ∑ l, M k l = (d+1:ℝ) * (q + d * av (fun σ : Sym d => M (σ i) (σ j))) := by
  let r := av (fun σ : Sym d => M (σ i) (σ j))
  have h (k l : Idx d) :
      av (fun σ : Sym d => M (σ k) (σ l)) = model d q r k l := by
    by_cases hkl : k = l
    · subst l
      simp [model,hdiag]
    obtain ⟨τ,hi,hj⟩ := perm_pair hij hkl
    rw [model, ite_eq_right hkl]
    have he := Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Sym d => M (σ i) (σ j))
    simpa only [Equiv.Perm.mul_apply,hi,hj,av,r,Equiv.coe_mulRight] using
      congrArg (fun v : ℝ => v / Fintype.card (Sym d)) he
  rw [← model_total]
  calc
    ∑ k, ∑ l, M k l = av (fun σ : Sym d => ∑ k, ∑ l, M (σ k) (σ l)) := by
      simp_rw [perm_table, av_const]
    _ = _ := by
      simp_rw [av_sum,h]
      simp [model,hij]

def logs (P : Simplex d) : Table d := fun i j => if i = j then 0 else log (gram P i j)

lemma edgeMean_pos (P : Simplex d) : 0 < edgeMean P := exp_pos _

lemma mean_log (hij : i ≠ j) :
    av (fun σ : Sym d => log (gram P (σ i) (σ j))) = log (edgeMean P) := by
  have hd : 0 < (d:ℝ) := by
    have : d ≠ 0 := by
      intro he
      subst d
      exact hij (Fin.ext (by omega))
    exact_mod_cast Nat.pos_of_ne_zero this
  have e (σ : Sym d) : logs P (σ i) (σ j) = log (gram P (σ i) (σ j)) :=
    ite_eq_right (σ.injective.ne hij)
  rw [edgeMean,log_exp]
  change _ = (∑ k, ∑ l, logs P k l) / ((d+1:ℝ)*d)
  rw [perm_total (M := logs P) (q := 0) (fun k => ite_eq_left rfl) hij]
  simp_rw [e, zero_add]
  field_simp

lemma mean_gram (P : Simplex d) (hij : i ≠ j) :
    gm (fun σ : Sym d => gram P (σ i) (σ j)) = edgeMean P := by
  rw [gm,mean_log hij, exp_log (edgeMean_pos P)]

lemma mean_of_regular (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (h : Regular P c) :
    edgeMean P = c := by
  let i : Idx d := ⟨0, by omega⟩
  let j : Idx d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have he (σ : Sym d) : gram P (σ i) (σ j) = c := h _ _ (σ.injective.ne hij)
  rw [← mean_gram P hij]
  simp_rw [he,gm_const hc]

lemma exists_other (hd : 2 ≤ d) (i : Idx d) : ∃ j : Idx d, i ≠ j := by
  by_cases h : i = 0
  · refine ⟨⟨1,by omega⟩,?_⟩
    subst i
    simp
  exact ⟨0,h⟩

end Hyp
