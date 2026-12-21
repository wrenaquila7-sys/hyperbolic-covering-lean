module

public import Hyperbolic.Integrability
public import Hyperbolic.VolumeBound

/-! The projected Gram entries and the cost of rescaling a link. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp
variable {d : ℕ} {P U : Simplex d} {q c : ℝ} {i j k : Idx d}

lemma gm_lt_of_ne {α : Type*} [Fintype α] [Nonempty α] {x : α → ℝ}
    (hx : ∀ i, 0 < x i) (hne : ∃ i, x i ≠ gm x) : gm x < av x := by
  obtain ⟨i,hi⟩ := hne
  have hh : log (x i) ≠ av (fun j => log (x j)) := by
    intro he
    apply hi
    rw [gm,← he,exp_log (hx i)]
  simpa only [gm, exp_log (hx _)] using exp_av_lt (fun j => log (x j)) ⟨i,hh⟩

lemma denom_off (P : Simplex d) (h : j ≠ i) (σ : Sym d) :
    denom (relabel (gram P) σ) i j = gram P (σ i) (σ j) := ite_eq_right h

lemma mean_cost (P : Simplex d) (i : Idx d) :
    av (fun σ : Sym d => cost (relabel (gram P) σ) i) = d * log (edgeMean P) := by
  have hh (j) : av (fun σ : Sym d => log (denom (relabel (gram P) σ) i j)) =
      model d 0 (log (edgeMean P)) i j := by
    by_cases he : j = i
    · subst j; simp [denom,model]
    simp_rw [denom_off P he,mean_log (Ne.symm he),model,ite_eq_right (Ne.symm he)]
  simp_rw [cost,av_sum,hh,model_row,zero_add]

lemma regular_cost (hu : Regular U c) (i : Idx d) :
    cost (gram U) i = d * log c := by
  have he (j) : log (denom (gram U) i j) = model d 0 (log c) i j := by
    by_cases h : j = i
    · subst j; simp [denom,model]
    rw [denom,ite_eq_right h,gram,hu _ _ (Ne.symm h),model,ite_eq_right (Ne.symm h)]
  simp_rw [cost,he,model_row,zero_add]

lemma proj_entry (hj : j ≠ i) (hk : k ≠ i) (σ : Sym d) (P : Simplex d) :
    proj (relabel (gram P) σ) i j k =
      gram P (σ j) (σ k) / (gram P (σ i) (σ j) * gram P (σ i) (σ k)) := by
  rw [proj,denom_off _ hj,denom_off _ hk,relabel]

lemma proj_regular (h : Shape U q) (hu : Regular U c) (hj : j ≠ i) (hk : k ≠ i) :
    proj (gram U) i j k = model d q c j k / (c*c) := by
  rw [h.table hu,proj,denom,ite_eq_right hj,denom,ite_eq_right hk]
  rw [show model d q c i j = c from ite_eq_right hj.symm,show model d q c i k = c from ite_eq_right hk.symm]

lemma gm_proj (h : Shape P q) (hj : j ≠ i) (hk : k ≠ i) (hp : 0 < gram P j k) :
    gm (fun σ : Sym d => proj (relabel (gram P) σ) i j k) =
      model d q (edgeMean P) j k / (edgeMean P * edgeMean P) := by
  have hn (σ : Sym d) : 0 < gram P (σ j) (σ k) := by
    by_cases he : j = k
    · subst k; rw [h.diag]; rwa [h.diag] at hp
    exact h.pos _ _ (σ.injective.ne he)
  have h1 (σ : Sym d) := h.pos _ _ (σ.injective.ne hj.symm)
  have h2 (σ : Sym d) := h.pos _ _ (σ.injective.ne hk.symm)
  simp_rw [proj_entry hj hk]
  rw [gm_div hn (fun σ => mul_pos (h1 σ) (h2 σ)),gm_mul h1 h2,mean_gram P hj.symm,
    mean_gram P hk.symm]
  by_cases he : j = k
  · subst k
    rw [h.diag] at hp
    simp [h.diag,model,gm_const hp]
  rw [mean_gram P he,model,ite_eq_right he]

lemma proj_bound (h : Shape P q) (h' : Shape U q) (hu : Regular U c)
    (hc : edgeMean P ≤ c) (hj : j ≠ i) (hk : k ≠ i) :
    proj (gram U) i j k ≤ av (fun σ : Sym d => proj (relabel (gram P) σ) i j k) := by
  have hp := edgeMean_pos P
  have hc' := hp.trans_le hc
  rw [proj_regular h' hu hj hk]
  rcases (h.all j k).eq_or_lt with hz|hn
  · have he : j = k := by
      by_contra he
      exact (h.pos _ _ he).ne hz
    subst k
    rw [h.diag] at hz
    simp [model,proj_entry hj hj,h.diag,← hz]
  have hh : ∀ σ : Sym d, 0 < proj (relabel (gram P) σ) i j k := by
    intro σ
    rw [proj_entry hj hk]
    have hnum : 0 < gram P (σ j) (σ k) := by
      by_cases he : j = k
      · subst k; rw [h.diag]; rwa [h.diag] at hn
      exact h.pos _ _ (σ.injective.ne he)
    exact div_pos hnum (mul_pos (h.pos _ _ (σ.injective.ne hj.symm))
      (h.pos _ _ (σ.injective.ne hk.symm)))
  refine le_trans ?_ (gm_le hh)
  rw [gm_proj h hj hk hn]
  by_cases he : j = k
  · simp only [model,ite_eq_left he]
    exact div_le_div_of_nonneg_left h.nonneg (by positivity) (mul_self_le_mul_self hp.le hc)
  simp only [model,ite_eq_right he]
  field_simp
  exact hc

lemma proj_strict (h : Shape P 1) (h' : Shape U 1) (hu : Regular U (edgeMean P))
    (hn : ¬ Regular P (edgeMean P)) (hj : j ≠ i) :
    proj (gram U) i j j < av (fun σ : Sym d => proj (relabel (gram P) σ) i j j) := by
  have hjj : 0 < gram P j j := by rw [h.diag]; exact zero_lt_one
  rw [proj_regular h' hu hj hj, ← gm_proj h hj hj hjj]
  refine gm_lt_of_ne (fun σ => ?_) ?_
  · rw [proj_entry hj hj,h.diag]
    have hh := h.pos _ _ (σ.injective.ne hj.symm)
    positivity
  unfold Regular at hn
  push Not at hn
  obtain ⟨a,b,hab,hne⟩ := hn
  obtain ⟨σ,hi,hj'⟩ := perm_pair hj.symm hab
  refine ⟨σ,?_⟩
  rw [gm_proj h hj hj hjj,proj_entry hj hj,h.diag,hi,hj',model,ite_eq_left rfl]
  intro he
  have hp := h.pos _ _ hab
  have hc := edgeMean_pos P
  apply hne
  change gram P a b = _
  rw [one_div,one_div,inv_inj] at he
  nlinarith

end Hyp
