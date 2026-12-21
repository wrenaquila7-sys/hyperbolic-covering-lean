module

public import Hyperbolic.LocalFiniteness

/-! Every retained vertex is exposed by a linear functional. For
ideal vertices the coefficient in its own lightlike direction can be
made large, while the value at that vertex stays fixed. -/

@[expose] public section

noncomputable section
open Set Real Module
namespace Hyp

variable {d : ℕ} {p : Family d} {q b : ℝ} {u v z : X d}
  {w : Marks} {P : Simplex d} {I : Tuple d}

def Exposes (p : Family d) (v z : X d) :=
  z ∈ exterior p ∧ L z v = 1 ∧ ∀ j, L z (p j) = 1 → p j = v

lemma point_minimal (hv : Point v) (hu : Point u) :
    1 ≤ L v u ∧ (L v u = 1 → u = v) := by
  have hp := point_pair_pos hv hu.1 (by rw [hu.2]; norm_num)
  have hl := reverse_sq hv u
  rw [hu.2] at hl
  refine ⟨by nlinarith,fun he => ?_⟩
  by_contra hn
  have hn' := tangent_neg hv (x := u-v) (by rw [L_sub_right,he,hv.2,sub_self])
    (sub_ne_zero.mpr hn)
  rw [L_sub,L_sub_right,L_sub_right,L_comm u v,he,hv.2,hu.2] at hn'
  linarith

lemma causal_alternative (hv : 0 < time v) (hv' : 0 ≤ L v v)
    (hu : 0 < time u) (hu' : 0 ≤ L u u) :
    (∃ a : ℝ, 0 < a ∧ u = a • v) ∨ 0 < L v u := by
  by_cases he : time u • v = time v • u
  · left
    refine ⟨(time v)⁻¹ * time u,by positivity,?_⟩
    rw [← smul_smul,he,inv_smul_smul₀ hv.ne']
  have hl := pair_lower (x := v) (y := u) he
  exact Or.inr (pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hl) (by positivity))

lemma ideal_exposed (h : Cover 0 b p) (hv : Retained p v) :
    ∃ z, Exposes p v z := by
  obtain ⟨i,hi⟩ := hv.1
  have ht := (h.1 i).1.trans_eq (congrArg time hi)
  have hh : L v v = 0 := by rw [← hi]; exact (h.1 i).2
  let s := {j | time (p j) ≤ time v}
  have hs : s.Finite := h.2.1 _
  obtain ⟨C,hC⟩ := (hs.image (fun j => (L v (p j))⁻¹)).bddAbove
  let t := max C 0 + 1
  have ht0 : 0 < t := (le_max_right _ _).trans_lt (lt_add_one _)
  let z := (time v)⁻¹ • axis d + t • v
  have he (x) : L z x = (time v)⁻¹ * time x + t * L v x := by
    unfold z
    rw [L_add,L_smul,axis_pair,L_smul]
  have hz : L z v = 1 := by rw [he,hh,mul_zero,add_zero,inv_mul_cancel₀ ht.ne']
  have bound (j) : p j = v ∨ 1 < L z (p j) := by
    rcases causal_alternative ht hh.ge (h.1 j).1 (h.1 j).2.ge with ⟨a,ha,heq⟩|hl
    · rcases (hv.2 j a ha heq).eq_or_lt with rfl|hlt
      · left; rw [heq,one_smul]
      right
      rw [heq,L_smul_right,hz,mul_one]
      exact hlt
    right
    rw [he]
    by_cases hj : time (p j) ≤ time v
    · have hc : (L v (p j))⁻¹ ≤ C := hC ⟨j,hj,rfl⟩
      have hlt : 1 < t * L v (p j) := by
        apply (div_lt_iff₀ hl).mp
        rw [one_div]
        exact (hc.trans (le_max_left _ _)).trans_lt (lt_add_one _)
      exact lt_add_of_nonneg_of_lt (mul_nonneg (by positivity) (h.1 j).1.le) hlt
    have hp : 1 < (time v)⁻¹ * time (p j) := by
      rw [lt_inv_mul_iff₀ ht,mul_one]
      exact lt_of_not_ge hj
    exact lt_add_of_lt_of_nonneg hp (mul_pos ht0 hl).le
  refine ⟨z,fun j => ?_,hz,fun j hj => (bound j).resolve_right (not_lt.mpr hj.le)⟩
  rcases bound j with h'|h'
  · rw [h',hz]
  exact h'.le

lemma Cover.exposes (h : Cover q b p) (hq : q = 0 ∨ q = 1) (hv : Retained p v) :
    ∃ z, Exposes p v z := by
  rcases hq with rfl|rfl
  · exact ideal_exposed h hv
  obtain ⟨i,rfl⟩ := hv.1
  have hp : Point (p i) := h.1 i
  exact ⟨p i,fun j => (point_minimal hp (h.1 j)).1,hp.2,
    fun j => (point_minimal hp (h.1 j)).2⟩

lemma Cell.exposed_vertex (hc : Cell p w I P) (hv : Retained p v)
    (hz : Exposes p v z) (hr : v ∈ closedRays P) : ∃ i, P i = v := by
  obtain ⟨j,hj⟩ := hv.1
  have he : form P 1 v = 1 :=
    le_antisymm ((hc.level hz.1 hr).trans_eq hz.2.1) (by rw [← hj]; exact hc.base j)
  have h0 := (weak_form hr (dualL z - form P 1) (by
    intro i _
    rw [LinearMap.sub_apply,form_column,Pi.one_apply,hc.cols i]
    exact sub_nonneg.mpr (hz.1 _))).2
  have hu : ∃ i, 0 < P.repr v i := by
    by_contra! hn
    have hzero (i) := le_antisymm (hn i) (hr i)
    change ∑ i, P.repr v i * (1 : X d) i = 1 at he
    simp [hzero] at he
  obtain ⟨i,hi⟩ := hu
  have hl := h0 (sub_eq_zero.mpr (hz.2.1.trans he.symm)) i hi
  rw [LinearMap.sub_apply,form_column,Pi.one_apply,hc.cols i,sub_eq_zero] at hl
  exact ⟨i,(hc.cols i).trans (hz.2.2 _ hl)⟩

end Hyp
