module

public import Hyperbolic.Tail
public import Hyperbolic.Enclosure

/-! Positive cone volume in coefficient space. -/

@[expose] public section

noncomputable section
open MeasureTheory Real
namespace Hyp

variable {d : ℕ} {q : ℝ} {P : Simplex d}

def quad (M : Table d) (t : X d) := ∑ i, ∑ j, M i j * t i * t j
def kernel (M : Table d) (t : X d) := exp (-quad M t / 2)
def B (P : Simplex d) := ∫ t, kernel (gram P) t ∂μ (d+1)

def combine (P : Simplex d) (t : X d) := ∑ j, t j • P j

lemma repr_combine (P : Simplex d) (t : X d) (i : Idx d) :
    P.repr (combine P t) i = t i := by
  change P.equivFun (∑ j, t j • P j) i = t i
  rw [← P.equivFun_symm_apply,LinearEquiv.apply_symm_apply]

lemma combine_eq (P : Simplex d) : combine P = P.equivFun.symm :=
  funext fun t => (P.equivFun_symm_apply t).symm

lemma quad_gram (P : Simplex d) (t : X d) :
    quad (gram P) t = L (combine P t) (combine P t) := by
  rw [combine,L_sum,quad]
  apply Finset.sum_congr rfl
  intro i _
  rw [L_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [L_smul,L_smul_right,gram]
  ring

lemma quad_scale (M : Table d) (t : X d) (r : ℝ) :
    quad M (r • t) = r^2 * quad M t := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma kernel_cont (M : Table d) : Continuous (kernel M) := by
  unfold kernel quad
  fun_prop

lemma Shape.lower (h : Shape P q) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, i ≠ j → c ≤ gram P i j := by
  let f := fun a : Idx d × Idx d => if a.1 = a.2 then (1:ℝ) else gram P a.1 a.2
  have hp (a) : 0 < f a := by
    unfold f
    split
    · exact zero_lt_one
    · exact h.pos _ _ ‹_›
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f a,hp a,fun i j hij => ?_⟩
  simpa [f,hij] using ha (i,j) (Finset.mem_univ _)

lemma Shape.kernel_int (hd : 2 ≤ d) (h : Shape P q) :
    Integrable (kernel (gram P)) (μ (d+1)) := by
  obtain ⟨c,hc,hlo⟩ := h.lower
  apply integrable_of_tail hd (half_pos hc) (kernel_cont _) (fun t => (exp_pos _).le)
  intro t ht i
  have hn (i j) := mul_nonneg (mul_nonneg (h.all i j) (ht i).le) (ht j).le
  have hrow : c*t i * others i t ≤ ∑ j, gram P i j * t i * t j := by
    rw [others, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · rw [rest,ite_eq_left hj,mul_zero]
      exact hn i j
    rw [rest,ite_eq_right hj]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hlo _ _ (Ne.symm hj)) (ht i).le) (ht j).le
  have hq : c*t i * others i t ≤ quad (gram P) t :=
    hrow.trans (Finset.single_le_sum (f := fun i => ∑ j, gram P i j * t i * t j)
      (fun k _ => Finset.sum_nonneg fun j _ => hn k j) (Finset.mem_univ i))
  rw [kernel, exp_le_exp]
  linarith

lemma Shape.B_pos (hd : 2 ≤ d) (h : Shape P q) : 0 < B P :=
  integral_exp_pos (h.kernel_int hd)

lemma B_eq_of_gram {U : Simplex d} (h : gram P = gram U) : B P = B U := by
  rw [B,B,h]

end Hyp
