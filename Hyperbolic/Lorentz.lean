module

public import Hyperbolic.Means
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Tactic.Module

/-! The orthogonal complement of a timelike vector is negative definite.
The arguments use the distinguished time coordinate only for the sign. -/

@[expose] public section

noncomputable section
open Real Module
namespace Hyp

variable {d : ℕ} {x y z : X d} {P : Simplex d}

lemma time_add (x y : X d) : time (x+y) = time x + time y := by
  simp [time, Finset.sum_add_distrib, add_div]

lemma time_sub (x y : X d) : time (x-y) = time x - time y := by
  simp [time, Finset.sum_sub_distrib, sub_div]

lemma time_smul (r : ℝ) (x : X d) : time (r • x) = r * time x := by
  simp [time, ← Finset.mul_sum, mul_div_assoc]

lemma L_comm (x y : X d) : L x y = L y x := by
  unfold L
  rw [mul_right_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma L_add (x y z : X d) : L (x+y) z = L x z + L y z := by
  simp only [L, time_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma L_sub (x y z : X d) : L (x-y) z = L x z - L y z := by
  simp only [L, time_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

lemma L_smul (r : ℝ) (x y : X d) : L (r • x) y = r * L x y := by
  simp only [L, time_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma L_add_right (x y z : X d) : L x (y+z) = L x y + L x z := by
  rw [L_comm, L_add, L_comm y, L_comm z]

lemma L_sub_right (x y z : X d) : L x (y-z) = L x y - L x z := by
  rw [L_comm, L_sub, L_comm y, L_comm z]

lemma L_smul_right (r : ℝ) (x y : X d) : L x (r • y) = r * L x y := by
  rw [L_comm, L_smul, L_comm]

lemma L_sum {ι : Type*} [Fintype ι] (v : ι → X d) (x : X d) :
    L (∑ i, v i) x = ∑ i, L (v i) x := by
  let f : X d →ₗ[ℝ] ℝ :=
    { toFun := fun y => L y x
      map_add' := fun _ _ => L_add _ _ _
      map_smul' := fun r _ => L_smul r _ _ }
  exact map_sum f _ _

lemma L_sum_right {ι : Type*} [Fintype ι] (v : ι → X d) (x : X d) :
    L x (∑ i, v i) = ∑ i, L x (v i) := by
  rw [L_comm, L_sum]
  exact Finset.sum_congr rfl fun i _ => L_comm _ _

lemma L_sq_sub (a b : ℝ) (x y : X d) :
    L (a • x - b • y) (a • x - b • y) =
    a^2 * L x x + b^2 * L y y - 2*a*b*L x y := by
  simp only [L_sub, L_sub_right, L_smul, L_smul_right, L_comm y x]
  ring

lemma neg_of_time_zero (hx : time x = 0) (hne : x ≠ 0) : L x x < 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change x i ≠ 0 at hi
  rw [L, hx, mul_zero, zero_sub, neg_lt_zero]
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

lemma tangent_neg (hz : Point z) (hx : L z x = 0) (hne : x ≠ 0) : L x x < 0 := by
  have ne : time z • x - time x • z ≠ 0 := by
    intro he
    have h := congrArg (L z) (sub_eq_zero.mp he)
    rw [L_smul_right,L_smul_right,hx,hz.2, mul_zero, mul_one] at h
    apply hne
    have he' := sub_eq_zero.mp he
    rw [← h,zero_smul] at he'
    exact (smul_eq_zero.mp he').resolve_left hz.1.ne'
  have h := neg_of_time_zero (x := time z • x - time x • z)
    (by rw [time_sub,time_smul,time_smul,mul_comm,sub_self]) ne
  rw [L_sq_sub, hz.2, L_comm x z, hx] at h
  exact neg_of_mul_neg_right (show (time z)^2 * L x x < 0 by nlinarith [sq_nonneg (time x)])
    (sq_nonneg _)

lemma reverse_sq (hz : Point z) (x : X d) : L x x ≤ (L z x)^2 := by
  have ht : L z (x - L z x • z) = 0 := by rw [L_sub_right,L_smul_right,hz.2,mul_one,sub_self]
  have hn : L (x - L z x • z) (x - L z x • z) ≤ 0 := by
    by_cases h : x - L z x • z = 0
    · rw [h]; simp [L,time]
    exact (tangent_neg hz ht h).le
  simp only [L_sub, L_sub_right, L_smul, L_smul_right, L_comm x z, hz.2] at hn
  nlinarith

lemma pair_lower
    (hne : time y • x ≠ time x • y) :
    (time y)^2 * L x x + (time x)^2 * L y y < 2*time y*time x*L x y := by
  have ht : time (time y • x - time x • y) = 0 := by
    rw [time_sub, time_smul, time_smul, mul_comm, sub_self]
  have h := neg_of_time_zero ht (sub_ne_zero.mpr hne)
  rw [L_sq_sub] at h
  exact sub_neg.mp h

lemma basis_ne {i j : Idx d} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) :
    a • P i ≠ b • P j := by
  intro h
  have := congrArg (fun x => P.repr x i) h
  simp [hij.symm,ha] at this

def gram (P : Simplex d) (i j : Idx d) := L (P i) (P j)

lemma gram_gt_one (h : FiniteVerts P) {i j : Idx d} (hij : i ≠ j) :
    1 < gram P i j := by
  have hi := (h i).1
  have hj := (h j).1
  have hl := pair_lower (basis_ne (P := P) hij hj.ne')
  rw [(h i).2,(h j).2] at hl
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*time (P j)*time (P i) by positivity)
  unfold gram
  nlinarith [sq_nonneg (time (P j) - time (P i))]

lemma gram_ideal_pos (h : IdealVerts P) {i j : Idx d} (hij : i ≠ j) :
    0 < gram P i j := by
  have hi := (h i).1
  have hj := (h j).1
  have hl := pair_lower (basis_ne (P := P) hij hj.ne')
  rw [(h i).2,(h j).2,mul_zero,mul_zero,add_zero] at hl
  exact pos_of_mul_pos_right hl (by positivity)

lemma point_pair_pos (hz : Point z) (hx : 0 < time x) (hs : 0 ≤ L x x) :
    0 < L z x := by
  by_cases he : time x • z = time z • x
  · have hh := congrArg (L z) he
    rw [L_smul_right,L_smul_right,hz.2,mul_one] at hh
    exact pos_of_mul_pos_right (hh ▸ hx) hz.1.le
  have hl := pair_lower he
  rw [hz.2] at hl
  have hh := hz.1
  exact pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hl) (by positivity)

end Hyp
