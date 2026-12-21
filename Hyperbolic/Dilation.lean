module

public import Hyperbolic.ConeMeasure
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Scale the normal coordinate and the tangent vector independently.
The matrix determinant lemma gives the two-variable Jacobian. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Matrix
namespace Hyp

variable {d : ℕ} {p : X d} {a b : ℝ}

def dualRow (p : X d) : X d := fun i => 2*time p / √(d+1:ℝ) - p i

lemma dualRow_dot (p x : X d) : dualRow p ⬝ᵥ x = L p x := by
  simp only [dotProduct,dualRow,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,L]
  unfold time
  ring

def dilation (p : X d) (a b : ℝ) : X d →ₗ[ℝ] X d :=
  Matrix.toLin' (b • (1 + vecMulVec p (((a-b)/b) • dualRow p)))

lemma dilation_det (hp : Point p) (a : ℝ) (hb : 0 < b) :
    LinearMap.det (dilation p a b) = a*b^d := by
  rw [dilation,LinearMap.det_toLin',det_smul,vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow,smul_dotProduct,dualRow_dot,hp.2,
    smul_eq_mul,Fintype.card_fin,pow_succ]
  field_simp
  ring

lemma dilation_apply (p : X d) (a : ℝ) (hb : 0 < b) (x : X d) :
    dilation p a b x = b • x + ((a-b)*L p x) • p := by
  rw [dilation, Matrix.toLin'_apply,smul_mulVec, add_mulVec,one_mulVec,
    vecMulVec_mulVec,smul_dotProduct,dualRow_dot,smul_eq_mul]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  change b * (x i + p i * ((a-b)/b*L p x)) = _
  field_simp

def tangentSq (p x : X d) := (L p x)^2 - L x x

lemma dilation_pair (hp : Point p) (a : ℝ) (hb : 0 < b) (x : X d) :
    L p (dilation p a b x) = a * L p x := by
  rw [dilation_apply p a hb,L_add_right,L_smul_right,L_smul_right,hp.2]
  ring

lemma dilation_tangent (hp : Point p) (a : ℝ) (hb : 0 < b) (x : X d) :
    tangentSq p (dilation p a b x) = b^2 * tangentSq p x := by
  rw [tangentSq,dilation_pair hp a hb,dilation_apply p a hb]
  simp only [tangentSq,L_add,L_add_right,L_smul,L_smul_right,L_comm x p,hp.2]
  ring

def patch (P : Simplex d) (i : Idx d) := {x ∈ link P i | 0 < L (P i) x}

lemma patch_meas (P : Simplex d) (i) : MeasurableSet (patch P i) :=
  (link_meas P i).inter
    (measurableSet_lt (measurable_const (a := 0)) (pair_cont (P i)).measurable)

lemma dilation_patch {P : Simplex d} (h : FiniteVerts P) (i : Idx d)
    (ha : 0 < a) (hb : 0 < b) (x : X d) :
    dilation (P i) a b x ∈ patch P i ↔ x ∈ patch P i := by
  simp only [patch,mem_ofPred_eq,dilation_pair (h i) a hb,mul_pos_iff_of_pos_left ha]
  apply and_congr _ Iff.rfl
  rw [dilation_apply _ _ hb]
  exact forall_congr' fun j => forall_congr' fun hj => by
    simp [hj.symm,mul_pos_iff_of_pos_left hb]

lemma tangentSq_pos (hd : 2 ≤ d) {P : Simplex d} (h : FiniteVerts P)
    (i) {x} (hx : x ∈ patch P i) : 0 < tangentSq (P i) x := by
  have hn : x - (L (P i) x) • P i ≠ 0 := by
    obtain ⟨j,hj⟩ := exists_other hd i
    intro he
    have hh := hx.1 j hj.symm
    rw [sub_eq_zero.mp he] at hh
    simp [hj] at hh
  have he := tangent_neg (h i) (x := x - (L (P i) x) • P i)
    (by rw [L_sub_right,L_smul_right,(h i).2,mul_one,sub_self]) hn
  simp only [L_sub,L_sub_right,L_smul,L_smul_right,L_comm x (P i),(h i).2] at he
  rw [tangentSq]
  linarith

end Hyp
