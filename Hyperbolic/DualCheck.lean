module

public import Hyperbolic.Dual

/-! Orientation check for the Lorentz dual vectors in the proof of
Theorem 2 of the paper. The dual vector corresponding to a barycentric
coordinate is spacelike. Translating along the dual vector decreases
that coordinate. -/

@[expose] public section

noncomputable section
open Module Real
namespace Hyp
variable {d : ℕ} {P : Simplex d}

theorem dual_sign (hd : 2 ≤ d) (h : FiniteVerts P) (i : Idx d) :
    ∃ n : X d, (∀ x, L n x = P.repr x i) ∧ L n n < 0 ∧
      ∀ x, P.repr x i = 0 → ∀ t : ℝ, 0 < t → P.repr (x + t • n) i < 0 := by
  obtain ⟨n,hn⟩ := dualL_onto d (P.coord i)
  have he (x) : L n x = P.repr x i := DFunLike.congr_fun hn x
  have hn' : n ≠ 0 := by
    intro hz
    have hi := he (P i)
    simp [hz,L,time] at hi
  obtain ⟨j,hj⟩ := exists_other hd i
  have hs : L n n < 0 := tangent_neg (h j) (by rw [L_comm,he];simp [hj]) hn'
  refine ⟨n,he,hs,fun x hx t ht => ?_⟩
  rw [← he,L_add_right,L_smul_right,he,hx,zero_add]
  exact mul_neg_of_pos_of_neg ht hs

#print axioms dual_sign
end Hyp
