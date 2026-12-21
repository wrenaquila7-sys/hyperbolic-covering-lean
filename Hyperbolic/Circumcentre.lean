module

public import Hyperbolic.ClosedSimplex
public import Hyperbolic.HyperDistance

/-! The regular Gram parameter characterises a regular simplex with
the prescribed circumradius, or the prescribed common horospheres. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp
variable {d : ℕ} {P : Simplex d} {q b c r : ℝ}

lemma regular_row (h : Shape P q) (hr : Regular P c) (i : Idx d) :
    L (∑ j, P j) (P i) = q + d*c := by
  have hh (j) : L (P j) (P i) = c + if j = i then q-c else 0 := by
    by_cases e : j = i
    · subst j; rw [show L (P i) (P i) = q from h.diag i,ite_eq_left rfl];ring
    rw [hr j i e,ite_eq_right e,add_zero]
  rw [L_sum]
  simp_rw [hh,Finset.sum_add_distrib]
  simp [Idx]; ring

theorem regular_centre (h : Shape P q) (hr : Regular P c) (hb : 0 < b)
    (he : q + d*c = (d+1:ℝ)*b^2) :
    ∃ z, Point z ∧ (∀ i, L z (P i) = b) ∧ ∀ x, Point x → (∀ i, L x (P i) ≤ b) → x = z := by
  let a := (d+1:ℝ)*b
  have ha : 0 < a := by unfold a; positivity
  let z := a⁻¹ • ∑ i, P i
  have hh (i) : L z (P i) = b := by
    unfold z
    rw [L_smul,regular_row h hr,he]
    unfold a;field_simp
  have hz : Point z := by
    constructor
    · rw [← axis_pair]
      unfold z
      rw [L_smul_right,L_sum_right]
      exact mul_pos (inv_pos.mpr ha) (Finset.sum_pos (fun i _ => (h.future i).trans_eq
        (axis_pair _).symm) Finset.univ_nonempty)
    change L z (a⁻¹ • ∑ i, P i) = 1
    rw [L_smul_right,L_sum_right]
    have hsum : (∑ i, L z (P i)) = a := by simp [hh,Idx,a]
    rw [hsum,inv_mul_cancel₀ ha.ne']
  refine ⟨z,hz,hh,fun x hx hc => hx.eq hz (le_antisymm ?_ (hx.one_le hz))⟩
  unfold z
  rw [L_smul_right,L_sum_right,inv_mul_le_iff₀ ha,mul_one]
  simpa [a,Idx] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)

lemma centre_parameter (h : Shape P q) (hr : Regular P c) {z} (hz : Point z)
    (hb : ∀ i, L z (P i) = b) : q + d*c = (d+1:ℝ)*b^2 := by
  let a := ∑ i, P.repr z i
  have hh : a*b = 1 := by
    have h1 := hz.2
    rw [pair_expansion P] at h1
    simpa only [hb,← Finset.sum_mul] using h1
  have hs : a * (q + d*c) = (d+1:ℝ)*b := by
    have h1 := pair_expansion P (∑ i, P i) z
    rw [L_comm,L_sum_right] at h1
    simpa only [hb,regular_row h hr,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Idx,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h1.symm
  linear_combination b*hs - (q + d*c)*hh

def vertex (h : FiniteVerts P) (i : Idx d) : HyperPoint d := ⟨P i,h i⟩

def RegularAtRadius (h : FiniteVerts P) (r : ℝ) :=
  (∃ ℓ, ∀ i j, i ≠ j → dist (vertex h i) (vertex h j) = ℓ) ∧
  ∃ z : HyperPoint d, ∀ i, dist z (vertex h i) = r

theorem circumradius (hd : 2 ≤ d) (h : FiniteVerts P) (hr : 0 < r) :
    RegularAtRadius h r ↔ Regular P (edgeAt d r) := by
  constructor
  · rintro ⟨⟨ℓ,hℓ⟩,z,hz⟩
    have hu : Regular P (cosh ℓ) := fun i j hij => by
      rw [← hℓ i j hij,point_dist,cosh_hyperDist (vertex h i).point (vertex h j).point];rfl
    have he := centre_parameter h.shape hu z.point (b := cosh r) fun i => by
      rw [← hz i,point_dist,cosh_hyperDist z.point (vertex h i).point];rfl
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hc : cosh ℓ = edgeAt d r := by
      apply mul_left_cancel₀ hd'.ne'
      linarith [edgeAt_eq hd r]
    rwa [← hc]
  intro hu
  obtain ⟨z,hz,he,_⟩ := regular_centre h.shape hu (cosh_pos r) (edgeAt_eq hd r)
  refine ⟨⟨arcosh (edgeAt d r),fun i j hij => ?_⟩,⟨⟨z,hz⟩,fun i => ?_⟩⟩
  · exact congrArg arcosh (hu i j hij)
  exact (congrArg arcosh (he i)).trans (arcosh_cosh hr.le)

#print axioms circumradius
end Hyp
