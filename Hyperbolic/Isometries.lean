module

public import Hyperbolic.HyperDistance
public import Hyperbolic.Congruence

/-! Every isometry of the metric hyperboloid extends uniquely to a future
Lorentz map. The converse follows from preservation of the pairing. -/

@[expose] public section

noncomputable section
open Real Module
namespace Hyp
variable {d : ℕ} {e : X d ≃ₗ[ℝ] X d}

def Motion.isometry (he : Motion e) : HyperPoint d ≃ᵢ HyperPoint d where
  toFun u := ⟨e u.val,(he.2 u.val).mpr u.point⟩
  invFun u := ⟨e.symm u.val,(he.2 _).mp (by rw [e.apply_symm_apply]; exact u.point)⟩
  left_inv u := HyperPoint.ext (e.symm_apply_apply u.val)
  right_inv u := HyperPoint.ext (e.apply_symm_apply u.val)
  isometry_toFun := Isometry.of_dist_eq fun u v => congrArg arcosh (he.1 u.val v.val)

lemma isometry_pair (g : HyperPoint d ≃ᵢ HyperPoint d) (u v : HyperPoint d) :
    L (g u).val (g v).val = L u.val v.val := by
  rw [← cosh_hyperDist (g u).point (g v).point,← cosh_hyperDist u.point v.point,
    ← point_dist,← point_dist,g.dist_eq]

lemma pair_ext {x y : X d} (h : ∀ z, L x z = L y z) : x = y := by
  have ht (z) : L (x-y) z = 0 := by rw [L_sub,h,sub_self]
  have hn : time (x-y) = 0 := by rw [← axis_pair,L_comm,ht]
  by_contra he
  exact (neg_of_time_zero hn (sub_ne_zero.mpr he)).ne (ht _)

lemma basis_ext_pair {x y : X d} (P : Simplex d) (h : ∀ i, L x (P i) = L y (P i)) :
    x = y := by
  apply pair_ext
  intro z
  rw [← representation P z]
  simp only [combine,L_sum_right,L_smul_right,h]

lemma extend_basis (P : Simplex d) (hp : FiniteVerts P)
    (g : HyperPoint d ≃ᵢ HyperPoint d) :
    ∃ e : X d ≃ₗ[ℝ] X d, (∀ x y, L (e x) (e y) = L x y) ∧
      ∀ i, e (P i) = (g ⟨P i,hp i⟩).val := by
  let f := P.constr ℝ (fun i => (g ⟨P i,hp i⟩).val)
  have hf (i) : f (P i) = (g ⟨P i,hp i⟩).val := P.constr_basis ℝ _ _
  have h (i j) : L (f (P i)) (f (P j)) = L (P i) (P j) := by
    rw [hf,hf, isometry_pair]
  have hl (x y) : L (f x) (f y) = L x y := by
    rw [← representation P x,← representation P y]
    simp only [combine,map_sum,map_smul,L_sum,L_sum_right,L_smul,L_smul_right,h]
  have hi : Function.Injective f := by
    intro x y he
    exact pair_ext fun z => by rw [← hl x,← hl y,he]
  exact ⟨LinearEquiv.ofBijective f ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,hl,hf⟩

theorem extend_isometry (hd : 2 ≤ d) (g : HyperPoint d ≃ᵢ HyperPoint d) :
    ∃! e : X d ≃ₗ[ℝ] X d, Motion e ∧ ∀ u : HyperPoint d, e u.val = (g u).val := by
  obtain ⟨P,hp,_,_⟩ := regular_at hd zero_lt_one
  obtain ⟨e,hl,he⟩ := extend_basis P hp g
  have hu (u : HyperPoint d) : e u.val = (g u).val := by
    apply basis_ext_pair (P.map e)
    intro i
    rw [Basis.map_apply,hl,he,isometry_pair]
  refine ⟨e,⟨⟨hl,fun x => ⟨?_,?_⟩⟩,hu⟩,fun e' h' => ?_⟩
  · intro hx
    obtain ⟨u,heq⟩ := g.surjective ⟨_,hx⟩
    have h : u.val = x := e.injective ((hu u).trans (congrArg HyperPoint.val heq))
    exact h ▸ u.point
  · intro hx
    rw [show e x = _ from hu ⟨x,hx⟩]
    exact (g _).point
  apply LinearEquiv.toLinearMap_injective
  exact P.ext fun i => (h'.2 ⟨_,hp i⟩).trans (he i).symm

end Hyp
