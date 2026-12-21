module

public import Hyperbolic.Future

/-! Equality of the marked Gram matrices really is hyperbolic
congruence, including the scaling of the horosphere at each ideal point. -/

@[expose] public section

noncomputable section
open Module Real
namespace Hyp

variable {d : ℕ} {P U : Simplex d} {q b c : ℝ}

def Congruent (P U : Simplex d) :=
  ∃ e : X d ≃ₗ[ℝ] X d, Motion e ∧ ∀ i, e (P i) = U i

lemma preserves_L {e : X d ≃ₗ[ℝ] X d} (he : ∀ i, e (P i) = U i) (h : gram P = gram U)
    (x y : X d) : L (e x) (e y) = L x y := by
  rw [← representation P x,← representation P y]
  have hh (i j) : L (U i) (U j) = L (P i) (P j) := congrFun (congrFun h.symm i) j
  simp only [combine,map_sum,map_smul,he,L_sum,L_sum_right,L_smul,L_smul_right,hh]

lemma shape_point {e : X d ≃ₗ[ℝ] X d} (hu : Shape U q)
    (he : ∀ i, e (P i) = U i) (h : Shape P q)
    (hl : ∀ x y, L (e x) (e y) = L x y) {x : X d} (hx : Point x) : Point (e x) := by
  have h1 := (hl x x).trans hx.2
  have hp : 0 < L (U 0) (e x) := by
    rw [← he,hl,L_comm]
    exact point_pair_pos hx (h.future _) (h.all _ _)
  have hm : e x ∈ member (L (U 0) (e x)) (U 0) :=
    ⟨hp,by rw [h1,mul_one]⟩
  exact ⟨(member_future (hu.future 0) (hu.all 0 0) hm).1,h1⟩

theorem congruent_iff (hp : Shape P q) (hu : Shape U q) :
    Congruent P U ↔ gram P = gram U := by
  constructor
  · rintro ⟨e,he,h⟩
    funext i j
    rw [gram,gram,← h i,← h j,he.1]
  intro hh
  let e := P.equiv U (Equiv.refl _)
  have he (i) : e (P i) = U i := Basis.equiv_apply _ _ _ _
  have hl := preserves_L he hh
  have hs (i) : e.symm (U i) = P i := by rw [← he,e.symm_apply_apply]
  refine ⟨e,⟨hl,fun x => ⟨fun hx => ?_,shape_point hu he hp hl⟩⟩,he⟩
  simpa only [LinearEquiv.symm_apply_apply] using
    shape_point hp hs hu (preserves_L hs hh.symm) hx

lemma regular_iff_congruent (hp : Shape P q) (hu : Shape U q) (hr : Regular U c) :
    Regular P c ↔ Congruent P U := by
  rw [congruent_iff hp hu]
  refine ⟨fun h => (hp.table h).trans (hu.table hr).symm,fun h i j hij => ?_⟩
  exact (congrFun (congrFun h i) j).trans (hr _ _ hij)

theorem finite_equality (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    (hp : FiniteVerts P) (hb : Common P (cosh r))
    (hu : FiniteVerts U) (h : Regular U (edgeAt d r)) :
    ratio P = ratio U ↔ Congruent P U :=
  (ball_bound d hd r hr P U hp hb hu h).2.2.2.2.trans
    (regular_iff_congruent hp.shape hu.shape h)

theorem ideal_equality (hd : 2 ≤ d) (hp : IdealVerts P) (hb : Common P 1)
    (hu : IdealVerts U) (h : Regular U (idealEdge d)) :
    horoRatio P = horoRatio U ↔ Congruent P U :=
  (ideal_bound d hd P U hp hb hu h).2.2.2.2.trans
    (regular_iff_congruent hp.shape hu.shape h)

lemma Congruent.common (h : Congruent P U) (hc : Common P b) : Common U b := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨z,hz,hc⟩ := hc
  refine ⟨e z,(he.2 _).mpr hz,fun i => ?_⟩
  rw [← h,he.1]
  exact hc i

#print axioms finite_equality
#print axioms ideal_equality

end Hyp
