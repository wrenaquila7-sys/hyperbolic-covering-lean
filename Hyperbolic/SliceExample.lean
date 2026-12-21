module

public import Hyperbolic.BoundaryCheck
public import Hyperbolic.CoverExamples
public import Hyperbolic.TilingStatement
public import Hyperbolic.ExhaustionCheck
public import Hyperbolic.MetricMembers

/-! A full locally finite covering in which a horoball counted in the slice
step of the proof of Lemma 11 of the paper misses the slice point itself.
This is why that proof uses the closed log √2-neighbourhood of the slice.
The two relevant horoballs are retained. -/

@[expose] public section

noncomputable section
open Set Real
namespace Hyp
variable {d : ℕ} {p : Family d} {u v : X d}

def prefixMember (v : X d) (p : Family d) : Family d
  | 0 => v
  | i+1 => p i

lemma Cover.prefix (hp : Cover 0 1 p) (hv : Lightlike v) : Cover 0 1 (prefixMember v p) := by
  refine ⟨?_,fun R => ?_,fun x hx => ?_⟩
  · rintro (_|j)
    · exact hv
    exact hp.1 j
  · apply (((hp.2.1 R).image Nat.succ).insert 0).subset
    rintro (_|i) hi
    · exact Or.inl rfl
    exact Or.inr ⟨i,hi,rfl⟩
  obtain ⟨i,hi⟩ := hp.2.2 x hx
  exact ⟨i+1,hi⟩

lemma retained_new (hv : Lightlike v) (hs : ∀ j, 0 < L v (p j)) :
    Retained (prefixMember v p) v := by
  refine ⟨⟨0,rfl⟩,?_⟩
  rintro (_|j) a _ he
  · change v = a • v at he
    have hh := congrArg time he
    rw [time_smul] at hh
    exact le_of_eq (mul_right_cancel₀ hv.1.ne' ((one_mul _).trans hh))
  have h := hs j
  change p j = a • v at he
  rw [he,L_smul_right,hv.2,mul_zero] at h
  exact (lt_irrefl _ h).elim

lemma retained_old (hu : Lightlike u) (hs : 0 < L v u) (h : Retained p u) :
    Retained (prefixMember v p) u := by
  obtain ⟨i,hi⟩ := h.1
  refine ⟨⟨i+1,hi⟩,?_⟩
  rintro (_|j) a ha he
  · change v = a • u at he
    rw [he,L_smul,hu.2,mul_zero] at hs
    exact (lt_irrefl _ hs).elim
  exact h.2 j a ha he

theorem example_pair (hd : 2 ≤ d) :
    ∃ p : Family d, Cover 0 1 p ∧ ∃ u v, Retained p u ∧ Retained p v ∧
      Lightlike u ∧ Lightlike v ∧ L u v = 3 := by
  obtain ⟨p,hp⟩ := covering_exists hd (.inl rfl) le_rfl zero_lt_one
  obtain ⟨u,ht,hl,hu⟩ := unlisted_direction hd hp le_rfl
  have hu' : Lightlike u := ⟨zero_lt_one.trans_eq ht.symm,hl⟩
  have hq := hp.prefix hu'
  obtain ⟨w,hw,hw',hs⟩ := unlisted_direction hd hq le_rfl
  let a := 3 / L w u
  have hwu : 0 < L w u := hs 0
  have ha : 0 < a := by unfold a; positivity
  let v := a • w
  have hv : Lightlike v := by
    unfold Lightlike v
    rw [time_smul,hw,L_smul,L_smul_right,hw',mul_zero,mul_zero]
    exact ⟨by positivity,rfl⟩
  have hvs (j) : 0 < L v (prefixMember u p j) := by
    unfold v;rw [L_smul];exact mul_pos ha (hs j)
  refine ⟨_,hq.prefix hv,u,v,retained_old hu' (hvs 0) (retained_new hu' hu),
    retained_new hv hvs,hu',hv,?_⟩
  change L u (a • w) = 3
  rw [L_comm,L_smul]
  exact div_mul_cancel₀ _ hwu.ne'

/-- At horizontal coordinate zⱼ the lift is (h/2)u + v/(αⱼ h).
Both slice pairings are checked explicitly. -/
theorem slice_in_cover (hd : 2 ≤ d) :
    ∃ (p : Family d) (u v : X d) (x : HyperPoint d) (h : ℝ),
      Cover 0 1 p ∧ Retained p u ∧ Retained p v ∧ L u v = 3 ∧ 0 < h ∧ h^2 = 1/2 ∧
      x.val = (h/2) • u + (3*h)⁻¹ • v ∧ L x.val u = 1/h ∧
      L x.val v = 3*(0+h^2)/(2*h) ∧ 1/2 < 2/L u v - 0 ∧ x ∉ horoball v := by
  obtain ⟨p,hp,u,v,hu,hv,hu',hv',he⟩ := example_pair hd
  let h : ℝ := √(1/2)
  have hh : 0 < h := by unfold h; positivity
  have hs : h^2 = 1/2 := sq_sqrt (by norm_num)
  let x := (h/2) • u + (3*h)⁻¹ • v
  have hu1 : L x u = 1/h := by
    unfold x;rw [L_add,L_smul,L_smul,hu'.2,L_comm v u,he];field_simp;ring
  have hv1 : L x v = 3*h/2 := by
    unfold x;rw [L_add,L_smul,L_smul,hv'.2,he];ring
  have hx : Point x := by
    constructor
    · unfold x; rw [time_add,time_smul,time_smul]
      exact add_pos (mul_pos (by positivity) hu'.1) (mul_pos (by positivity) hv'.1)
    change L x ((h/2) • u + (3*h)⁻¹ • v) = 1
    rw [L_add_right,L_smul_right,L_smul_right,hu1,hv1];field_simp;ring
  have hv2 : L x v = 3*(0+h^2)/(2*h) := by rw [hv1];field_simp;ring
  obtain ⟨h1,h2⟩ := slice_counterexample hh hs
  refine ⟨p,u,v,⟨x,hx⟩,h,hp,hu,hv,he,hh,hs,rfl,hu1,hv2,by rwa [he],?_⟩
  exact (h2.trans_eq hv2.symm).not_ge

#print axioms slice_in_cover
end Hyp
