module

public import Hyperbolic.Exposed

/-! Closed incident cones exhaust every retained member. Follow the
rays through x+t v for arbitrarily large t. Their supporting forms
stay in a single compact sublevel. -/

@[expose] public section

noncomputable section
open Set Real Module
open scoped Classical
namespace Hyp

variable {d : ℕ} {p : Family d} {q b : ℝ} {x v : X d}
  {w : Marks} {P : Simplex d}

lemma shift_future (hx : Point x) (ht : 0 < time v) (hv : 0 ≤ L v v) {t : ℝ} (ha : 0 ≤ t) :
    Future (x + t • v) := by
  have hp := point_pair_pos hx ht hv
  have he := hx.1
  simp only [Future,time_add,time_smul,L_add,L_add_right,L_smul,L_smul_right,L_comm v x,hx.2]
  constructor <;> positivity

lemma limiting_ray (hr : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ x + (m:ℝ) • v ∈ closedRays P) :
    v ∈ closedRays P := by
  intro i
  by_contra! hn
  obtain ⟨N,hN⟩ := exists_nat_gt (P.repr x i / (-P.repr v i))
  obtain ⟨m,hm,hx⟩ := hr N
  have he := (div_lt_iff₀ (neg_pos.mpr hn)).mp (hN.trans (Nat.cast_lt.mpr hm))
  have hl := hx i
  rw [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hl
  linarith

lemma repeating_tile {S : Set (Simplex d)} (hs : S.Finite)
    (h : ∀ m : ℕ, ∃ P ∈ S, x + (m:ℝ) • v ∈ closedRays P) :
    ∃ P ∈ S, ∀ N : ℕ, ∃ m : ℕ, N < m ∧ x + (m:ℝ) • v ∈ closedRays P := by
  let := hs.fintype
  choose f hS hf using h
  let g : ℕ → S := fun m => ⟨f m,hS m⟩
  obtain ⟨P,hP⟩ := Finite.exists_infinite_fiber g
  have hi : (g ⁻¹' {P}).Infinite := Set.infinite_coe_iff.mp hP
  refine ⟨P.val,P.property,fun N => ?_⟩
  obtain ⟨m,hm,hNm⟩ := not_bddAbove_iff.mp hi.not_bddAbove N
  have he : f m = P.val := congrArg Subtype.val (show g m = P from hm)
  exact ⟨m,hNm,he ▸ hf m⟩

theorem Cover.fill (h : Cover q b p) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (hw : SimpleMarks p w) (hv : Retained p v) (hx : Point x) :
    ∃ P ∈ tiles p w, ∃ i, P i = v ∧ x ∈ closedLink P i := by
  obtain ⟨z,hz⟩ := h.exposes hq hv
  have hq0 : 0 ≤ q := by rcases hq with rfl|rfl <;> norm_num
  have hf : Future x := ⟨hx.1,by rw [hx.2]; norm_num⟩
  obtain ⟨j,hj⟩ := hv.1
  have ht : 0 < time v := by rw [← hj]; exact (h.1 j).1
  have hl : 0 ≤ L v v := by rw [← hj,(h.1 j).2]; exact hq0
  have hs := h.bounded_tiles hq0 hb w (isCompact_singleton (x := x)) (by simpa using hf) (L z x)
  have step (m : ℕ) : ∃ P ∈ {P ∈ tiles p w | ∃ y ∈ ({x} : Set (X d)), form P 1 y ≤ L z x},
      x + (m:ℝ) • v ∈ closedRays P := by
    have hn : 0 ≤ (m:ℝ) := by positivity
    obtain ⟨P,⟨I,hc⟩,hr⟩ := h.every_ray hq0 hb hw (shift_future hx ht hl hn)
    have he := hc.level hz.1 hr
    rw [map_add,map_smul,smul_eq_mul,L_add_right,L_smul_right,hz.2.1,mul_one] at he
    have hm : 1 ≤ form P 1 v := by rw [← hj]; exact hc.base _
    exact ⟨P,⟨⟨I,hc⟩,x,mem_singleton _,by nlinarith⟩,hr⟩
  obtain ⟨P,⟨⟨I,hc⟩,_⟩,hr⟩ := repeating_tile hs step
  obtain ⟨i,hi⟩ := hc.exposed_vertex hv hz (limiting_ray hr)
  refine ⟨P,⟨I,hc⟩,i,hi,fun k hk => ?_⟩
  obtain ⟨m,_,hm⟩ := hr 0
  have hmk := hm k
  rw [← hi] at hmk
  simpa [hk.symm] using hmk

end Hyp
