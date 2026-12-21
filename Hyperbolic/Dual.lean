module

public import Hyperbolic.Future
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Supporting hyperplanes and the use of the covering hypothesis. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Module
namespace Hyp

variable {d : ℕ} {q b : ℝ} {p : Family d} {y : X d}

def dualL : X d →ₗ[ℝ] Dual ℝ (X d) where
  toFun y := { toFun := L y
               map_add' := L_add_right y
               map_smul' := fun t x => L_smul_right t y x }
  map_add' := fun u v => LinearMap.ext (L_add u v)
  map_smul' := fun t u => LinearMap.ext (L_smul t u)

lemma dualL_onto (d : ℕ) : Function.Surjective (dualL (d := d)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  have h (x) : L z x = 0 := DFunLike.congr_fun hz x
  have ht : time z = 0 := by rw [← axis_pair,L_comm,h]
  exact (neg_of_time_zero ht hn).ne (h z)

def exterior (p : Family d) := {y | ∀ j, 1 ≤ L y (p j)}

lemma Cover.square_bound (h : Cover q b p) (hy : y ∈ exterior p) (hf : Future y) :
    1 ≤ √(L y y) * b := by
  obtain ⟨j,hj⟩ := h.2.2 _ (normed_point hf)
  rw [L_smul,inv_mul_le_iff₀ (sqrt_pos.mpr hf.2)] at hj
  exact (hy j).trans hj

/-- A supporting functional with all values ≥1 must be future timelike.
Otherwise adding a nonnegative multiple of the time direction reaches
a hyperboloid whose radius is too small. -/
lemma Cover.exterior_future (h : Cover q b p) (hb : 0 < b) (hy : y ∈ exterior p) :
    Future y := by
  by_contra hn
  let r := (2*b)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let t := √((time y)^2 - L y y + r^2)
  have hl := reverse_sq (axis_point d) y
  rw [axis_pair] at hl
  have ha : 0 < (time y)^2 - L y y + r^2 := by nlinarith
  have ht : 0 < t := sqrt_pos.mpr ha
  have he : t^2 = (time y)^2 - L y y + r^2 := sq_sqrt ha.le
  have hu : 0 ≤ t - time y := by
    by_cases hp : 0 < time y
    · have : L y y ≤ 0 := le_of_not_gt fun hs => hn ⟨hp,hs⟩
      nlinarith
    · linarith
  let z := y + (t-time y) • axis d
  have hz : L z z = r^2 := by
    simp only [z,L_add,L_add_right,L_smul,L_smul_right,L_comm y (axis d),axis_pair,axis_time]
    nlinarith
  have hf : Future z := by
    rw [Future,hz]
    refine ⟨?_,sq_pos_of_pos hr⟩
    unfold z
    rw [time_add,time_smul,axis_time]
    linarith
  have hx : z ∈ exterior p := by
    intro j
    dsimp only [z]
    rw [L_add,L_smul,axis_pair]
    exact (hy j).trans (le_add_of_nonneg_right (mul_nonneg hu (h.1 j).1.le))
  have hh := h.square_bound hx hf
  rw [hz,sqrt_sq hr.le] at hh
  have : r*b = 1/2 := by unfold r; field_simp
  linarith

lemma Cover.common (h : Cover q b p) (hb : 0 < b) {P : Simplex d} (hy : y ∈ exterior p)
    (he : ∀ i, L y (P i) = 1) : Common P b := by
  have hf := h.exterior_future hb hy
  refine ⟨_,normed_point hf,fun i => ?_⟩
  rw [L_smul,he,inv_mul_le_iff₀ (sqrt_pos.mpr hf.2)]
  exact h.square_bound hy hf

lemma Cover.time_lower (h : Cover q b p) :
    ∃ a : ℝ, 0 < a ∧ ∀ j, a ≤ time (p j) := by
  let F := h.2.1 1
  let s := insert 1 (F.toFinset.image fun j => time (p j))
  have hs : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs,?_,fun j => ?_⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with he|hm
    · rw [he]; norm_num
    · obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
      exact (h.1 j).1.trans_eq he
  by_cases hj : time (p j) ≤ 1
  · exact s.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j,F.mem_toFinset.mpr hj,rfl⟩))
  · exact (s.min'_le 1 (Finset.mem_insert_self _ _)).trans (le_of_not_ge hj)

end Hyp
