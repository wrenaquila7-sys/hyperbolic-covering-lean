module

public import Hyperbolic.Congruence
public import Hyperbolic.ConeMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The closed simplex on the hyperboloid. Its omitted facets have
measure zero. A finite ball contains the closed simplex if and only if
it contains the vertices. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module Real Filter
namespace Hyp

variable {d : ℕ} {P : Simplex d} {x z : X d} {b : ℝ}

def closedRays (P : Simplex d) := {x | ∀ i, 0 ≤ P.repr x i}

lemma closed_ae (P : Simplex d) : closedRays P =ᵐ[coneMeasure d] rays P := by
  apply (cone_ac d).ae_le
  have h (i) : ∀ᵐ x : X d, P.repr x i ≠ 0 := by
    have hn : LinearMap.ker (P.coord i) ≠ ⊤ := by
      intro he
      have hl : P.coord i (P i) = 0 := LinearMap.mem_ker.mp (by rw [he]; exact Submodule.mem_top)
      simp at hl
    exact compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume _ hn)
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ⟨fun hc i => (hc i).lt_of_ne (hx i).symm, fun hr i => (hr i).le⟩

lemma closed_density (b : ℝ) (P : Simplex d) :
    (∑ i, coneMeasure d (closedRays P ∩ member b (P i))) / coneMeasure d (closedRays P) =
      density b P := by
  have h (i) : closedRays P ∩ member b (P i) =ᵐ[coneMeasure d] rays P ∩ member b (P i) := by
    filter_upwards [closed_ae P] with y hy
    exact and_congr hy Iff.rfl
  simp only [density,measure_congr (closed_ae P),measure_congr (h _)]

lemma pair_expansion (P : Simplex d) (z x : X d) :
    L z x = ∑ i, P.repr x i * L z (P i) := by
  conv_lhs => rw [← representation P x,combine,L_sum_right]
  simp_rw [L_smul_right]
  rfl

lemma pair_upper (hc : ∀ i, L z (P i) ≤ b) (hx : x ∈ closedRays P) :
    L z x ≤ (∑ i, P.repr x i)*b := by
  rw [pair_expansion P,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hx i)

lemma finite_enclosed (hp : FiniteVerts P) (hb : 0 < b) (z : X d) :
    (∀ i, L z (P i) ≤ b) ↔ ∀ x, Point x → x ∈ closedRays P → L z x ≤ b := by
  refine ⟨fun h x hx hr => ?_,fun h i => h _ (hp i) ?_⟩
  · have he : (∑ i, P.repr x i)^2 ≤ L x x := by
      rw [sq,pair_expansion P,Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hr i)
      rw [L_comm,pair_expansion P]
      refine Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (hr j) ?_
      by_cases hij : i = j
      · subst j; exact (hp i).2.ge
      exact (gram_gt_one hp hij).le
    rw [hx.2] at he
    exact (pair_upper h hr).trans (mul_le_of_le_one_left hb.le (by nlinarith))
  intro j
  rw [P.repr_self_apply]
  split <;> norm_num

/-- Any simplex with a common point in the vertex members is covered
by those members, even with ideal vertices. -/
lemma common_covers (hc : Common P b) (hx : Point x) (hr : x ∈ rays P) :
    ∃ i, L x (P i) ≤ b := by
  obtain ⟨z,hz,hc⟩ := hc
  have hp := point_pair_pos hz hx.1 (by rw [hx.2]; norm_num)
  have hh := reverse_sq hz x
  rw [hx.2] at hh
  have he : 1 ≤ L z x := by nlinarith
  have hl := he.trans (pair_upper hc (fun i => (hr i).le))
  by_contra! hn
  have hs : (∑ i, P.repr x i)*b < L x x := by
    rw [Finset.sum_mul,pair_expansion P]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => mul_lt_mul_of_pos_left (hn i) (hr i))
  exact (hs.trans_eq hx.2).not_ge hl

end Hyp
