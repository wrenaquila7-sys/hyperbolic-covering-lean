module

public import Hyperbolic.Compact

/-! Linear minimisation with perturbed right hand sides. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Hyp

variable {d : ℕ} {q b : ℝ} {p : Family d} {x y v : X d} {a : ℕ → ℝ}

def feasible (p : Family d) (a : ℕ → ℝ) := {y | ∀ j, a j ≤ L y (p j)}
def tight (p : Family d) (a : ℕ → ℝ) (y : X d) := {j | L y (p j) = a j}

lemma feasible_closed (p : Family d) (a : ℕ → ℝ) : IsClosed (feasible p a) := by
  simp only [feasible,ofPred_forall]
  refine isClosed_iInter fun j => isClosed_le continuous_const ?_
  exact (pair_cont (p j)).congr (fun y => L_comm _ _)

lemma Cover.step (h : Cover q b p) (hq : 0 ≤ q) (hy : y ∈ feasible p a) (hf : Future y)
    (ha : ∀ j, a j ≤ 2) (hv : ∀ j ∈ tight p a y, 0 ≤ L v (p j)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ feasible p a := by
  obtain ⟨K,hk,hint,hsub⟩ := exists_compact_subset (future_open d) hf
  have hyk := mem_interior_iff_mem_nhds.mp hint
  obtain ⟨s,hs⟩ := h.relevant hq hk ⟨y,mem_of_mem_nhds hyk⟩ (fun z hz => hsub hz)
  have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ K :=
    eventually_nhdsWithin_of_eventually_nhds
      (hc.continuousAt.eventually (by simpa using hyk : K ∈ 𝓝 (y+(0:ℝ) • v)))
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ s, a j ≤ L (y+t • v) (p j) := by
    refine (eventually_all_finset s).mpr fun j _ => ?_
    by_cases hj : L y (p j) = a j
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      rw [L_add,L_smul,hj]
      exact le_add_of_nonneg_right (mul_nonneg ht.le (hv j hj))
    have ht : a j < L (p j) (y + (0:ℝ) • v) := by
      rw [zero_smul,add_zero,L_comm]
      exact (hy j).lt_of_ne (Ne.symm hj)
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [((pair_cont (p j)).comp hc).continuousAt.eventually (lt_mem_nhds ht)] with t ht'
    rw [L_comm]
    exact le_of_lt ht'
  filter_upwards [he,hh] with t hK hS
  intro j
  by_cases hj : L (y+t • v) (p j) ≤ 2
  · exact hS j (hs _ hK j hj)
  exact (ha j).trans (le_of_not_ge hj)

/-- One finite list contains every index that can become tight at a
minimum, uniformly over all the perturbations under consideration. -/
theorem Cover.minimise (h : Cover q b p) (hq : 0 ≤ q) (hb : 0 < b) (hx : Future x) :
    ∃ s : Finset ℕ, ∀ a : ℕ → ℝ, (∀ j, 1 ≤ a j) → (∀ j, a j ≤ 2) →
    ∃ y ∈ feasible p a, tight p a y ⊆ (s : Set ℕ) ∧
      ∀ v, (∀ j ∈ tight p a y, 0 ≤ L v (p j)) → 0 ≤ L v x := by
  obtain ⟨r,hr,hj⟩ := h.time_lower
  let z := (2/r) • axis d
  have hz (j) : 2 ≤ L z (p j) := by
    rw [show z = (2/r) • axis d from rfl,L_smul,axis_pair]
    exact (show 2 = (2/r)*r by rw [div_mul_cancel₀ _ hr.ne']).trans_le
      (mul_le_mul_of_nonneg_left (hj j) (by positivity))
  let K := sublevel p x (L x z)
  have hK : z ∈ K := ⟨fun j => (by norm_num : (1:ℝ) ≤ 2).trans (hz j),le_refl (L x z)⟩
  have hk := h.sublevel_compact hb hx (L x z)
  obtain ⟨s,hs⟩ := h.relevant hq hk ⟨z,hK⟩ (fun y hy => h.exterior_future hb hy.1)
  refine ⟨s, fun a h1 h2 => ?_⟩
  have hne : (K ∩ feasible p a).Nonempty := ⟨z,hK,fun j => (h2 j).trans (hz j)⟩
  obtain ⟨y,⟨hy,ha⟩,hm⟩ := (hk.inter_right (feasible_closed p a)).exists_isMinOn hne
    (pair_cont x).continuousOn
  have hmin (w) (hw : w ∈ feasible p a) : L x y ≤ L x w := by
    rcases le_total (L x w) (L x z) with hwz|hzw
    · exact isMinOn_iff.mp hm w ⟨⟨fun j => (h1 j).trans (hw j),hwz⟩,hw⟩
    exact le_trans hy.2 hzw
  refine ⟨y,ha,fun j hj => hs y hy j (le_trans (le_of_eq hj) (h2 j)),fun v hv => ?_⟩
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.step hq ha (h.exterior_future hb hy.1) h2 hv)).exists
  have hl := hmin _ ht'
  rw [L_add_right,L_smul_right,L_comm x v,le_add_iff_nonneg_right] at hl
  exact nonneg_of_mul_nonneg_right hl ht

end Hyp
