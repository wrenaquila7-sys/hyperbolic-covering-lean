module

public import Hyperbolic.Dual

/-! Compactness estimates for an infinite collection of constraints. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Metric
namespace Hyp

variable {d : ℕ} {q b : ℝ} {p : Family d} {x : X d}

def cap (d : ℕ) : Set (X d) := {z | time z = 1 ∧ 0 ≤ L z z}

lemma cone_norm (ht : 0 < time x) (hx : 0 ≤ L x x) : ‖x‖ ≤ 2 * time x := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have h : x i * x i ≤ ∑ j, x j * x j :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [L] at hx
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  nlinarith

lemma cap_compact (d : ℕ) : IsCompact (cap d) := by
  refine (isCompact_closedBall (0 : X d) 2).of_isClosed_subset
    ((isClosed_eq time_cont continuous_const).inter (isClosed_le continuous_const diagonal_cont)) ?_
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  exact (cone_norm (zero_lt_one.trans_eq hy.1.symm) hy.2).trans_eq (by rw [hy.1,mul_one])

lemma cap_nonempty (d : ℕ) : (cap d).Nonempty :=
  ⟨axis d,axis_time d,by rw [axis_pair,axis_time]; norm_num⟩

lemma uniform_pair {K : Set (X d)} (hk : IsCompact K) (hne : K.Nonempty)
    (hf : ∀ y ∈ K, Future y) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ K, ∀ z, 0 < time z → 0 ≤ L z z → a*time z ≤ L y z := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hm⟩ :=
    (hk.prod (cap_compact d)).exists_isMinOn (hne.prod (cap_nonempty d)) L_cont.continuousOn
  refine ⟨L u v,future_pair (hf u hu) (zero_lt_one.trans_eq hv.1.symm) hv.2,?_⟩
  intro y hy z hz hl
  have h : (time z)⁻¹ • z ∈ cap d := by
    rw [cap,mem_ofPred_eq,time_smul,inv_mul_cancel₀ hz.ne',L_smul,L_smul_right]
    exact ⟨rfl,by positivity⟩
  have ha : L u v ≤ L y ((time z)⁻¹ • z) := isMinOn_iff.mp hm (y,(time z)⁻¹ • z) ⟨hy,h⟩
  rwa [L_smul_right,le_inv_mul_iff₀ hz,mul_comm (time z)] at ha

def sublevel (p : Family d) (x : X d) (R : ℝ) :=
  exterior p ∩ {y | L x y ≤ R}

lemma exterior_closed (p : Family d) : IsClosed (exterior p) := by
  simp only [exterior,ofPred_forall]
  refine isClosed_iInter fun j => isClosed_le continuous_const ?_
  exact (pair_cont (p j)).congr (fun y => L_comm _ _)

lemma Cover.sublevel_compact (h : Cover q b p) (hb : 0 < b) (hx : Future x) (R : ℝ) :
    IsCompact (sublevel p x R) := by
  obtain ⟨a,ha,hl⟩ := uniform_pair (isCompact_singleton (x := x))
    (singleton_nonempty x) (by simpa using hx)
  refine (isCompact_closedBall (0 : X d) (2*(R/a))).of_isClosed_subset
    ((exterior_closed p).inter (isClosed_le (pair_cont x) continuous_const)) ?_
  intro y hy
  have hf := h.exterior_future hb hy.1
  have he := (hl _ (mem_singleton x) y hf.1 hf.2.le).trans hy.2
  rw [mem_closedBall,dist_zero_right]
  exact (cone_norm hf.1 hf.2.le).trans
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mpr (by rwa [mul_comm])) (by norm_num))

/-- The same finite set works for all perturbations bounded by 2. -/
lemma Cover.relevant (h : Cover q b p) (hq : 0 ≤ q) {K : Set (X d)}
    (hk : IsCompact K) (hne : K.Nonempty) (hf : ∀ y ∈ K, Future y) :
    ∃ s : Finset ℕ, ∀ y ∈ K, ∀ j, L y (p j) ≤ 2 → j ∈ s := by
  obtain ⟨a,ha,hl⟩ := uniform_pair hk hne hf
  refine ⟨(h.2.1 (2/a)).toFinset,?_⟩
  intro y hy j hj
  have hv := (h.1 j).2
  have he := (hl y hy (p j) (h.1 j).1 (by rwa [hv])).trans hj
  apply (h.2.1 (2/a)).mem_toFinset.mpr
  exact (le_div_iff₀ ha).mpr (by rwa [mul_comm])

end Hyp
