module

public import Hyperbolic.MetricCovers
public import Hyperbolic.HoroDistance
public import Hyperbolic.Incidence
public import Hyperbolic.ExhaustionCheck

/-! Compact thickening as in the proof of Lemma 11 of the paper.
The only input from the upper half-space chart is the pairing formula. -/

@[expose] public section

noncomputable section
open Set Real Metric Filter
namespace Hyp
variable {d : ℕ} {v : X d}

instance hyper_proper (d : ℕ) : ProperSpace (HyperPoint d) := by
  let a : HyperPoint d := ⟨axis d,axis_point d⟩
  apply ProperSpace.of_seq_closedBall (x := a) (tendsto_id (α := ℝ))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  have he : HyperPoint.val '' closedBall a r = window d (cosh r) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.point,(axis_pair u.val).symm.trans_le ((closed_ball a u hr).mp hu)⟩
    intro hx
    exact ⟨⟨x,hx.1⟩,(closed_ball a _ hr).mpr ((axis_pair x).trans_le hx.2),rfl⟩
  exact (hyper_embedding d).isCompact_iff.mpr (he.symm ▸ window_compact d (cosh r))

theorem meets_neighbourhood (hv : Lightlike v) {K : Set (HyperPoint d)} {x : HyperPoint d}
    (hx : x ∈ K) {h α u : ℝ} (hp : 0 < h) (hs : h^2 = 1/2) (ha : 0 < α)
    (he : L x.val v = α*(u+h^2)/(2*h)) (ht : 1/2 ≤ 2/α - u) :
    (cthickening (log (√2)) K ∩ horoball v).Nonempty := by
  have hl := he.trans_le (slice_bound ha hp hs ht)
  obtain ⟨y,hy,hd⟩ := closest_in_horoball hv x
  have h1 : 1 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  refine ⟨y,mem_cthickening_of_dist_le y x _ _ hx ?_,hy⟩
  rw [dist_comm,hd]
  exact max_le (log_nonneg h1) (log_le_log (point_pair_pos x.point hv.1 hv.2.ge) hl)

theorem slice_metric {ι : Type*} {p : ι → X d} (hl : ∀ j, Lightlike (p j))
    (hf : ∀ K : Set (HyperPoint d), IsCompact K → {j | (K ∩ horoball (p j)).Nonempty}.Finite)
    {K : Set (HyperPoint d)} (hk : IsCompact K) {h : ℝ} (hp : 0 < h) (hs : h^2 = 1/2) :
    {j | ∃ x ∈ K, ∃ α u : ℝ, 0 < α ∧ L x.val (p j) = α*(u+h^2)/(2*h) ∧
      1/2 ≤ 2/α - u}.Finite := by
  apply (hf (cthickening (log (√2)) K) hk.cthickening).subset
  rintro j ⟨x,hx,α,u,ha,he,ht⟩
  exact meets_neighbourhood (hl j) hx hp hs ha he ht

#print axioms slice_metric
end Hyp
