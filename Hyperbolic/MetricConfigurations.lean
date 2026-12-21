module

public import Hyperbolic.MetricGlobalStatement
public import Hyperbolic.Global

/-! Counts on the metric space and on its parameter space. -/

@[expose] public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {r q b : ℝ} {ξ : Measure (X d)} {ρ : Measure (Measure (X d))}

theorem metric_invariant_iff (hd : 2 ≤ d) : MetricInvariant ρ ↔ InvariantLaw ρ := by
  constructor
  · intro h e he
    obtain ⟨u,hu,hg,hm⟩ := h he.isometry
    obtain ⟨v,_,hv⟩ := extend_isometry hd he.isometry
    have heq : u = e := (hv u ⟨hu,hg⟩).trans (hv e ⟨he,fun _ => rfl⟩).symm
    rwa [← heq]
  intro h g
  obtain ⟨e,⟨he,hg⟩,_⟩ := extend_isometry hd g
  exact ⟨e,he,hg,h e he⟩

lemma ball_config_iff (hr : 0 ≤ r) : BallConfiguration r ξ ↔ CoveringMeasure 1 (cosh r) ξ := by
  constructor
  · rintro ⟨ι,z,h,hm⟩
    exact ⟨ι,_,(metric_ball_cover z hr).mp h,hm⟩
  rintro ⟨ι,p,h,hm⟩
  let z (i : ι) : HyperPoint d := ⟨p i,h.1 i⟩
  exact ⟨ι,z,(metric_ball_cover z hr).mpr h,hm⟩

lemma horo_config_iff : HoroConfiguration ξ ↔ CoveringMeasure 0 1 ξ := by
  constructor
  · rintro ⟨ι,p,hp,h,hm⟩
    exact ⟨ι,p,(metric_cover_iff hp (fun _ _ => Iff.rfl)).mp h,hm⟩
  rintro ⟨ι,p,h,hm⟩
  exact ⟨ι,p,h.1,(metric_cover_iff h.1 (fun _ _ => Iff.rfl)).mpr h,hm⟩

lemma restricted_count (h : CoveringMeasure q b ξ) (o : HyperPoint d) :
    ξ ({v | 0 < time v ∧ L v v = q} ∩ {v | L o.val v ≤ b}) =
      ξ {v | L o.val v ≤ b} := by
  obtain ⟨ι,p,hp,hm⟩ := h
  have hs : MeasurableSet {v : X d | 0 < time v ∧ L v v = q} :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) time_cont.measurable).inter
      (measurableSet_eq_fun diagonal_cont.measurable (measurable_const (a := q)))
  have ht : MeasurableSet {v | L o.val v ≤ b} :=
    measurableSet_le (pair_cont o.val).measurable measurable_const
  rw [hm _ (hs.inter ht),hm _ ht]
  apply tsum_congr
  intro j
  have hh : p j ∈ {v | 0 < time v ∧ L v v = q} := hp.1 j
  simp only [mem_inter_iff,hh,true_and]

lemma ball_config_count (h : BallConfiguration r ξ) (hr : 0 ≤ r) (o : HyperPoint d) :
    ξ {v | ∃ hv : Point v, o ∈ closedBall ⟨v,hv⟩ r} = ξ {v | L o.val v ≤ cosh r} := by
  refine Eq.trans (congrArg ξ ?_) (restricted_count ((ball_config_iff hr).mp h) o)
  ext v
  constructor
  · rintro ⟨hv,ho⟩
    exact ⟨hv,(L_comm o.val v).trans_le ((closed_ball ⟨v,hv⟩ o hr).mp ho)⟩
  rintro ⟨hv,ho⟩
  exact ⟨hv,(closed_ball ⟨v,hv⟩ o hr).mpr ((L_comm v o.val).trans_le ho)⟩

lemma horo_config_count (h : HoroConfiguration ξ) (o : HyperPoint d) :
    ξ {v | Lightlike v ∧ o ∈ horoball v} = ξ {v | L o.val v ≤ 1} :=
  restricted_count (horo_config_iff.mp h) o

end Hyp
