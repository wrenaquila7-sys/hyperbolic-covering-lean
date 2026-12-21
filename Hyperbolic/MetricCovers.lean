module

public import Hyperbolic.MetricMembers
public import Hyperbolic.HyperTopology
public import Hyperbolic.Isometries
public import Hyperbolic.GlobalStatement

/-! A metric formulation of coverage, with arbitrary index sets. -/

@[expose] public section

noncomputable section
open Set Real Metric
namespace Hyp
variable {ι : Type*} {d : ℕ} {p : ι → X d} {q b : ℝ}

def MetricCover (A : ι → Set (HyperPoint d)) :=
  (∀ K : Set (HyperPoint d), IsCompact K → {i | (K ∩ A i).Nonempty}.Finite) ∧
  ∀ x, ∃ i, x ∈ A i

lemma hyper_embedding (d : ℕ) : Topology.IsEmbedding (HyperPoint.val (d := d)) :=
  Topology.IsEmbedding.subtypeVal.comp (hyperboloidHomeomorph d).isEmbedding

theorem metric_cover_iff (hp : ∀ j, 0 < time (p j) ∧ L (p j) (p j) = q)
    {A : ι → Set (HyperPoint d)} (hA : ∀ j x, x ∈ A j ↔ L x.val (p j) ≤ b) :
    MetricCover A ↔ GeometricCover q b p := by
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨hp,fun K hk hf => ?_,fun x hx => ?_⟩
    · let S := HyperPoint.val ⁻¹' K
      have he : HyperPoint.val '' S = K := by
        refine image_preimage_eq_of_subset ?_
        exact fun x hx => ⟨⟨x,hf x hx⟩,rfl⟩
      have hs : IsCompact S := (hyper_embedding d).isCompact_iff.mpr (he.symm ▸ hk)
      apply (h S hs).subset
      rintro j ⟨x,hx,hl⟩
      exact ⟨⟨x,hf x hx⟩,hx,(hA j ⟨x,hf x hx⟩).mpr hl⟩
    obtain ⟨i,hi⟩ := hc ⟨x,hx⟩
    exact ⟨i,(hA i ⟨x,hx⟩).mp hi⟩
  rintro ⟨_,h,hc⟩
  refine ⟨fun K hk => ?_,fun x => ?_⟩
  · have hf : ∀ x ∈ HyperPoint.val '' K, Point x := by
      rintro _ ⟨u,_,rfl⟩
      exact u.point
    apply (h _ (hk.image hyper_val_continuous) hf).subset
    rintro i ⟨x,hx,hi⟩
    exact ⟨x.val,mem_image_of_mem _ hx,(hA i x).mp hi⟩
  obtain ⟨i,hi⟩ := hc x.val x.point
  exact ⟨i,(hA i x).mpr hi⟩

theorem metric_ball_cover (z : ι → HyperPoint d) {r : ℝ} (hr : 0 ≤ r) :
    MetricCover (fun j => closedBall (z j) r) ↔
      GeometricCover 1 (cosh r) (fun j => (z j).val) :=
  metric_cover_iff (fun j => (z j).point) fun j x =>
    (closed_ball (z j) x hr).trans (by rw [L_comm])

theorem metric_horoball_cover (A : ι → Set (HyperPoint d)) (ha : ∀ i, MetricHoroball (A i)) :
    ∃ p : ι → X d, (∀ i, Lightlike (p i) ∧ horoball (p i) = A i) ∧
      (MetricCover A ↔ GeometricCover 0 1 p) := by
  choose p hp using fun i => (unique_horoball (ha i)).exists
  exact ⟨p,hp,metric_cover_iff (fun i => (hp i).1)
    (fun i x => by rw [← (hp i).2];rfl)⟩

#print axioms metric_ball_cover
#print axioms metric_horoball_cover
#print axioms extend_isometry
end Hyp
