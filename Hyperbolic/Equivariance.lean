module

public import Hyperbolic.Reflection
public import Hyperbolic.Kernel

/-! Equivariance under relabelling and Lorentz motions, and independence
of the scale of each of the two rays. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical ENNReal
namespace Hyp

variable {d : ℕ} {p : Family d} {P : Simplex d} {I : Tuple d} {w : Marks}

lemma Cell.relabel (σ : Equiv.Perm ℕ) :
    Cell (p ∘ σ) (w ∘ σ) I P ↔ Cell p w (σ ∘ I) P := by
  have hm (j) : σ j ∈ range (σ ∘ I) ↔ j ∈ range I := by
    simp [Set.mem_range]
  constructor
  · intro h
    refine ⟨h.cols,h.sorted,?_,?_⟩
    · intro j
      obtain ⟨k,rfl⟩ := σ.surjective j
      exact h.base k
    intro j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [hm]
    exact h.tilt k
  intro h
  exact ⟨h.cols,h.sorted,fun j => h.base (σ j),fun j hj =>
    h.tilt (σ j) (mt (hm j).mp hj)⟩

lemma flow_relabel (σ : Equiv.Perm ℕ) (b : ℝ) (p : Family d) (w : Marks) (x y : X d) :
    flow b (p ∘ σ) (w ∘ σ) x y = flow b p w x y := by
  let e : Equiv.Perm (Inc d) :=
    (Equiv.arrowCongr (Equiv.refl (Idx d)) σ).prodCongr (Equiv.refl _)
  refine Eq.trans ?_ (e.tsum_eq (parcel b p w x y))
  unfold flow
  apply tsum_congr
  rintro ⟨I,i⟩
  have hh : chosen (p ∘ σ) (w ∘ σ) I ↔ chosen p w (σ ∘ I) := exists_congr fun _ => Cell.relabel σ
  change parcel b (p ∘ σ) (w ∘ σ) x y (I,i) = parcel b p w x y (σ ∘ I,i)
  simp only [parcel,hh]
  rfl

lemma map_coord (P : Simplex d) (e : X d ≃ₗ[ℝ] X d) (x : X d) :
    (P.map e).repr (e x) = P.repr x := by
  change P.repr (e.symm (e x)) = _
  rw [e.symm_apply_apply]

lemma Cell.move (h : Cell p w I P) (e : X d ≃ₗ[ℝ] X d) :
    Cell (e ∘ p) w I (P.map e) := by
  have he (a : X d) (j) : form (P.map e) a ((e ∘ p) j) = form P a (p j) := by
    change (∑ i, (P.map e).repr (e (p j)) i * a i) = _
    rw [map_coord]
    rfl
  refine ⟨fun i => by rw [Basis.map_apply,h.cols i]; rfl,h.sorted,fun j => ?_,fun j hj => ?_⟩
  · rw [he]; exact h.base j
  rw [he,he]
  exact h.tilt j hj

lemma chosen_move {e : X d ≃ₗ[ℝ] X d} (hi : Function.Involutive e) :
    chosen (e ∘ p) w I ↔ chosen p w I := by
  constructor
  · rintro ⟨P,h⟩
    have hm := h.move e
    rw [show e ∘ e ∘ p = p from funext fun j => hi (p j)] at hm
    exact ⟨_,hm⟩
  rintro ⟨P,h⟩
  exact ⟨_,h.move e⟩

lemma map_ray (P : Simplex d) (e : X d ≃ₗ[ℝ] X d) (x : X d) :
    e x ∈ rays (P.map e) ↔ x ∈ rays P := by
  simp only [rays,mem_ofPred_eq,map_coord]

lemma Motion.sector_eq {e : X d ≃ₗ[ℝ] X d} (he : Motion e)
    (b : ℝ) (P : Simplex d) (i) (y : X d) :
    e y ∈ sector b (P.map e) i ↔ y ∈ sector b P i := by
  simp only [sector,link,member,mem_inter_iff,mem_ofPred_eq,map_coord,Basis.map_apply,he.1]

lemma Motion.flow_eq {e : X d ≃ₗ[ℝ] X d} (he : Motion e) (hi : Function.Involutive e)
    (b : ℝ) (p : Family d) (w : Marks) (x y : X d) :
    flow b (e ∘ p) w (e x) (e y) = flow b p w x y := by
  unfold flow
  apply tsum_congr
  rintro ⟨I,i⟩
  by_cases h : chosen p w I
  · obtain ⟨P,hc⟩ := h
    have hmass : coneMeasure d (rays (P.map e)) = coneMeasure d (rays P) := by
      rw [← he.mass hi (rays_meas _)]
      congr 1
      exact Set.ext (map_ray P e)
    rw [(hc.move e).parcel_eq,hc.parcel_eq]
    simp only [map_ray,he.sector_eq,hmass]
  simp only [parcel,chosen_move hi,h,false_and,ite_false]

lemma flow_scale (b : ℝ) (p : Family d) (w : Marks) (x y : X d)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    flow b p w (s • x) (t • y) = flow b p w x y := by
  unfold flow
  apply tsum_congr
  rintro ⟨I,i⟩
  by_cases h : chosen p w I
  · obtain ⟨P,hc⟩ := h
    rw [hc.parcel_eq,hc.parcel_eq]
    simp only [rays,sector,link,mem_inter_iff,mem_ofPred_eq,map_smul,Finsupp.smul_apply,
      smul_eq_mul,mul_pos_iff_of_pos_left hs,mul_pos_iff_of_pos_left ht,member_smul _ _ _ ht]
  simp only [parcel,h,false_and,ite_false]

end Hyp
