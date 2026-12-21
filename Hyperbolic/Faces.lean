module

public import Hyperbolic.TilingStatement
public import Hyperbolic.Cells

/-! The supporting and marked forms also control points on boundaries. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace Hyp

variable {d : ℕ} {p : Family d} {w : Marks} {x : X d}
  {P Q : Simplex d} {I J : Tuple d}

def tiles (p : Family d) (w : Marks) := {P | ∃ I, Cell p w I P}

lemma weak_form (hx : x ∈ closedRays P) (f : Dual ℝ (X d))
    (h : ∀ i, 0 < P.repr x i → 0 ≤ f (P i)) :
    0 ≤ f x ∧ (f x = 0 → ∀ i, 0 < P.repr x i → f (P i) = 0) := by
  rw [form_expansion P f x]
  have ht (i) (_ : i ∈ Finset.univ) : 0 ≤ P.repr x i * f (P i) := by
    rcases (hx i).eq_or_lt with he|hp
    · rw [← he,zero_mul]
    exact mul_nonneg hp.le (h _ hp)
  refine ⟨Finset.sum_nonneg ht,fun he i hi => ?_⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg ht).mp he i (Finset.mem_univ i))).resolve_left
    hi.ne'

lemma Cell.weak_support (ha : Cell p w I P) (hb : Cell p w J Q) (hx : x ∈ closedRays P) :
    form P 1 x ≤ form Q 1 x ∧
    (form P 1 x = form Q 1 x → ∀ i, 0 < P.repr x i → form Q 1 (p (I i)) = 1) := by
  have h := weak_form hx (form Q 1 - form P 1) (by
    intro i _
    rw [LinearMap.sub_apply,form_column,Pi.one_apply,ha.cols i]
    exact sub_nonneg.mpr (hb.base _))
  simp only [LinearMap.sub_apply,sub_nonneg,sub_eq_zero,form_column,Pi.one_apply] at h
  exact ⟨h.1,fun he i hi => by rw [← ha.cols i]; exact h.2 he.symm i hi⟩

lemma Cell.weak_tilt (ha : Cell p w I P) (hb : Cell p w J Q) (hx : x ∈ closedRays P)
    (he : form P 1 x = form Q 1 x) :
    form P (w ∘ I) x ≤ form Q (w ∘ J) x ∧
    (form P (w ∘ I) x = form Q (w ∘ J) x → ∀ i, 0 < P.repr x i → I i ∈ range J) := by
  have hl := (ha.weak_support hb hx).2 he
  have h := weak_form hx (form Q (w ∘ J) - form P (w ∘ I)) (by
    intro i hi
    rw [LinearMap.sub_apply,form_column,ha.cols i,sub_nonneg,Function.comp_apply]
    by_cases hj : I i ∈ range J
    · obtain ⟨j,hj⟩ := hj
      rw [← hj,← hb.cols j,form_column]
      exact le_rfl
    exact (hb.tilt _ hj (hl i hi)).le)
  simp only [LinearMap.sub_apply,sub_nonneg,sub_eq_zero,form_column] at h
  refine ⟨h.1,fun he' i hi => ?_⟩
  by_contra hn
  have hv := h.2 he'.symm i hi
  rw [ha.cols i] at hv
  exact (hb.tilt _ hn (hl i hi)).ne hv.symm

lemma Cell.shared (ha : Cell p w I P) (hb : Cell p w J Q)
    (hx : x ∈ closedRays P) (hy : x ∈ closedRays Q) (i) (hi : 0 < P.repr x i) :
    I i ∈ range J := by
  have he := le_antisymm (ha.weak_support hb hx).1 (hb.weak_support ha hy).1
  have ht := le_antisymm (ha.weak_tilt hb hx he).1 (hb.weak_tilt ha hy he.symm).1
  exact (ha.weak_tilt hb hx he).2 ht i hi

lemma Cell.face (ha : Cell p w I P) (hb : Cell p w J Q) :
    closedRays P ∩ closedRays Q = sharedFace P Q := by
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    refine ⟨hx,fun i hi => ?_⟩
    obtain ⟨j,hj⟩ := ha.shared hb hx hy i hi
    exact ⟨j,by rw [hb.cols j,ha.cols i,hj]⟩
  rintro ⟨hx,h⟩
  refine ⟨hx,fun k => (weak_form hx (Q.coord k) ?_).1⟩
  intro i hi
  obtain ⟨j,hj⟩ := h i hi
  rw [← hj,Basis.coord_apply,Q.repr_self_apply]
  split <;> norm_num

lemma column_closed (P : Simplex d) (i) : P i ∈ closedRays P := by
  intro j
  rw [P.repr_self_apply]
  split <;> norm_num

lemma Cell.same_index (ha : Cell p w I P) (hb : Cell p w J Q)
    {i j} (he : P i = Q j) : I i = J j := by
  obtain ⟨k,hk⟩ := ha.shared hb (column_closed P i) (he.symm ▸ column_closed Q j) i (by simp)
  have hkj : k = j := Q.injective (by rw [hb.cols k,hk,← ha.cols i,he])
  exact hk.symm.trans (congrArg J hkj)

lemma Cell.retained (hc : Cell p w I P) (i) : Retained p (P i) := by
  refine ⟨⟨I i,(hc.cols i).symm⟩,fun k a _ ha => ?_⟩
  simpa only [ha,map_smul,form_column,smul_eq_mul,Pi.one_apply,mul_one] using hc.base k

end Hyp
