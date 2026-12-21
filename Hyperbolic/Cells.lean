module

public import Hyperbolic.Generic

/-! A test for cells involving just one ordered basis and countably many
linear inequalities. Tied supports are refined by height in the marks. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace Hyp

variable {d : ℕ} {p : Family d} {w : Marks} {x : X d} {b q : ℝ}
  {P Q : Simplex d} {I J : Tuple d}

def form (P : Simplex d) (a : X d) : Dual ℝ (X d) where
  toFun y := ∑ i, P.repr y i * a i
  map_add' := by
    intro u v
    simp only [map_add,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro t v
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

lemma form_column (P : Simplex d) (a : X d) (i) : form P a (P i) = a i := by
  change (∑ j, P.repr (P i) j * a j) = _
  simp [Finsupp.single_apply,ite_mul]

lemma form_expansion (P : Simplex d) (f : Dual ℝ (X d)) (y : X d) :
    f y = ∑ i, P.repr y i * f (P i) := by
  conv_lhs => rw [← representation P y,combine,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

lemma form_pos (hx : x ∈ rays P) (f : Dual ℝ (X d)) (h : ∀ i, 0 ≤ f (P i)) :
    0 ≤ f x ∧ (f x = 0 → ∀ i, f (P i) = 0) := by
  rw [form_expansion P f x]
  have ht (i) (_ : i ∈ Finset.univ) := mul_nonneg (hx i).le (h i)
  refine ⟨Finset.sum_nonneg ht,fun he i => ?_⟩
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg ht).mp he i (Finset.mem_univ i))).resolve_left
    (hx i).ne'

structure Cell (p : Family d) (w : Marks) (I : Tuple d) (P : Simplex d) : Prop where
  cols : Columns p I P
  sorted : StrictMono (w ∘ I)
  base : ∀ j, 1 ≤ form P 1 (p j)
  tilt : ∀ j, j ∉ range I → form P 1 (p j) = 1 → w j < form P (w ∘ I) (p j)

lemma Columns.shape (hc : Columns p I P) (h : Cover q b p) (hq : q = 0 ∨ q = 1) :
    Shape P q := by
  rcases hq with rfl|rfl
  · apply IdealVerts.shape
    intro i
    rw [hc i]
    exact h.1 _
  apply FiniteVerts.shape
  intro i
  rw [hc i]
  exact h.1 _

lemma Cell.common (hc : Cell p w I P) (h : Cover q b p) (hb : 0 < b) : Common P b := by
  obtain ⟨y,hy⟩ := dualL_onto d (form P 1)
  have he (z) : L y z = form P 1 z := DFunLike.congr_fun hy z
  apply h.common hb (y := y)
  · intro j
    rw [he]
    exact hc.base j
  intro i
  rw [he,form_column,Pi.one_apply]

lemma supports (ha : Cell p w I P) (hb : Cell p w J Q) (hx : x ∈ rays P) :
    form P 1 x ≤ form Q 1 x ∧
    (form P 1 x = form Q 1 x → ∀ i, form Q 1 (p (I i)) = 1) := by
  have h := form_pos hx (form Q 1 - form P 1) (by
    intro i
    rw [LinearMap.sub_apply,form_column,Pi.one_apply,ha.cols i]
    exact sub_nonneg.mpr (hb.base _))
  simp only [LinearMap.sub_apply,sub_nonneg,sub_eq_zero,form_column,Pi.one_apply] at h
  exact ⟨h.1,fun he i => by rw [← ha.cols i]; exact h.2 he.symm i⟩

lemma tilted (ha : Cell p w I P) (hb : Cell p w J Q) (hx : x ∈ rays P)
    (he : form P 1 x = form Q 1 x) :
    form P (w ∘ I) x ≤ form Q (w ∘ J) x ∧
    (form P (w ∘ I) x = form Q (w ∘ J) x → range I ⊆ range J) := by
  have hl := (supports ha hb hx).2 he
  have h := form_pos hx (form Q (w ∘ J) - form P (w ∘ I)) (by
    intro i
    rw [LinearMap.sub_apply,form_column,ha.cols i,sub_nonneg,Function.comp_apply]
    by_cases hj : I i ∈ range J
    · obtain ⟨j,hj⟩ := hj
      rw [← hj,← hb.cols j,form_column]
      exact le_rfl
    exact (hb.tilt _ hj (hl i)).le)
  simp only [LinearMap.sub_apply,sub_nonneg,sub_eq_zero,form_column] at h
  refine ⟨h.1,fun he' => ?_⟩
  rintro _ ⟨i,rfl⟩
  by_contra hn
  have hi := h.2 he'.symm i
  rw [ha.cols i] at hi
  exact (hb.tilt _ hn (hl i)).ne hi.symm

theorem Cell.disjoint (hw : Function.Injective w) (ha : Cell p w I P) (hb : Cell p w J Q)
    (hx : x ∈ rays P) (hy : x ∈ rays Q) : I = J := by
  have he := le_antisymm (supports ha hb hx).1 (supports hb ha hy).1
  have ht := le_antisymm (tilted ha hb hx he).1 (tilted hb ha hy he.symm).1
  have hr := Set.Subset.antisymm ((tilted ha hb hx he).2 ht) ((tilted hb ha hy he.symm).2 ht.symm)
  have hs : w ∘ I = w ∘ J :=
    ha.sorted.eq_of_range_eq hb.sorted (by rw [range_comp,range_comp,hr])
  exact funext fun i => hw (congrFun hs i)

lemma shift_link {i} {t : ℝ} (hx : x ∈ link P i) (ht : -P.repr x i < t) :
    x + t • P i ∈ rays P := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [add_comm] using neg_lt_iff_pos_add.mp ht
  simpa [Ne.symm hj] using hx j hj

theorem Cell.link_unique (hw : Function.Injective w) (ha : Cell p w I P) (hb : Cell p w J Q)
    {i j} (h : I i = J j) (hx : x ∈ link P i) (hy : x ∈ link Q j) : I = J := by
  let t := max (-P.repr x i) (-Q.repr x j) + 1
  have hp := shift_link hx (show -P.repr x i < t from
    (le_max_left _ _).trans_lt (lt_add_one _))
  have hq := shift_link hy (show -Q.repr x j < t from
    (le_max_right _ _).trans_lt (lt_add_one _))
  rw [ha.cols i,h,← hb.cols j] at hp
  exact ha.disjoint hw hb hp hq

end Hyp
