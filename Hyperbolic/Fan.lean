module

public import Hyperbolic.Cells
public import Mathlib.Data.Fintype.Pigeonhole

/-! A marked lower hull covers almost every ray. Only a finite part of
the family enters the limiting argument at each ray. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace Hyp

variable {d : ℕ} {p : Family d} {w : Marks} {x y : X d} {b q : ℝ}
  {P : Simplex d} {I : Tuple d}

def offset (w : Marks) (m : ℕ) (j : ℕ) := 1 + w j / (m+1:ℝ)

structure SimpleMarks (p : Family d) (w : Marks) : Prop where
  inj : Function.Injective w
  bounds : ∀ j, w j ∈ Icc (0:ℝ) 1
  count : ∀ (m : ℕ) (s : Finset ℕ) (y : X d), (∀ j ∈ s, L y (p j) = offset w m j) →
    s.card ≤ d+1

lemma offset_scale (w : Marks) (m j : ℕ) :
    (m+1:ℝ) * offset w m j = (m+1:ℝ) + w j := by
  unfold offset
  field_simp

lemma scale_eq {m : ℕ} (hc : Columns p I P) (ht : range I = tight p (offset w m) y)
    (z : X d) :
    (m+1:ℝ) * L y z = (m+1:ℝ) * form P 1 z + form P (w ∘ I) z := by
  have he : (m+1:ℝ) • dualL y = (m+1:ℝ) • form P 1 + form P (w ∘ I) := by
    apply P.ext
    intro i
    rw [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,form_column,
      form_column,Pi.one_apply,smul_eq_mul,smul_eq_mul,mul_one,hc i]
    have hj : L y (p (I i)) = offset w m (I i) := by
      change I i ∈ tight p (offset w m) y
      rw [← ht]; exact mem_range_self _
    change (m+1:ℝ) * L y (p (I i)) = _
    rw [hj,offset_scale]
    rfl
  exact DFunLike.congr_fun he z

def Appears (p : Family d) (w : Marks) (I : Tuple d) (m : ℕ) :=
  ∃ y ∈ feasible p (offset w m), range I = tight p (offset w m) y

lemma recurring_cell (hc : Columns p I P) (hs : StrictMono (w ∘ I))
    (ha : ∀ N, ∃ m : ℕ, N < m ∧ Appears p w I m) : Cell p w I P := by
  refine ⟨hc,hs,fun j => ?_,fun j hj he => ?_⟩
  · by_contra! hn
    obtain ⟨N,hN⟩ := exists_nat_gt ((form P (w ∘ I) (p j) - w j)/(1-form P 1 (p j)))
    obtain ⟨m,hm,y,hy,ht⟩ := ha N
    have hlt : form P (w ∘ I) (p j) - w j < (m+1:ℝ)*(1-form P 1 (p j)) := by
      apply (div_lt_iff₀ (by linarith : 0 < 1-form P 1 (p j))).mp
      exact hN.trans ((Nat.cast_lt.mpr hm).trans (lt_add_one _))
    have hle := mul_le_mul_of_nonneg_left (hy j) (show 0 ≤ (m+1:ℝ) by positivity)
    rw [offset_scale,scale_eq hc ht] at hle
    nlinarith
  · obtain ⟨m,_,y,hy,ht⟩ := ha 0
    have hne : L y (p j) ≠ offset w m j := fun h => hj (ht.symm ▸
      (show j ∈ tight p (offset w m) y from h))
    have hlt := mul_lt_mul_of_pos_left ((hy j).lt_of_ne hne.symm) (show 0 < (m+1:ℝ) by positivity)
    rw [offset_scale,scale_eq hc ht,he,mul_one] at hlt
    exact lt_of_add_lt_add_left hlt

lemma recurring_tuple {s : Finset ℕ} (f : ℕ → Tuple d) (hf : ∀ m, range (f m) ⊆ ↑s) :
    ∃ I, ∀ N, ∃ m : ℕ, N < m ∧ f m = I := by
  let g : ℕ → (Idx d → ↥s) := fun m i => ⟨f m i,hf m (mem_range_self _)⟩
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber g
  have hinf : (g ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp hv
  refine ⟨fun i => (v i).val,fun N => ?_⟩
  obtain ⟨m,hm,hNm⟩ := not_bddAbove_iff.mp hinf.not_bddAbove N
  have he : g m = v := hm
  exact ⟨m,hNm,funext fun i => congrArg Subtype.val (congrFun he i)⟩

theorem Cover.cell_at (h : Cover q b p) (hq : 0 ≤ q) (hb : 0 < b)
    (hw : SimpleMarks p w) (hx : Future x) (hg : Generic p x) :
    ∃ (I : Tuple d) (P : Simplex d), Cell p w I P ∧ x ∈ rays P := by
  obtain ⟨s,hs⟩ := h.minimise hq hb hx
  have step (m : ℕ) : ∃ (I : Tuple d) (P : Simplex d), range I ⊆ ↑s ∧ Columns p I P ∧
      StrictMono (w ∘ I) ∧ x ∈ rays P ∧ Appears p w I m := by
    have ha (j) : 1 ≤ offset w m j := le_add_of_nonneg_right
      (div_nonneg (hw.bounds j).1 (by positivity))
    have ha' (j) : offset w m j ≤ 2 := by
      have hg' := (div_le_one (by positivity : (0:ℝ) < m+1)).mpr
        ((hw.bounds j).2.trans (by simp))
      unfold offset
      linarith
    obtain ⟨y,hy,hsub,hm⟩ := hs _ ha ha'
    let ht := s.finite_toSet.subset hsub
    have he : (↑ht.toFinset : Set ℕ) = tight p (offset w m) y := ht.coe_toFinset
    have hc := hw.count m ht.toFinset y (fun j hj => ht.mem_toFinset.mp hj)
    have hh : hull p ht.toFinset = ⊤ :=
      hg.full fun v hv => hm v fun j hj => hv _ (ht.mem_toFinset.mpr hj)
    obtain ⟨I,P,hP,hI,hT⟩ := sorted_basis hw.inj hc hh
    have ht' := hT.trans he
    rw [← ht'] at hm hsub
    exact ⟨I,P,hsub,hP,hI,hg.in_rays hP hm,y,hy,ht'⟩
  choose f Q hstep using step
  obtain ⟨I,hI⟩ := recurring_tuple f (fun m => (hstep m).1)
  have ha (N) : ∃ m : ℕ, N < m ∧ Appears p w I m := by
    obtain ⟨m,hm,he⟩ := hI N
    exact ⟨m,hm,he ▸ (hstep m).2.2.2.2⟩
  obtain ⟨m,_,he⟩ := hI 0
  obtain ⟨_,hP,hs',hr,_⟩ := hstep m
  rw [he] at hP hs'
  exact ⟨I,Q m,recurring_cell hP hs' ha,hr⟩

end Hyp
