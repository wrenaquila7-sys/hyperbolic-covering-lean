module

public import Hyperbolic.Minimise
public import Hyperbolic.ConeMeasure
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Set

/-! Choosing a basis at a generic ray. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace Hyp

abbrev Marks := ℕ → ℝ
abbrev Tuple (d : ℕ) := Idx d → ℕ

variable {d : ℕ} {p : Family d} {w : Marks} {x : X d} {s : Finset ℕ}
  {P : Simplex d} {I : Tuple d}

def Columns (p : Family d) (I : Tuple d) (P : Simplex d) := ∀ i, P i = p (I i)

lemma Columns.inj (h : Columns p I P) : Function.Injective I :=
  fun i j hij => P.injective (by rw [h i,h j,hij])

lemma Columns.unique {Q : Simplex d} (h : Columns p I P) (h' : Columns p I Q) :
    P = Q := DFunLike.ext _ _ fun i => (h i).trans (h' i).symm

def hull (p : Family d) (s : Finset ℕ) := Submodule.span ℝ (p '' (s : Set ℕ))
def Generic (p : Family d) (x : X d) :=
  ∀ s : Finset ℕ, x ∈ hull p s → hull p s = ⊤

lemma generic_ae (p : Family d) : ∀ᵐ x ∂coneMeasure d, Generic p x := by
  apply (cone_ac d).ae_le
  apply ae_all_iff.mpr
  intro s
  by_cases he : hull p s = ⊤
  · exact Filter.Eventually.of_forall fun _ _ => he
  exact ae_iff.mpr (measure_mono_null (fun x hx => by simpa [he] using hx)
    (Measure.addHaar_submodule volume _ he))

lemma Generic.full (hg : Generic p x)
    (hm : ∀ v, (∀ j ∈ s, 0 ≤ L v (p j)) → 0 ≤ L v x) : hull p s = ⊤ := by
  apply hg
  by_contra hx
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx (by infer_instance)
  obtain ⟨v,rfl⟩ := dualL_onto d f
  have h (j) (hj : j ∈ s) : L v (p j) = 0 := by
    have : dualL v (p j) ∈ (hull p s).map (dualL v) :=
      ⟨p j,Submodule.subset_span ⟨j,hj,rfl⟩,rfl⟩
    rwa [hz,Submodule.mem_bot] at this
  have hp := hm v fun j hj => (h j hj).ge
  have hn := hm ((-1:ℝ) • v) (fun j hj => by rw [L_smul,h j hj,mul_zero])
  rw [L_smul] at hn
  exact hf (show L v x = 0 by linarith)

lemma Generic.coord_ne (hg : Generic p x) (h : Columns p I P) (i) : P.repr x i ≠ 0 := by
  let s := (Finset.univ.erase i).image I
  intro he
  have hx : x ∈ hull p s := by
    rw [← representation P x,combine,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      show P.equivFun x i = 0 from he,zero_smul,zero_add]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨I j,Finset.mem_image.mpr ⟨j,hj,rfl⟩,(h j).symm⟩
  have hl : hull p s ≤ LinearMap.ker (P.coord i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    rw [← h k]
    apply LinearMap.mem_ker.mpr
    simp [(Finset.mem_erase.mp hk).1]
  rw [hg _ hx] at hl
  have hz := LinearMap.mem_ker.mp (hl (Submodule.mem_top (x := P i)))
  simp at hz

lemma Generic.in_rays (hg : Generic p x) (h : Columns p I P)
    (hm : ∀ v, (∀ j ∈ range I, 0 ≤ L v (p j)) → 0 ≤ L v x) : x ∈ rays P := by
  intro i
  obtain ⟨v,hv⟩ := dualL_onto d (P.coord i)
  have he (z) : L v z = P.repr z i := DFunLike.congr_fun hv z
  have hp : 0 ≤ L v x := hm v (by
    rintro _ ⟨j,rfl⟩
    rw [he,← h j,P.repr_self_apply]
    split <;> norm_num)
  rw [he] at hp
  exact hp.lt_of_ne (hg.coord_ne h i).symm

lemma sorted_tuple (hw : Function.Injective w) (hs : s.card = d+1) :
    ∃ I : Tuple d, StrictMono (w ∘ I) ∧ range I = (s : Set ℕ) := by
  let f := (s.image w).orderEmbOfFin ((Finset.card_image_of_injective s hw).trans hs)
  have hm (i) : ∃ j ∈ s, w j = f i := Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ i)
  choose I hI he using hm
  have hwi : w ∘ I = ⇑f := funext he
  refine ⟨I,hwi.symm ▸ f.strictMono,Set.ext fun j => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact hI i
  · intro hj
    have hf : range f = ↑(s.image w) := Finset.range_orderEmbOfFin _ _
    have hj' : w j ∈ range f := hf.symm ▸ (show w j ∈ (↑(s.image w) : Set ℝ) from
      Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    obtain ⟨i,hi⟩ := hj'
    exact ⟨i,hw ((he i).trans hi)⟩

lemma sorted_basis (hw : Function.Injective w) (hs : s.card ≤ d+1) (ht : hull p s = ⊤) :
    ∃ (I : Tuple d) (P : Simplex d), Columns p I P ∧ StrictMono (w ∘ I) ∧ range I = ↑s := by
  have hdim : d+1 ≤ s.card := by
    have hl := finrank_range_le_card (R := ℝ) (fun j : ↥s => p j)
    have he : range (fun j : ↥s => p j) = p '' ↑s := by ext; simp
    rw [Set.finrank,he,show Submodule.span ℝ (p '' ↑s) = ⊤ from ht,finrank_top,
      finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_coe] at hl
    exact hl
  obtain ⟨I,hm,hI⟩ := sorted_tuple hw (le_antisymm hs hdim)
  have hi : LinearIndependent ℝ (p ∘ I) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · rw [Set.range_comp,hI]
      exact ge_of_eq ht
    rw [finrank_fintype_fun_eq_card]
  refine ⟨I,basisOfPiSpaceOfLinearIndependent hi,fun i => ?_,hm,hI⟩
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  rfl

end Hyp
