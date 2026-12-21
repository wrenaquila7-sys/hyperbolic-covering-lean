module

public import Hyperbolic.Faces
public import Hyperbolic.Fan

/-! Control of all the cells whose supporting forms are bounded at
some point of a compact subset of the timelike cone. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace Hyp

variable {d : ℕ} {q b : ℝ} {p : Family d} {w : Marks} {x z : X d}
  {P : Simplex d} {I : Tuple d}

lemma tiles_countable (p : Family d) (w : Marks) : (tiles p w).Countable := by
  choose f hf using (fun P : tiles p w => (show ∃ I, Cell p w I P.val from P.property))
  apply countable_coe_iff.mp
  refine Function.Injective.countable (f := f) ?_
  intro P Q h
  have hc := (hf P).cols
  rw [h] at hc
  exact Subtype.ext (hc.unique (hf Q).cols)

lemma finite_columns {s : Finset ℕ} {A : Set (Simplex d)}
    (ha : ∀ P ∈ A, ∃ I, Columns p I P ∧ ∀ i, I i ∈ s) : A.Finite := by
  choose f hf h using (fun P : A => ha P P.property)
  let g : A → (Idx d → ↥s) := fun P i => ⟨f P i,h P i⟩
  apply finite_coe_iff.mp
  apply Finite.of_injective g
  intro P Q he
  have heq : f P = f Q := funext fun i => congrArg Subtype.val (congrFun he i)
  have hc := hf P
  rw [heq] at hc
  exact Subtype.ext (hc.unique (hf Q))

lemma Cell.normal (hc : Cell p w I P) :
    ∃ y ∈ exterior p, ∀ v, L y v = form P 1 v := by
  obtain ⟨y,hy⟩ := dualL_onto d (form P 1)
  have he (v) : L y v = form P 1 v := DFunLike.congr_fun hy v
  exact ⟨y,fun j => (hc.base j).trans_eq (he _).symm,he⟩

lemma Cell.level (hc : Cell p w I P) (hz : z ∈ exterior p) (hx : x ∈ closedRays P) :
    form P 1 x ≤ L z x := by
  have h := (weak_form hx (dualL z - form P 1) (by
    intro i _
    rw [LinearMap.sub_apply,form_column,Pi.one_apply,hc.cols i]
    exact sub_nonneg.mpr (hz _))).1
  exact sub_nonneg.mp h

lemma Cover.exterior_nonempty (h : Cover q b p) : (exterior p).Nonempty := by
  obtain ⟨r,hr,hj⟩ := h.time_lower
  refine ⟨r⁻¹ • axis d,fun j => ?_⟩
  rw [L_smul,axis_pair,le_inv_mul_iff₀ hr,mul_one]
  exact hj j

lemma Cover.bounded_tiles (h : Cover q b p) (hq : 0 ≤ q) (hb : 0 < b) (w : Marks)
    {K : Set (X d)} (hk : IsCompact K) (hf : ∀ x ∈ K, Future x) (R : ℝ) :
    {P ∈ tiles p w | ∃ x ∈ K, form P 1 x ≤ R}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨a,ha,hpair⟩ := uniform_pair hk hne hf
  let F := sublevel p (axis d) (R/a)
  have hc : IsCompact F := h.sublevel_compact hb
    ⟨(axis_point d).1,by rw [(axis_point d).2]; norm_num⟩ _
  have hF (y) (hy : y ∈ exterior p) (x) (hx : x ∈ K) (hl : L y x ≤ R) : y ∈ F := by
    have hv := h.exterior_future hb hy
    have ht := hpair x hx y hv.1 hv.2.le
    refine ⟨hy,show L (axis d) y ≤ R/a from ?_⟩
    rw [axis_pair,le_div_iff₀ ha,mul_comm]
    rw [L_comm] at ht
    exact ht.trans hl
  have he : ∃ s : Finset ℕ, ∀ y ∈ F, ∀ j, L y (p j) ≤ 2 → j ∈ s := by
    rcases F.eq_empty_or_nonempty with h0|h1
    · exact ⟨∅,fun y hy => (h0 ▸ hy : y ∈ (∅ : Set (X d))).elim⟩
    exact h.relevant hq hc h1 (fun _ hy => h.exterior_future hb hy.1)
  obtain ⟨s,hs⟩ := he
  apply finite_columns (p := p) (s := s)
  rintro P ⟨⟨I,hc⟩,x,hx,hl⟩
  obtain ⟨y,hy,he⟩ := hc.normal
  refine ⟨I,hc.cols,fun i => hs y (hF y hy x hx ((he x).trans_le hl)) _ ?_⟩
  rw [he,← hc.cols i,form_column,Pi.one_apply]
  norm_num

lemma Cover.tiles_local (h : Cover q b p) (hq : 0 ≤ q) (hb : 0 < b) (w : Marks)
    {K : Set (X d)} (hk : IsCompact K) (hf : ∀ x ∈ K, Future x) :
    {P ∈ tiles p w | ∃ x ∈ K, x ∈ closedRays P}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨z,hz⟩ := h.exterior_nonempty
  obtain ⟨u,_,hu⟩ := hk.exists_isMaxOn hne (pair_cont z).continuousOn
  apply (h.bounded_tiles hq hb w hk hf (L z u)).subset
  rintro P ⟨⟨I,hc⟩,x,hx,hr⟩
  exact ⟨⟨I,hc⟩,x,hx,(hc.level hz hr).trans (isMaxOn_iff.mp hu x hx)⟩

lemma generic_volume (p : Family d) : ∀ᵐ x, Generic p x := by
  apply ae_all_iff.mpr
  intro s
  by_cases he : hull p s = ⊤
  · exact Filter.Eventually.of_forall fun _ _ => he
  exact ae_iff.mpr (measure_mono_null (fun x hx => by simpa [he] using hx)
    (Measure.addHaar_submodule volume _ he))

lemma Cover.every_ray (h : Cover q b p) (hq : 0 ≤ q) (hb : 0 < b) (hw : SimpleMarks p w)
    (hx : Future x) : ∃ P ∈ tiles p w, x ∈ closedRays P := by
  obtain ⟨K,hk,hxk,hsub⟩ := exists_compact_subset (future_open d) hx
  let S := {P ∈ tiles p w | ∃ y ∈ K, y ∈ closedRays P}
  have hs : S.Finite := h.tiles_local hq hb w hk (fun _ hy => hsub hy)
  have ho (P : Simplex d) : IsClosed (closedRays P) := by
    simp only [closedRays,ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (coord_cont P i)
  let A := ⋃ P ∈ S, closedRays P
  have ha : IsClosed A := hs.isClosed_biUnion (fun P _ => ho P)
  by_cases hm : x ∈ A
  · obtain ⟨P,hP,hxP⟩ := mem_iUnion₂.mp hm
    exact ⟨P,hP.1,hxP⟩
  have hp := (isOpen_interior.inter ha.isOpen_compl).measure_pos volume ⟨x,hxk,hm⟩
  obtain ⟨y,⟨hy,hny⟩,hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae (generic_volume p))
  obtain ⟨I,P,hc,hr⟩ := h.cell_at hq hb hw (hsub (interior_subset hy)) hg
  have hr' : y ∈ closedRays P := fun i => (hr i).le
  exact (hny (mem_iUnion₂.mpr ⟨P,⟨⟨I,hc⟩,y,interior_subset hy,hr'⟩,hr'⟩)).elim

end Hyp
