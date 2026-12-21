module

public import Hyperbolic.Fan
public import Mathlib.Probability.ProductMeasure

/-! Independent marks. Every finite marginal is absolutely continuous. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module Filter
open scoped Classical ENNReal
namespace Hyp

def uniform01 : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01,Real.volume_Icc]⟩

def markLaw : Measure Marks := Measure.infinitePi (fun _ : ℕ => uniform01)

instance : IsProbabilityMeasure markLaw := by unfold markLaw; infer_instance

lemma permute_marks (σ : Equiv.Perm ℕ) : MeasurePreserving (fun w : Marks => w ∘ σ)
    markLaw markLaw := by
  refine ⟨Measurable.of_eval fun j => measurable_pi_apply (σ j),?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => uniform01) σ.symm
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) σ.symm) =
      (fun w : Marks => w ∘ σ) := by
    ext w j
    obtain ⟨i,rfl⟩ := σ.symm.surjective j
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rwa [he] at h

lemma marks_bounds : ∀ᵐ w ∂markLaw, ∀ j, w j ∈ Icc (0:ℝ) 1 := by
  refine ae_all_iff.mpr fun j => ?_
  refine ae_of_ae_map (f := fun w : Marks => w j) (p := fun x => x ∈ Icc (0:ℝ) 1)
    (measurable_pi_apply j).aemeasurable ?_
  rw [markLaw,Measure.infinitePi_map_eval]
  exact ae_restrict_mem measurableSet_Icc

lemma marks_marginal (s : Finset ℕ) {A : (↥s → ℝ) → Prop}
    (h : ∀ᵐ u : ↥s → ℝ, A u) :
    ∀ᵐ w ∂markLaw, A (s.restrict w) := by
  apply ae_of_ae_map (Finset.measurable_restrict _).aemeasurable
  rw [markLaw,Measure.infinitePi_map_restrict]
  unfold uniform01
  rw [← Measure.restrict_pi_pi,← volume_pi]
  exact ae_restrict_of_ae h

lemma marks_injective : ∀ᵐ w ∂markLaw, Function.Injective w := by
  change ∀ᵐ w ∂markLaw, ∀ ⦃i j⦄, w i = w j → i = j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ => he
  let s : Finset ℕ := {i,j}
  let a : ↥s := ⟨i,by simp [s]⟩
  let b : ↥s := ⟨j,by simp [s]⟩
  let f : (↥s → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun t => t a - t b
      map_add' := by intro x y; simp only [Pi.add_apply]; ring
      map_smul' := by intro c x; simp [mul_sub] }
  have hf : LinearMap.ker f ≠ ⊤ := by
    intro hh
    have hn : a ≠ b := fun h => he (congrArg Subtype.val h)
    have hz : f (fun k => if k = a then 1 else 0) = 0 :=
      LinearMap.mem_ker.mp (by rw [hh]; exact Submodule.mem_top)
    simp [f,hn.symm] at hz
  apply marks_marginal s (A := fun u => u a = u b → i = j)
  apply ae_iff.mpr
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ hf)
  intro u hu
  apply LinearMap.mem_ker.mpr
  exact sub_eq_zero.mpr (of_not_not (fun h => hu (fun h' => (h h').elim)))

variable {d : ℕ}

lemma marks_count (p : Family d) (m : ℕ) (s : Finset ℕ) :
    ∀ᵐ w ∂markLaw, ∀ y, (∀ j ∈ s, L y (p j) = offset w m j) → s.card ≤ d+1 := by
  by_cases h : s.card ≤ d+1
  · exact Eventually.of_forall fun _ _ _ => h
  let A : X d →ₗ[ℝ] (↥s → ℝ) := {
    toFun := fun y j => L y (p j)
    map_add' := fun u v => funext fun j => L_add u v (p j)
    map_smul' := fun t u => funext fun j => L_smul t u (p j) }
  have hn : LinearMap.range A ≠ ⊤ := by
    intro ht
    have hr := LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.mp ht)
    rw [finrank_fintype_fun_eq_card,finrank_fintype_fun_eq_card,Fintype.card_fin,
      Fintype.card_coe] at hr
    exact h hr
  let c : ↥s → ℝ := fun _ => m+1
  have ha : ∀ᵐ u : ↥s → ℝ, u + c ∉ LinearMap.range A := by
    have hz : ∀ᵐ u : ↥s → ℝ, u ∉ LinearMap.range A :=
      compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume _ hn)
    exact (measurePreserving_add_right volume c).quasiMeasurePreserving.ae hz
  filter_upwards [marks_marginal s ha] with w hw
  intro y hy
  exfalso
  apply hw
  refine ⟨(m+1:ℝ) • y,funext fun i => ?_⟩
  change L ((m+1:ℝ) • y) (p i) = w i + (m+1:ℝ)
  rw [L_smul,hy _ i.property,offset_scale,add_comm]

lemma simple_ae (p : Family d) : ∀ᵐ w ∂markLaw, SimpleMarks p w := by
  filter_upwards [marks_injective,marks_bounds,
    ae_all_iff.mpr fun m => ae_all_iff.mpr (marks_count p m)] with w hi hb hc
  exact ⟨hi,hb,hc⟩

end Hyp
