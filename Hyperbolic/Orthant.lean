module

public import Hyperbolic.Prekopa
public import Hyperbolic.Permutation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Product Lebesgue measure on the positive orthant. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace Hyp

variable {n d : ℕ}

def orth (n : ℕ) : Set (Vec n) := rect n (Ioi 0)
def μ (n : ℕ) : Measure (Vec n) := volume.restrict (orth n)

lemma mem_orth {x : Vec n} : x ∈ orth n ↔ ∀ i, 0 < x i := by
  simp [orth,rect,Set.mem_pi]

lemma open_orth (n : ℕ) : IsOpen (orth n) :=
  isOpen_set_pi (finite_univ) fun _ _ => isOpen_Ioi

lemma pos_ae (n : ℕ) : ∀ᵐ x ∂μ n, ∀ i, 0 < x i :=
  (ae_restrict_mem (open_orth n).measurableSet).mono (fun _ hx => mem_orth.mp hx)

lemma mu_prod (n : ℕ) :
    μ n = Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi 0)) :=
  rect_measure n _

instance (n : ℕ) : SigmaFinite (μ n) := by unfold μ; infer_instance

instance (n : ℕ) : NeZero (μ n) := by
  have : NeZero (volume (orth n)) :=
    ⟨((open_orth n).measure_pos volume ⟨fun _ => 1,mem_orth.mpr fun _ => zero_lt_one⟩).ne'⟩
  unfold μ
  infer_instance

lemma strict_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [NeZero ν]
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ᵐ x ∂ν, f x < g x) :
    (∫ x, f x ∂ν) < ∫ x, g x ∂ν := by
  by_contra! hle
  have he := le_antisymm (integral_mono_ae hf hg (h.mono fun _ hx => hx.le)) hle
  have hz : ∫ x, g x - f x ∂ν = 0 := by rw [integral_sub hg hf,he,sub_self]
  have heq := (integral_eq_zero_iff_of_nonneg_ae
    (h.mono fun _ hx => sub_nonneg.mpr hx.le) (hg.sub hf)).mp hz
  obtain ⟨x,hx,h0⟩ := (h.and heq).exists
  exact (sub_pos.mpr hx).ne' h0

def permute (σ : Equiv.Perm (Fin n)) : Vec n ≃ᵐ Vec n :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ

lemma permute_apply (σ : Equiv.Perm (Fin n)) (t : Vec n) (i : Fin n) :
    permute σ t (σ i) = t i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ t i

lemma permute_measure (σ : Equiv.Perm (Fin n)) (s : Set ℝ) :
    MeasurePreserving (permute σ) (volume.restrict (rect n s)) (volume.restrict (rect n s)) := by
  rw [rect_measure]
  exact measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure ℝ).restrict s) σ

def box (n m : ℕ) := rect n (Icc (1 / ((m:ℝ)+1)) ((m:ℝ)+2))

lemma box_mono (n : ℕ) : Monotone (box n) := by
  intro i j hij x hx k hk
  have he : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h := hx k hk
  exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) h.1,
    h.2.trans (by linarith)⟩

lemma box_union (n : ℕ) : ⋃ m, box n m = orth n := by
  ext x
  rw [mem_iUnion,mem_orth]
  constructor
  · rintro ⟨m,hm⟩ i
    exact lt_of_lt_of_le (by positivity) (hm i trivial).1
  intro hx
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i, x i ∈ Icc (1 / ((m:ℝ)+1)) ((m:ℝ)+2) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (eventually_lt_nhds (hx i)), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (x i))] with m hm hm'
    exact ⟨hm.le,by linarith⟩
  obtain ⟨m,hm⟩ := hh.exists
  exact ⟨m,fun i _ => hm i⟩

lemma box_limit {f : Vec n → ℝ} (hf : Integrable f (μ n)) :
    Tendsto (fun m => ∫ x in box n m, f x) atTop (𝓝 (∫ x, f x ∂μ n)) := by
  have hi : IntegrableOn f (⋃ m, box n m) := by rw [box_union]; exact hf
  have h := tendsto_setIntegral_of_monotone (s := box n)
    (fun m => (rect_compact n _ _).measurableSet) (box_mono n) hi
  rw [box_union] at h
  exact h

end Hyp
