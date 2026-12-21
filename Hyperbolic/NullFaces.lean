module

public import Hyperbolic.TransportMean
public import Hyperbolic.StabilityStatement

/-! Under an invariant law a fixed point almost surely avoids the walls
of all simplices drawn from the countable set of columns. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {p : Family d} {o x : X d} {ρ : Measure (Family d)} {w : Marks}
  {P U : Simplex d} {q b : ℝ}

def OffWalls (p : Family d) (o : X d) :=
  ∀ I : Tuple d, ∀ P, Columns p I P → ∀ i, P.repr o i ≠ 0

lemma off_meas {α : Type*} [MeasurableSpace α] {u : α → Family d} {v : α → X d}
    (hu : Measurable u) (hv : Measurable v) : MeasurableSet {z | OffWalls (u z) (v z)} := by
  have h (z) : OffWalls (u z) (v z) ↔
      ∀ I : Tuple d, (columnsMat (u z) I).det = 0 ∨ ∀ i, coordAt (u z) I (v z) i ≠ 0 := by
    refine ⟨fun ht I => or_iff_not_imp_left.mpr fun hd => ?_,fun ht I P hc i => ?_⟩
    · obtain ⟨P,hP⟩ := basis_of_det hd
      exact fun i => by rw [hP.coord]; exact ht I P hP i
    rw [← hc.coord]
    exact (ht I).resolve_left hc.det_ne i
  simp only [h,ofPred_forall,ofPred_or]
  exact MeasurableSet.iInter fun I =>
    (measurableSet_eq_fun ((columns_cont _).matrix_det.measurable.comp hu)
      measurable_const).union (MeasurableSet.iInter fun i =>
        (measurableSet_eq_fun (coord_meas hu I hv i) measurable_const).compl)

lemma OffWalls.move (h : OffWalls p o) (e : X d ≃ₗ[ℝ] X d) :
    OffWalls (e ∘ p) (e o) := by
  intro I P hc i
  have hp : Columns p I (P.map e.symm) := fun j => by rw [Module.Basis.map_apply,hc j]; simp
  have hn := h I _ hp i
  rwa [show (P.map e.symm).repr o = P.repr (e o) from rfl] at hn

lemma OffWalls.reindex (h : OffWalls p o) (σ : Equiv.Perm ℕ) :
    OffWalls (p ∘ σ) o := fun I P hc => h (σ ∘ I) P hc

lemma OffWalls.scale (h : OffWalls p o) {a : ℝ} (ha : 0 < a) :
    OffWalls p (a • o) := by
  intro I P hc i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact mul_ne_zero ha.ne' (h I P hc i)

def wall (o : X d) (p : Family d) := if OffWalls p o then (0:ℝ≥0∞) else 1

lemma wall_meas {α : Type*} [MeasurableSpace α] {u : α → Family d} {v : α → X d}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun z => wall (v z) (u z) :=
  Measurable.ite (off_meas hu hv) measurable_const measurable_const

lemma no_wall [IsProbabilityMeasure ρ] (hd : 2 ≤ d) (hU : Shape U q) (hi : Invariant ρ)
    (ho : Point o) : ∀ᵐ p ∂ρ, OffWalls p o := by
  have hm : Measurable (Function.uncurry fun x p => wall x p : X d × Family d → ℝ≥0∞) :=
    wall_meas measurable_snd measurable_fst
  have he : (∫⁻ x, ∫⁻ p, wall x p ∂ρ ∂coneMeasure d) = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine Eq.trans ?_ (show (∫⁻ _ : Family d, (0:ℝ≥0∞) ∂ρ) = 0 by simp)
    apply lintegral_congr
    intro p
    refine (lintegral_eq_zero_iff (wall_meas measurable_const measurable_id)).mpr ?_
    filter_upwards [generic_ae p] with x hx
    exact ite_eq_left (show OffWalls p x from fun _ _ hc => hx.coord_ne hc)
  have ha := (lintegral_eq_zero_iff hm.lintegral_prod_right').mp he
  obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hU.rays_pos hd).ne'
    (ae_restrict_of_ae ha)
  have hf := hU.rays_future hd hx
  obtain ⟨e,he,hin,heo⟩ := swap_points (normed_point hf) ho
  have hp (p : Family d) (σ : Equiv.Perm ℕ) : wall o (p ∘ σ) = wall o p := by
    have hh : OffWalls (p ∘ σ) o ↔ OffWalls p o :=
      ⟨fun h => by simpa [Function.comp_def] using h.reindex σ.symm,fun h => h.reindex σ⟩
    simp only [wall,hh]
  have hs := hi e he (wall o) (wall_meas measurable_id measurable_const) hp
  have hx0 : (∫⁻ p, wall x p ∂ρ) = 0 := hx'
  have ha' := (lintegral_eq_zero_iff (wall_meas measurable_id measurable_const)).mp hx0
  have hn : (∫⁻ p, wall o p ∂ρ) = 0 := by
    rw [← hs]
    refine Eq.trans ?_ (show (∫⁻ _ : Family d, (0:ℝ≥0∞) ∂ρ) = 0 by simp)
    apply lintegral_congr_ae
    filter_upwards [ha'] with p h
    have h' : OffWalls p x := by simpa [wall] using h
    rw [← heo]
    exact ite_eq_left ((h'.scale (inv_pos.mpr (sqrt_pos.mpr hf.2))).move e)
  have h := (lintegral_eq_zero_iff (wall_meas measurable_id measurable_const)).mp hn
  exact h.mono fun p hp => by simpa [wall] using hp

end Hyp
