module

public import Hyperbolic.Means
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Transport from the unit interval to any strictly positive continuous
density on a compact interval. The derivative formula is only needed in
the interior. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Hyp

def primitive (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in a..x, f t

variable {a b : ℝ} {f : ℝ → ℝ}

lemma primitive_deriv (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive a f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma primitive_mono (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    StrictMono (primitive a f) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(primitive_deriv (a := a) hf x).deriv]
  exact hp x

lemma primitive_end (hab : a ≤ b) (f : ℝ → ℝ) :
    primitive a f b = ∫ x in Icc a b, f x := by
  rw [primitive, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma mass_pos (hab : a < b) (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ x in Icc a b, f x := by
  have h := primitive_mono (a := a) hf hp hab
  rw [primitive_end hab.le] at h
  simpa only [primitive, intervalIntegral.integral_same] using h

theorem quantile (hab : a < b) (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ q : ℝ → ℝ, ContinuousOn q (Icc 0 1) ∧ q 0 = a ∧ q 1 = b ∧
      MapsTo q (Icc 0 1) (Icc a b) ∧
      ∀ u ∈ Ioo 0 1, HasDerivAt q ((∫ x in Icc a b, f x) / f (q u)) u := by
  let F := primitive a f
  let m := ∫ x in Icc a b, f x
  have hm : 0 < m := mass_pos hab hf hp
  have hF : StrictMono F := primitive_mono hf hp
  have hc : Continuous F := continuous_iff_continuousAt.mpr
    fun x => (primitive_deriv hf x).continuousAt
  have ha : F a = 0 := intervalIntegral.integral_same
  have hb : F b = m := primitive_end hab.le f
  let q := fun u => Function.invFun F (u * m)
  have hq (u : ℝ) (hu : u ∈ Icc 0 1) : F (q u) = u * m := by
    apply Function.invFun_eq
    have hi : u * m ∈ Icc (F a) (F b) := by
      rw [ha,hb]
      exact ⟨mul_nonneg hu.1 hm.le, mul_le_of_le_one_left hm.le hu.2⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab.le hc.continuousOn hi
    exact ⟨x,hx⟩
  have hcont : ContinuousOn q (Icc 0 1) := by
    intro u hu
    have ht : Tendsto (fun v => v * m) (𝓝[Icc 0 1] u) (𝓝 (u * m)) :=
      (continuous_id.mul continuous_const).continuousWithinAt
    apply tendsto_order.mpr
    constructor
    · intro x hx
      have h := hF hx
      rw [hq u hu] at h
      filter_upwards [ht.eventually (eventually_gt_nhds h), self_mem_nhdsWithin] with v hv hv'
      exact hF.lt_iff_lt.mp (by rw [hq v hv']; exact hv)
    · intro x hx
      have h := hF hx
      rw [hq u hu] at h
      filter_upwards [ht.eventually (eventually_lt_nhds h), self_mem_nhdsWithin] with v hv hv'
      exact hF.lt_iff_lt.mp (by rw [hq v hv']; exact hv)
  refine ⟨q,hcont,hF.injective ?_,hF.injective ?_,?_,?_⟩
  · rw [hq 0 (left_mem_Icc.mpr zero_le_one), zero_mul, ha]
  · rw [hq 1 (right_mem_Icc.mpr zero_le_one), one_mul, hb]
  · intro u hu
    refine ⟨hF.le_iff_le.mp ?_, hF.le_iff_le.mp ?_⟩
    · rw [ha, hq u hu]; exact mul_nonneg hu.1 hm.le
    · rw [hb, hq u hu]; exact mul_le_of_le_one_left hm.le hu.2
  · intro u hu
    have hn : Icc (0:ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    have ht : HasDerivAt (fun v : ℝ => v*m) m u := by
      simpa only [one_mul] using (hasDerivAt_id' u).mul_const m
    exact HasDerivAt.of_comp_left (hcont.continuousAt hn) (primitive_deriv hf (q u))
      ht (hp _).ne' (eventually_of_mem hn fun v hv => hq v hv)

end Hyp
