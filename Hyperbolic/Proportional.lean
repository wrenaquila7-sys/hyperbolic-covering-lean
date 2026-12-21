module

public import Hyperbolic.Profile
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Every link has the same angular profile up to a positive scalar. -/

@[expose] public section

noncomputable section
open MeasureTheory MeasurableSpace Set Real
open scoped ENNReal
namespace Hyp

lemma measure_ext_cut {ν ρ : Measure (ℝ × ℝ)}
    (hf : ∀ a b, ν (cut a b) ≠ ∞) (he : ∀ a b, ν (cut a b) = ρ (cut a b)) :
    ν = ρ := by
  let C : Set (Set ℝ) := range Iic
  have hs : IsCountablySpanning C := by
    refine ⟨fun n => Iic (n:ℝ),fun n => ⟨n,rfl⟩,eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have hg : generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).symm
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) C C) (fun n => cut n n)
    (generateFrom_eq_prod hg hg hs hs).symm (isPiSystem_Iic.prod isPiSystem_Iic)
    ?_ (fun n => ⟨_,⟨(n:ℝ),rfl⟩,_,⟨(n:ℝ),rfl⟩,rfl⟩) (fun _ => hf _ _) ?_
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (max x.1 x.2)
    exact mem_iUnion.mpr ⟨n,(le_max_left _ _).trans hn.le,(le_max_right _ _).trans hn.le⟩
  · rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    exact he a b

variable {d : ℕ} {P U : Simplex d}

lemma unitMass_ne (hd : 2 ≤ d) (h : FiniteVerts P) (i) : unitMass P i ≠ 0 := by
  intro hz
  have he : profile P i = 0 := by
    apply measure_ext_cut (profile_finite hd h i)
    intro a b
    rw [FunLike.coe_zero,Pi.zero_apply]
    by_cases hab : 0 < a ∧ 0 < b
    · have hh := profile_scale h i hab.1 (sqrt_pos.mpr hab.2)
      rwa [sq_sqrt hab.2.le,hz,mul_zero] at hh
    exact profile_zero hd h i hab
  have hh := angle_mass hd h i
  rw [he,lintegral_zero_measure] at hh
  exact (ENNReal.ofReal_pos.mpr (mul_pos (radial_pos _) (angle_pos hd h i))).ne hh

theorem proportional (hd : 2 ≤ d) (h : FiniteVerts P) (h' : FiniteVerts U)
    (i j : Idx d) : ∃ c : ℝ≥0∞, profile P i = c • profile U j := by
  let c := unitMass P i / unitMass U j
  have hc : c * unitMass U j = unitMass P i :=
    ENNReal.div_mul_cancel (unitMass_ne hd h' j) (profile_finite hd h' j 1 1)
  refine ⟨c,measure_ext_cut (profile_finite hd h i) ?_⟩
  intro a b
  rw [smul_apply,smul_eq_mul]
  by_cases hab : 0 < a ∧ 0 < b
  · have h1 := profile_scale h i hab.1 (sqrt_pos.mpr hab.2)
    have h2 := profile_scale h' j hab.1 (sqrt_pos.mpr hab.2)
    rw [sq_sqrt hab.2.le] at h1 h2
    rw [h1,h2,mul_left_comm c,hc]
  rw [profile_zero hd h i hab,profile_zero hd h' j hab,mul_zero]

end Hyp
