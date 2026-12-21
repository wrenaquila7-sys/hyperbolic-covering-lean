module

public import Hyperbolic.HyperDistance

/-! Geodesic rays and their lightlike directions. Values of a ray at
negative times are immaterial. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp
variable {d : ℕ} {v y : X d}

def Lightlike (v : X d) := 0 < time v ∧ L v v = 0

def UnitSpeedRay (γ : ℝ → HyperPoint d) :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (γ s) (γ t) = |s-t|

structure RayData (y v : X d) : Prop where
  point : Point y
  light : Lightlike v
  pairing : L y v = 1

lemma Lightlike.origin (h : Lightlike v) : ∃ y, RayData y v := by
  let T := time v
  have ht : 0 < T := h.1
  let y := T⁻¹ • axis d + ((1 - (T⁻¹)^2)/2) • v
  have he : time y = (T + T⁻¹)/2 := by
    unfold y
    rw [time_add,time_smul,time_smul,axis_time]
    change T⁻¹ * 1 + (1 - (T⁻¹)^2)/2 * T = _
    field_simp; ring
  have hp : L y v = 1 := by
    unfold y
    rw [L_add,L_smul,L_smul,axis_pair,h.2,mul_zero,add_zero]
    exact inv_mul_cancel₀ ht.ne'
  refine ⟨y,⟨by rw [he]; positivity,?_⟩,h,hp⟩
  change L y (T⁻¹ • axis d + ((1 - (T⁻¹)^2)/2) • v) = 1
  rw [L_add_right,L_smul_right,L_smul_right,hp,L_comm y,axis_pair,he]
  field_simp; ring

def geodesic (y v : X d) (t : ℝ) := exp (-t) • y + sinh t • v

lemma RayData.gram (h : RayData y v) (s t : ℝ) :
    L (geodesic y v s) (geodesic y v t) = cosh (s-t) := by
  simp only [geodesic,L_add,L_add_right,L_smul,L_smul_right,L_comm v y,
    h.point.2,h.light.2,h.pairing,← Real.cosh_sub_sinh,Real.cosh_sub]
  ring

lemma RayData.unit (h : RayData y v) (t : ℝ) : Point (geodesic y v t) := by
  have hn : L (geodesic y v t) (geodesic y v t) = 1 := by rw [h.gram,sub_self,cosh_zero]
  refine ⟨orientation h.point (zero_lt_one.trans_eq hn.symm) ?_,hn⟩
  rw [geodesic,L_add_right,L_smul_right,L_smul_right,h.point.2,h.pairing,
    ← Real.cosh_sub_sinh,mul_one,mul_one,sub_add_cancel]
  exact cosh_pos _

def RayData.curve (h : RayData y v) (t : ℝ) : HyperPoint d := ⟨_,h.unit t⟩

lemma RayData.distance (h : RayData y v) (s t : ℝ) : dist (h.curve s) (h.curve t) = |s-t| := by
  change arcosh (L (geodesic y v s) (geodesic y v t)) = _
  rw [h.gram,← cosh_abs,arcosh_cosh (abs_nonneg _)]

theorem RayData.is_ray (h : RayData y v) : UnitSpeedRay h.curve :=
  fun s t _ _ => h.distance s t

lemma light_sign (hy : Point y) (hl : L v v = 0) (hp : L y v = 1) : Lightlike v := by
  refine ⟨?_,hl⟩
  rcases lt_trichotomy 0 (time v) with h|h|h
  · exact h
  · have hv : v ≠ 0 := by intro he; rw [he] at hp; simp [L,time] at hp
    exact ((neg_of_time_zero h.symm hv).ne hl).elim
  have hh := point_pair_pos hy (x := (-1:ℝ) • v) (by rw [time_smul];linarith)
    (by rw [L_smul,L_smul_right,hl];norm_num)
  rw [L_smul_right,hp] at hh
  linarith

variable {γ : ℝ → HyperPoint d}

lemma UnitSpeedRay.gram (h : UnitSpeedRay γ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    L (γ s).val (γ t).val = cosh (s-t) := by
  rw [← cosh_hyperDist (γ s).point (γ t).point,← point_dist,h s t hs ht,cosh_abs]

lemma ray_from_pair {a b : X d} (ha : Point a) (hb : Point b) {s : ℝ} (hs' : 0 < s) (h : L a b = cosh s) :
    RayData a ((sinh s)⁻¹ • (b - exp (-s) • a)) := by
  have hs := sinh_pos_iff.mpr hs'
  have hp : L a ((sinh s)⁻¹ • (b - exp (-s) • a)) = 1 := by
    rw [L_smul_right,L_sub_right,L_smul_right,ha.2,h,← Real.cosh_sub_sinh,mul_one,
      sub_sub_cancel,inv_mul_cancel₀ hs.ne']
  refine ⟨ha,light_sign ha ?_ hp,hp⟩
  simp only [L_smul,L_smul_right,L_sub,L_sub_right,L_comm b a,h,ha.2,hb.2,← Real.cosh_sub_sinh]
  have he := cosh_sq_sub_sinh_sq s
  field_simp
  nlinarith

theorem UnitSpeedRay.recover (h : UnitSpeedRay γ) :
    ∃ v, RayData (γ 0).val v ∧ ∀ t, 0 ≤ t → (γ t).val = geodesic (γ 0).val v t := by
  let v := (sinh 1)⁻¹ • ((γ 1).val - exp (-1) • (γ 0).val)
  have hv : RayData (γ 0).val v := ray_from_pair (γ 0).point (γ 1).point zero_lt_one
    (by rw [h.gram _ _ le_rfl zero_le_one,zero_sub,cosh_neg])
  refine ⟨v,hv,fun t ht => ((γ t).point).eq (hv.unit t) ?_⟩
  have he : L (γ t).val v = exp (-t) := by
    unfold v
    rw [L_smul_right,L_sub_right,L_smul_right,h.gram _ _ ht zero_le_one,
      h.gram _ _ ht le_rfl,sub_zero,cosh_sub,← Real.cosh_sub_sinh,← Real.cosh_sub_sinh]
    have hs := sinh_pos_iff.mpr (show (0:ℝ) < 1 by norm_num)
    field_simp; ring
  rw [geodesic,L_add_right,L_smul_right,L_smul_right,he,h.gram _ _ ht le_rfl,sub_zero,
    ← Real.cosh_sub_sinh]
  nlinarith [cosh_sq_sub_sinh_sq t]

end Hyp
