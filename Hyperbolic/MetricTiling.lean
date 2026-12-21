module

public import Hyperbolic.MetricGlobal
public import Hyperbolic.Decomposition

/-! In the deterministic part of the covering theorem one can use
metric volume throughout, with an arbitrary index type for the family. -/

@[expose] public section

noncomputable section
open Set Metric Real MeasureTheory
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {q b : ℝ} {p : X d} {f : Frame d} {P U : Simplex d}

def assignedRatio (f : Frame d) (b : ℝ) (P : Simplex d) :=
  (∑ i, volumeOf f {x | x.val ∈ link P i ∧ L x.val (P i) ≤ b}) /
    volumeOf f (simplexOf f P)

theorem assigned_ratio (hp : Point p) (hf : Adapted f p)
    (h : Shape P q) (hb : 0 < b) : assignedRatio f b P = localDensity b P := by
  have he (i) : volumeOf f {x | x.val ∈ link P i ∧ L x.val (P i) ≤ b} =
      kleinVolume f (sector b P i) := by
    refine volumeOf_cone hp hf (sector_homogeneous _ _ _) (fun x => ?_)
    exact and_congr Iff.rfl (member_point x.point (h.future i) (h.all i i) hb).symm
  have hs (i) := klein_mass hp hf (sector_meas b P i) (sector_homogeneous b P i)
  simp only [assignedRatio,he,volumeOf_simplex hp hf h,localDensity,hs,
    klein_mass hp hf (rays_meas P) (rays_homogeneous P),← Finset.mul_sum,div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (radial_pos d)).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_mul_mul_comm,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (radial_pos d)).ne'
      ENNReal.ofReal_ne_top,one_mul]

def MetricDecomposition {ι : Type*} (f : Frame d) (v : ι → X d)
    (q b : ℝ) (U : Simplex d) (A : Idx d → Set (HyperPoint d)) :=
  ∃ (e : ℕ ≃ ι) (S : Set (Simplex d)), Tiling (v ∘ e) b U S ∧
    ∀ P ∈ S, Shape P q ∧ intersectionDensity f U A ≤ assignedRatio f b P

theorem GeometricCover.metric_decomposition {ι : Type*} {v : ι → X d}
    (h : GeometricCover q b v) (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hU : Shape U q)
    (hu : SimplexInequality q b U)
    {A : Idx d → Set (HyperPoint d)} (ha : ∀ i x, x ∈ A i ↔ L x.val (U i) ≤ b) :
    MetricDecomposition f v q b U A := by
  obtain ⟨e,he⟩ := h.listing hd hq hb
  obtain ⟨w,hw⟩ := (simple_ae (v ∘ e)).exists
  have hb' := zero_lt_one.trans_le hb
  have hh := he.tiling hq hb' hu hw
  refine ⟨e,_,hh,fun T hT => ?_⟩
  obtain ⟨I,hI⟩ := hT
  have hs := hI.cols.shape he hq
  refine ⟨hs,?_⟩
  rw [density_of_members hp hf hU hb' ha,← klein_density hd hp hf hU,assigned_ratio hp hf hs hb']
  exact hh.comparison T ⟨I,hI⟩

variable {ι : Type*}

theorem metric_ball_decomposition (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    {r : ℝ} (hr : 0 < r) (v : ι → HyperPoint d)
    (h : MetricCover (fun i => closedBall (v i) r)) (hU : FiniteVerts U)
    (hu : RegularAtRadius hU r) :
    MetricDecomposition f (fun i => (v i).val) 1 (cosh r) U
      (fun i => closedBall (vertex hU i) r) := by
  exact ((metric_ball_cover v hr.le).mp h).metric_decomposition hd hp hf (.inr rfl)
    (one_le_cosh r) hU.shape (finite_sectors hd hr hU ((circumradius hd hU hr).mp hu))
    (fun i x => (closed_ball (vertex hU i) x hr.le).trans (by rw [L_comm];rfl))

theorem metric_horo_decomposition (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (A : ι → Set (HyperPoint d)) (ha : ∀ i, MetricHoroball (A i)) (h : MetricCover A)
    (hU : IdealVerts U) (hu : IdealReference U) :
    ∃ v : ι → X d, (∀ i, Lightlike (v i) ∧ horoball (v i) = A i) ∧
      MetricDecomposition f v 0 1 U (fun i => horoball (U i)) := by
  obtain ⟨v,hv,hg⟩ := metric_horoball_cover A ha
  exact ⟨v,hv,(hg.mp h).metric_decomposition hd hp hf (.inl rfl) le_rfl hU.shape
    (ideal_sectors hd hU ((ideal_reference hd hU).mp hu)) (fun _ _ => Iff.rfl)⟩

#print axioms metric_ball_decomposition
#print axioms metric_horo_decomposition
end Hyp
