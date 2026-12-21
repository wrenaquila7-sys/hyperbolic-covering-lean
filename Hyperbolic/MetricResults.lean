module

public import Hyperbolic.MetricStatement
public import Hyperbolic.ModelVolumes
public import Hyperbolic.Isometries

/-! Transfer to the finite local statement in metric terms. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Metric Real
namespace Hyp
variable {d : ℕ} {p : X d} {P U : Simplex d} {f : Frame d} {q r : ℝ}

theorem metric_volume (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p) (h : Shape P q) :
    (metricVolume f P).toReal = vol P := by
  have he : metricVolume f P = kleinVolume f (rays P) := by
    rw [metricVolume,simplexHull,klein_interior hp hf h,klein_as_metric_volume hf]
    rfl
  rw [he,klein_simplex hd hp hf h,ENNReal.toReal_ofReal (h.vol_pos hd).le]

theorem projected_mem (hp : Point p) (hf : Adapted f p) (h : Shape P q)
    (x : HyperPoint d) : projectTo f x.val ∈ simplexHull f P ↔ x.val ∈ closedRays P := by
  have ht := point_pair_pos hp x.point.1 (zero_le_one.trans_eq x.point.2.symm)
  rw [simplexHull,klein_hull hp hf h,mem_ofPred_eq,projected hf ht]
  simp only [closedRays,mem_ofPred_eq,map_smul,Finsupp.smul_apply,smul_eq_mul,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr ht)]

theorem metric_enclosed (hp : Point p) (hf : Adapted f p) (h : FiniteVerts P) (hr : 0 ≤ r) :
    ContainsSimplex f P r ↔ Common P (cosh r) := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z.val,z.point,(finite_enclosed h (cosh_pos r) z.val).mpr ?_⟩
    intro x hx hx'
    exact (closed_ball z ⟨x,hx⟩ hr).mp (hz _ ((projected_mem hp hf h.shape ⟨x,hx⟩).mpr hx'))
  rintro ⟨z,hz,hc⟩
  exact ⟨⟨z,hz⟩,fun x hx => (closed_ball _ x hr).mpr
    ((finite_enclosed h (cosh_pos r) z).mp hc _ x.point ((projected_mem hp hf h.shape x).mp hx))⟩

lemma metric_congruent (h : FiniteVerts P) (k : FiniteVerts U) :
    Congruent P U ↔ ∃ e : HyperPoint d ≃ᵢ HyperPoint d, ∀ i, e (vertex h i) = vertex k i := by
  constructor
  · rintro ⟨e,he,hv⟩
    exact ⟨he.isometry,fun i => HyperPoint.ext (hv i)⟩
  rintro ⟨g,hg⟩
  apply (congruent_iff h.shape k.shape).mpr
  funext i j
  have hh := isometry_pair g (vertex h i) (vertex h j)
  rw [hg,hg] at hh
  exact hh.symm

lemma cosh_mean (h : FiniteVerts P) : meanCosh h = edgeMean P := by
  have he (i j) : cosh (dist (vertex h i) (vertex h j)) = L (P i) (P j) :=
    cosh_hyperDist (h i) (h j)
  simp only [meanCosh,edgeMean,he]

lemma solid_ratio (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (h : FiniteVerts P) {g : Idx d → Frame d} (hg : ∀ i, Adapted (g i) (P i)) :
    solidRatio f g P = ratio P := by
  simp only [solidRatio,ratio,metric_volume hd hp hf h.shape,geodesic_angle hd (hg _)]

theorem metric_ball_bound : MetricBallBound := by
  intro d hd r hr p f hp hf P U h k hP hU g a hg ha
  have hc := (metric_enclosed hp hf h hr.le).mp hP
  have hu := (circumradius hd k hr).mp hU
  rw [metric_volume hd hp hf h.shape,solid_ratio hd hp hf k ha,solid_ratio hd hp hf h hg,
    cosh_mean h,← metric_congruent h k]
  obtain ⟨hv,hr',he,hm,_⟩ := ball_bound d hd r hr P U h hc k hu
  exact ⟨hv,hr',he,hm,finite_equality hd hr h hc k hu⟩

theorem metric_fixed_mean (hd : 2 ≤ d) (hp : Point p) (hf : Adapted f p)
    (h : FiniteVerts P) (k : FiniteVerts U)
    (hu : ∀ i j, i ≠ j → cosh (dist (vertex k i) (vertex k j)) = meanCosh h)
    {g a : Idx d → Frame d} (hg : ∀ i, Adapted (g i) (P i)) (ha : ∀ i, Adapted (a i) (U i)) :
    solidRatio f a U ≤ solidRatio f g P ∧
    (solidRatio f g P = solidRatio f a U ↔
      ∃ e : HyperPoint d ≃ᵢ HyperPoint d, ∀ i, e (vertex h i) = vertex k i) := by
  have hr : Regular U (edgeMean P) := fun i j hij =>
    (cosh_hyperDist (k i) (k j)).symm.trans ((hu i j hij).trans (cosh_mean h))
  rw [solid_ratio hd hp hf h hg,solid_ratio hd hp hf k ha,← metric_congruent h k,
    ← regular_iff_congruent h.shape k.shape hr]
  exact (fixed_mean d hd P U h k hr).2.2

#print axioms metric_fixed_mean
#print axioms metric_ball_bound
end Hyp
