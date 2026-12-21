module

public import Hyperbolic.Busemann
public import Hyperbolic.Exposed

/-! The columns describing finite balls and horoballs are unique. -/

@[expose] public section

noncomputable section
open Set Real Metric
namespace Hyp
variable {d : ℕ} {v w : X d} {r : ℝ}

theorem on_line (x y : HyperPoint d) (hne : x ≠ y) :
    ∃ g : ℝ → HyperPoint d, Isometry g ∧ g 0 = x ∧ g (dist x y) = y := by
  have hs := dist_pos.mpr hne
  have h := ray_from_pair x.point y.point hs (cosh_hyperDist x.point y.point).symm
  refine ⟨h.curve,Isometry.of_dist_eq (fun s t => h.distance s t),HyperPoint.ext ?_,
    HyperPoint.ext ?_⟩
  · simp [RayData.curve,geodesic]
  simp only [RayData.curve,geodesic,smul_inv_smul₀ (sinh_pos_iff.mpr hs).ne',add_sub_cancel]

theorem closed_ball_injective (hr : 0 ≤ r) :
    Function.Injective (fun x : HyperPoint d => closedBall x r) := by
  intro x y he
  by_contra hn
  obtain ⟨g,hg,hx,hy⟩ := on_line x y hn
  have hh : g (-r) ∈ closedBall x r := by
    rw [mem_closedBall,← hx,hg.dist_eq,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg hr]
  change closedBall x r = closedBall y r at he
  rw [he,mem_closedBall,← hy,hg.dist_eq,Real.dist_eq,
    abs_of_nonpos (by linarith [dist_pos.mpr hn])] at hh
  linarith [dist_pos.mpr hn]

def horoball (v : X d) := {x : HyperPoint d | L x.val v ≤ 1}

theorem horoball_injective (hv : Lightlike v) (hw : Lightlike w)
    (he : horoball v = horoball w) : v = w := by
  obtain ⟨a,ha⟩ := hv.origin
  obtain ⟨b,hb⟩ := hw.origin
  rcases causal_alternative hv.1 hv.2.ge hw.1 hw.2.ge with ⟨c,_,hc⟩|hpos
  · have h1 : (⟨a,ha.point⟩ : HyperPoint d) ∈ horoball w := by rw [← he]; exact ha.pairing.le
    change L a w ≤ 1 at h1
    have h2 : (⟨b,hb.point⟩ : HyperPoint d) ∈ horoball v := by rw [he]; exact hb.pairing.le
    change L b v ≤ 1 at h2
    have h3 := hb.pairing
    rw [hc,L_smul_right,ha.pairing,mul_one] at h1
    rw [hc,L_smul_right] at h3
    have h4 : 1 ≤ c := by nlinarith [point_pair_pos hb.point hv.1 hv.2.ge]
    rw [hc,le_antisymm h1 h4,one_smul]
  let t := 2 / L v w
  have ht : 0 < t := by unfold t; positivity
  have hh : ha.curve t ∈ horoball v := by
    change L (geodesic a v t) v ≤ 1
    rw [geodesic,L_add,L_smul,L_smul,ha.pairing,hv.2,mul_zero,add_zero,mul_one,exp_le_one_iff]
    exact neg_nonpos.mpr ht.le
  have hh' : ha.curve t ∈ horoball w := he.subset hh
  change L (geodesic a v t) w ≤ 1 at hh'
  rw [geodesic,L_add,L_smul,L_smul] at hh'
  have hgt := mul_pos (exp_pos (-t)) (point_pair_pos ha.point hw.1 hw.2.ge)
  have hc := mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr ht.le) hpos.le
  have hm : t * L v w = 2 := div_mul_cancel₀ _ hpos.ne'
  linarith

theorem unique_horoball {A : Set (HyperPoint d)} (h : MetricHoroball A) :
    ∃! v, Lightlike v ∧ horoball v = A := by
  obtain ⟨v,hv,he⟩ := (horoball_iff A).mp h
  have he' : horoball v = A := Set.ext fun x => (he x).symm
  exact ⟨v,⟨hv,he'⟩,fun w hw => horoball_injective hw.1 hv (hw.2.trans he'.symm)⟩

#print axioms closed_ball_injective
#print axioms unique_horoball
end Hyp
