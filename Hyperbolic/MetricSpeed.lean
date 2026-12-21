module

public import Hyperbolic.KleinMetric
public import Hyperbolic.HyperDistance
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Recover the tangent metric directly from the metric distance. -/

@[expose] public section

noncomputable section
open Real Filter Topology
namespace Hyp
variable {d : ℕ} {x y : X d}

def chord (v : X d) := √(-L v v)

lemma chord_cont : Continuous (chord (d := d)) := diagonal_cont.neg.sqrt

lemma chord_scale (v : X d) (a : ℝ) : chord (a • v) = |a| * chord v := by
  unfold chord
  rw [L_smul,L_smul_right,← mul_assoc,← sq,← mul_neg,
    sqrt_mul (sq_nonneg a),sqrt_sq_eq_abs]

lemma chord_half (hx : Point x) (hy : Point y) :
    chord (y-x) / 2 = sinh (hyperDist y x / 2) := by
  let t := hyperDist y x / 2
  have ht : 0 ≤ t := div_nonneg (hyperDist_nonneg hy hx) (by norm_num)
  have ht' : 2*t = hyperDist y x := by unfold t; ring
  have hc : cosh t^2 + sinh t^2 = L y x := by
    rw [← cosh_two_mul,ht',cosh_hyperDist hy hx]
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  change √(-L (y-x) (y-x)) = sinh t * 2
  rw [L_sub,L_sub_right,L_sub_right,hy.2,hx.2,L_comm x y]
  have hp := sinh_nonneg_iff.mpr ht
  exact (sqrt_eq_iff_eq_sq (by nlinarith [hy.one_le hx]) (by positivity)).mpr
    (by nlinarith [cosh_sq_sub_sinh_sq t])

lemma chord_dist (hx : Point x) (hy : Point y) :
    hyperDist y x = dslope arsinh 0 (chord (y-x)/2) * chord (y-x) := by
  have h := sub_smul_dslope arsinh 0 (chord (y-x)/2)
  rw [sub_zero,smul_eq_mul,arsinh_zero,sub_zero,chord_half hx hy,arsinh_sinh] at h
  rw [chord_half hx hy]
  have he := chord_half hx hy
  rw [← he] at h ⊢
  linarith

theorem metric_speed {g : ℝ → X d} {v : X d} (hd : HasDerivAt g v 0)
    (hp : ∀ᶠ t in 𝓝 (0:ℝ), Point (g t)) :
    Tendsto (fun t => hyperDist (g t) (g 0) / |t|) (𝓝[≠] (0:ℝ)) (𝓝 (chord v)) := by
  have hc : Tendsto (fun t => chord (g t - g 0) / 2) (𝓝 (0:ℝ)) (𝓝 0) := by
    have hz : chord (0 : X d) = 0 := by simp [chord,L,time]
    simpa [Function.comp_def,hz] using
      ((chord_cont.tendsto _).comp (hd.continuousAt.tendsto.sub_const (g 0))).div_const 2
  have hs : Tendsto (fun t => dslope arsinh 0 (chord (g t - g 0) / 2)) (𝓝 (0:ℝ)) (𝓝 1) := by
    have hh := continuousAt_dslope_same.mpr (hasDerivAt_arsinh 0).differentiableAt
    simpa [dslope_same,(hasDerivAt_arsinh 0).deriv,Function.comp_def] using hh.tendsto.comp hc
  have hv : Tendsto (fun t => chord (t⁻¹ • (g t - g 0))) (𝓝[≠] (0:ℝ)) (𝓝 (chord v)) := by
    simpa [Function.comp_def] using (chord_cont.tendsto _).comp hd.tendsto_slope_zero
  have he := (hs.mono_left nhdsWithin_le_nhds).mul hv
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
  rw [chord_scale,abs_inv,chord_dist hp.self_of_nhds ht]
  ring

end Hyp
