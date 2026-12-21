module

public import Hyperbolic.Rays

/-! Horoballs as closed sublevels of Busemann functions. -/

@[expose] public section

noncomputable section
open Real Metric Filter Topology Set
namespace Hyp
variable {d : ℕ} {γ : ℝ → HyperPoint d} {y v : X d}

/-- Allow arbitrary real Busemann levels on arbitrary unit speed rays.
Only the restriction of γ to nonnegative times is used. -/
def MetricHoroball (A : Set (HyperPoint d)) :=
  ∃ (γ : ℝ → HyperPoint d) (c : ℝ), UnitSpeedRay γ ∧
    ∀ x, x ∈ A ↔ ∃ a : ℝ, Tendsto (fun t => dist x (γ t) - t) atTop (𝓝 a) ∧ a ≤ c

lemma exp_distance (x u : HyperPoint d) (t : ℝ) :
    exp (dist x u - t) = 2 * exp (-t) * L x.val u.val - exp (-dist x u - t) := by
  rw [← cosh_hyperDist x.point u.point,← point_dist,cosh_eq,sub_eq_add_neg,exp_add,
    sub_eq_add_neg (-dist x u) t,exp_add]
  ring

lemma exp_ray (x : HyperPoint d) (t : ℝ) (y v : X d) :
    2 * exp (-t) * L x.val (geodesic y v t) =
      L x.val v + exp (-t)^2 * (2*L x.val y - L x.val v) := by
  rw [geodesic,L_add_right,L_smul_right,L_smul_right,Real.sinh_eq]
  have he : exp (-t) * exp t = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linear_combination L x.val v * he

theorem busemann_limit (x : HyperPoint d) (h : RayData y v)
    (he : ∀ t : ℝ, 0 ≤ t → (γ t).val = geodesic y v t) :
    Tendsto (fun t => dist x (γ t) - t) atTop (𝓝 (log (L x.val v))) := by
  have hz : Tendsto (fun t => exp (-dist x (γ t) - t)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => (exp_pos _).le) _ tendsto_exp_neg_atTop_nhds_zero
    intro t
    exact exp_le_exp.mpr (by linarith [dist_nonneg (x := x) (y := γ t)])
  have hl : Tendsto (fun t => exp (dist x (γ t) - t)) atTop (𝓝 (L x.val v)) := by
    have hh : Tendsto (fun t : ℝ =>
        (L x.val v + exp (-t)^2 * (2*L x.val y - L x.val v)) - exp (-dist x (γ t) - t))
        atTop (𝓝 (L x.val v)) := by
      simpa using ((tendsto_const_nhds (x := L x.val v)).add
        ((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul_const (2*L x.val y - L x.val v))).sub hz
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [exp_distance,he _ ht,exp_ray]
  have hp := point_pair_pos x.point h.light.1 h.light.2.ge
  simpa only [log_exp] using hl.log hp.ne'

theorem horoball_iff (A : Set (HyperPoint d)) :
    MetricHoroball A ↔ ∃ v, Lightlike v ∧ ∀ x : HyperPoint d, x ∈ A ↔ L x.val v ≤ 1 := by
  constructor
  · rintro ⟨γ,c,hg,h⟩
    obtain ⟨v,hv,he⟩ := hg.recover
    refine ⟨(exp c)⁻¹ • v,⟨?_,?_⟩,fun x => ?_⟩
    · rw [time_smul]; exact mul_pos (inv_pos.mpr (exp_pos c)) hv.light.1
    · rw [L_smul,L_smul_right,hv.light.2,mul_zero,mul_zero]
    have hp := point_pair_pos x.point hv.light.1 hv.light.2.ge
    have hl := busemann_limit x hv he
    rw [L_smul_right,inv_mul_le_iff₀ (exp_pos c),mul_one,← log_le_iff_le_exp hp,h]
    exact ⟨fun ⟨_,ha,hle⟩ => (tendsto_nhds_unique hl ha).trans_le hle,
      fun hle => ⟨_,hl,hle⟩⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨y,hy⟩ := hv.origin
  refine ⟨hy.curve,0,hy.is_ray,fun x => ?_⟩
  have hl := busemann_limit (γ := hy.curve) x hy (fun _ _ => rfl)
  have hp := point_pair_pos x.point hv.1 hv.2.ge
  have hc : log (L x.val v) ≤ 0 ↔ L x.val v ≤ 1 := by rw [log_le_iff_le_exp hp, exp_zero]
  rw [h,← hc]
  exact ⟨fun hle => ⟨_,hl,hle⟩,fun ⟨_,ha,hle⟩ => (tendsto_nhds_unique hl ha).trans_le hle⟩

#print axioms horoball_iff
end Hyp
