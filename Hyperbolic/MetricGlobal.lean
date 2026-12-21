module

public import Hyperbolic.ClosedVolume
public import Hyperbolic.MetricConfigurations

/-! The invariant comparison in metric terms, including the actual
volumes of intersections with all d+1 reference members. -/

@[expose] public section

noncomputable section
open Real Set Metric MeasureTheory
namespace Hyp
variable {d : ℕ} {P : Simplex d}

theorem ideal_reference (hd : 2 ≤ d) (h : IdealVerts P) :
    IdealReference P ↔ Regular P (idealEdge d) := by
  constructor
  · rintro ⟨⟨c,hc⟩,z,hz⟩
    have he := centre_parameter h.shape hc z.point hz
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have he' : c = idealEdge d := by
      apply mul_left_cancel₀ hd'.ne'
      linarith [idealEdge_eq hd]
    rwa [← he']
  intro hc
  obtain ⟨z,hz,he,_⟩ := regular_centre h.shape hc zero_lt_one (idealEdge_eq hd)
  exact ⟨⟨_,hc⟩,⟨z,hz⟩,he⟩

theorem metric_global_bound : MetricGlobalBound := by
  intro d hd p f hp hf ρ hρ hi o
  have hm := (metric_invariant_iff hd).mp hi
  constructor
  · intro r hr h U hU hu
    have hc := h.mono fun _ hx => (ball_config_iff hr.le).mp hx
    rw [density_of_members hp hf hU.shape (cosh_pos r)
      (fun i x => (closed_ball (vertex hU i) x hr.le).trans (by rw [L_comm];rfl))]
    refine ((global_bound d hd p f hp hf).1 r hr U hU
      ((circumradius hd hU hr).mp hu) ρ hm hc o.val o.point).trans_eq ?_
    exact lintegral_congr_ae (h.mono fun _ hx => (ball_config_count hx hr.le o).symm)
  intro h U hU hu
  have hc := h.mono fun _ hx => horo_config_iff.mp hx
  rw [density_of_members hp hf hU.shape zero_lt_one (A := fun i => horoball (U i))
    (fun _ _ => Iff.rfl)]
  refine ((global_bound d hd p f hp hf).2 U hU
    ((ideal_reference hd hU).mp hu) ρ hm hc o.val o.point).trans_eq ?_
  exact lintegral_congr_ae (h.mono fun _ hx => (horo_config_count hx o).symm)

#print axioms metric_global_bound
end Hyp
