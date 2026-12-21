module

public import Hyperbolic.KleinHull

/-! All positive linear coefficients correspond to the ordinary interior
of the convex hull in the Klein chart. -/

@[expose] public section

noncomputable section
open Set Filter Topology Real
namespace Hyp
variable {d : ℕ} {p : X d} {f : Frame d} {P : Simplex d} {q : ℝ}

lemma chart_open (f : Frame d) (P : Simplex d) :
    IsOpen {z | f (1,z) ∈ rays P} := by
  have hc : Continuous (fun z : Spatial d => f (1,z)) :=
    f.toLinearMap.continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id)
  refine IsOpen.preimage hc ?_
  simp only [rays,ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (coord_cont P i))

theorem klein_interior (hp : Point p) (hf : Adapted f p) (h : Shape P q) :
    interior (convexHull ℝ (range (fun i => projectTo f (P i)))) =
      {z | f (1,z) ∈ rays P} := by
  rw [klein_hull hp hf h]
  refine le_antisymm ?_ (interior_maximal (fun _ hz i => (hz i).le) (chart_open f P))
  intro z hz i
  let w := projectTo f (P i)
  let g := fun t : ℝ => z + t • (z-w)
  have ht : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have hc : Continuous g := by unfold g; fun_prop
    simpa [g] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨t,hpos,hz'⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0) (a := (0:ℝ))).and
    (ht.eventually (mem_interior_iff_mem_nhds.mp hz))).exists
  have hpos' : 0 < t := hpos
  have h1 := point_pair_pos hp (h.future i) (h.all i i)
  have hw : f (1,w) = (L p (P i))⁻¹ • P i := projected hf h1
  have he : ((1:ℝ),g t) = (1,z) + t • (((1:ℝ),z) - (1,w)) :=
    Prod.ext (by simp) rfl
  have hc : 0 ≤ P.repr (f (1,g t)) i := hz' i
  rw [he,map_add,map_smul,map_sub,hw,map_add,map_smul,map_sub,map_smul,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,P.repr_self_apply,ite_eq_left rfl,mul_one] at hc
  by_contra! hn
  nlinarith [inv_pos.mpr h1]

#print axioms klein_interior
end Hyp
