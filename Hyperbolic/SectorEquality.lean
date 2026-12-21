module

public import Hyperbolic.EqualityStatement
public import Hyperbolic.ClosedSimplex
public import Hyperbolic.Stability

/-! The reference density is finite. The sharp local value characterises
the regular tile, even with the intersection comparison constant. -/

@[expose] public section

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace Hyp
variable {d : ℕ} {P U : Simplex d} {q b c : ℝ}

lemma density_finite (hd : 2 ≤ d) (h : Shape U q) (b : ℝ) : density b U ≠ ∞ := by
  apply ENNReal.div_ne_top _ (h.rays_pos hd).ne'
  exact ENNReal.sum_ne_top.mpr fun _ _ =>
    ne_top_of_le_ne_top (h.rays_finite hd) (measure_mono inter_subset_left)

lemma density_pos (hd : 2 ≤ d) (h : Shape U q) (hb : 0 < b) (hc : Common U b) :
    0 < density b U := by
  have hs : rays U ⊆ ⋃ i, rays U ∩ member b (U i) := by
    intro x hx
    have hf := h.rays_future hd hx
    let t := (√(L x x))⁻¹
    have ht : 0 < t := inv_pos.mpr (sqrt_pos.mpr hf.2)
    obtain ⟨i,hi⟩ := common_covers hc (normed_point hf) ((rays_homogeneous' U x t ht).mpr hx)
    exact mem_iUnion.mpr ⟨i,hx,(member_smul _ _ _ ht).mp
      ((member_point (normed_point hf) (h.future i) (h.all i i) hb).mpr hi)⟩
  have hh := (h.rays_pos hd).trans_le
    ((measure_mono hs).trans (measure_iUnion_fintype_le (coneMeasure d) _))
  exact ENNReal.div_pos hh.ne' (h.rays_finite hd)
where
  rays_homogeneous' (U : Simplex d) (x : X d) (t : ℝ) (ht : 0 < t) :
      t • x ∈ rays U ↔ x ∈ rays U := by
    simp only [rays,mem_ofPred_eq,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left ht]

def SharpSectors (q b c : ℝ) (U : Simplex d) :=
  ∀ P : Simplex d, Shape P q → Common P b →
    (localDensity b P = density b U ↔ Regular P c)

lemma sharp_finite (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (h' : FiniteVerts U)
    (hu : Regular U (edgeAt d r)) : SharpSectors 1 (cosh r) (edgeAt d r) U := by
  intro P h hb
  have hp : FiniteVerts P := fun i => ⟨h.future i,h.diag i⟩
  obtain ⟨_,hpos,hc,_,he⟩ := ball_bound d hd r hr P U hp hb h' hu
  have hqc := (mean_gt_one hd hp).trans_le hc
  have hbc := reference_gap (d := d) hqc (edgeAt_eq hd r)
  obtain ⟨V,hV,hVb,hVr⟩ := regular_at hd hr
  have hUb := ((regular_iff_congruent hV.shape h'.shape hu).mp hVr).common hVb
  have hf := density_finite hd h'.shape (cosh r)
  have hn := (density_pos hd h'.shape (cosh_pos r) hUb).ne'
  let k := sectorFactor (cosh r) U / ENNReal.ofReal (radial d)
  have hk : density (cosh r) U = k * ENNReal.ofReal (ratio U) :=
    (local_eq_density h'.shape hu hqc hbc).symm.trans (finite_density hd h' h' _)
  have h0 : k ≠ 0 := by intro hz; rw [hk,hz,zero_mul] at hn;exact hn rfl
  have ht : k ≠ ∞ := by
    intro hz
    rw [hk,hz,ENNReal.top_mul (ENNReal.ofReal_pos.mpr hpos).ne'] at hf
    exact hf rfl
  rw [hk,finite_density hd hp h',ENNReal.mul_right_inj h0 ht,
    ENNReal.ofReal_eq_ofReal_iff (ratio_pos hd hp).le hpos.le]
  exact he

lemma sharp_ideal (hd : 2 ≤ d) (h' : IdealVerts U)
    (hu : Regular U (idealEdge d)) : SharpSectors 0 1 (idealEdge d) U := by
  intro P h hb
  have hp : IdealVerts P := fun i => ⟨h.future i,h.diag i⟩
  obtain ⟨_,hpos,hc,_,he⟩ := ideal_bound d hd P U hp hb h' hu
  have hqc := (edgeMean_pos P).trans_le hc
  have hbc := reference_gap (d := d) hqc (idealEdge_eq hd)
  rw [← local_eq_density h'.shape hu hqc hbc,ideal_density hd h',ideal_density hd hp,
    ENNReal.ofReal_eq_ofReal_iff (horoRatio_pos hd hp).le hpos.le]
  exact he

end Hyp
