module

public import Hyperbolic.Fill
public import Hyperbolic.Marks
public import Hyperbolic.SectorBound

/-! Combining the local estimates with the closed, face-to-face fan. -/

@[expose] public section

noncomputable section
open Set Real MeasureTheory
namespace Hyp

variable {d : ℕ} {p : Family d} {q b : ℝ} {U : Simplex d} {w : Marks}

theorem Cover.tiling (h : Cover q b p) (hq : q = 0 ∨ q = 1) (hb : 0 < b)
    (hu : SimplexInequality q b U) (hw : SimpleMarks p w) : Tiling p b U (tiles p w) := by
  have h0 : 0 ≤ q := by rcases hq with rfl|rfl <;> norm_num
  have hf (x : X d) (hx : Point x) : Future x := ⟨hx.1,by rw [hx.2]; norm_num⟩
  refine ⟨tiles_countable _ _,fun K hk hx => h.tiles_local h0 hb w hk (fun x h => hf x (hx x h)),
    fun x hx => h.every_ray h0 hb hw (hf x hx),?_,?_,?_,?_,?_,?_,fun v hv x hx => h.fill hq hb hw hv hx⟩
  · rintro P ⟨I,ha⟩ Q ⟨J,hb⟩
    exact ha.face hb
  · rintro P ⟨I,ha⟩ Q ⟨J,hb⟩ hn
    refine Set.disjoint_left.mpr fun x hx hy => hn ?_
    have he := ha.disjoint hw.inj hb hx hy
    subst J
    exact ha.cols.unique hb.cols
  · rintro P ⟨I,ha⟩ i
    exact ha.retained i
  · rintro P ⟨I,ha⟩
    exact ha.common h hb
  · rintro P ⟨I,ha⟩
    exact hu P (ha.cols.shape h hq) (ha.common h hb)
  · rintro P ⟨I,ha⟩ Q ⟨J,hb⟩ hn i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hn ?_
    have he := ha.link_unique hw.inj hb (ha.same_index hb hij) hx hy
    subst J
    exact ha.cols.unique hb.cols

theorem decomposition_bound : DecompositionBound := by
  intro d hd
  constructor
  · intro r hr U hu he p h
    obtain ⟨w,hw⟩ := (simple_ae p).exists
    exact ⟨_,h.tiling (.inr rfl) (cosh_pos r) (finite_sectors hd hr hu he) hw⟩
  intro U hu he p h
  obtain ⟨w,hw⟩ := (simple_ae p).exists
  exact ⟨_,h.tiling (.inl rfl) zero_lt_one (ideal_sectors hd hu he) hw⟩

#print axioms decomposition_bound

end Hyp
