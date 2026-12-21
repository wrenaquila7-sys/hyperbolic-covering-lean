module

public import Hyperbolic.Cells
public import Mathlib.Topology.Instances.Matrix

/-! Total Borel coordinates. Cramer's formula is used only to prove
measurability and identify them on genuine bases. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace Hyp

variable {d : ℕ} {p : Family d} {P : Simplex d} {I : Tuple d}

def columnsMat (p : Family d) (I : Tuple d) : Matrix (Idx d) (Idx d) ℝ :=
  Matrix.of fun i j => p (I j) i

def coordAt (p : Family d) (I : Tuple d) (x : X d) (i : Idx d) :=
  (columnsMat p I).cramer x i / (columnsMat p I).det

lemma Columns.det_ne (h : Columns p I P) : (columnsMat p I).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_col_iff_isUnit]
  have he : (columnsMat p I).col = ⇑P := funext fun j => (h j).symm
  rw [he]
  exact P.linearIndependent

lemma basis_of_det (h : (columnsMat p I).det ≠ 0) : ∃ P, Columns p I P := by
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero h
  refine ⟨basisOfPiSpaceOfLinearIndependent hi,fun i => ?_⟩
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  rfl

lemma Columns.coord (h : Columns p I P) (x : X d) (i) : coordAt p I x i = P.repr x i := by
  let M := columnsMat p I
  have he : M.cramer = M.det • P.equivFun.toLinearMap := by
    apply P.ext
    intro j
    rw [Matrix.cramer_row_self _ _ j (fun k => congrFun (h j) k)]
    ext k
    simp [Pi.single_apply,Finsupp.single_apply,eq_comm,mul_ite]
  change M.cramer x i / M.det = _
  rw [he,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ h.det_ne]
  rfl

lemma columns_cont (I : Tuple d) : Continuous (fun p : Family d => columnsMat p I) := by
  exact continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply (I j))

lemma cramer_cont (I : Tuple d) (i) :
    Continuous (fun z : Family d × X d => (columnsMat z.1 I).cramer z.2 i) := by
  simp only [Matrix.cramer_apply]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro j k
  simp only [Matrix.updateCol_apply]
  by_cases hk : k = i
  · simp only [ite_eq_left hk]
    exact (continuous_apply j).comp continuous_snd
  simp only [ite_eq_right hk]
  exact ((columns_cont I).comp continuous_fst).matrix_elem _ _

variable {α : Type*} [MeasurableSpace α] {u : α → Family d} {v : α → X d}

lemma coord_meas (hu : Measurable u) (I : Tuple d) (hv : Measurable v) (i) :
    Measurable fun z => coordAt (u z) I (v z) i :=
  ((cramer_cont I i).measurable.comp (hu.prodMk hv)).div
    ((columns_cont I).matrix_det.measurable.comp hu)

def rayAt (p : Family d) (I : Tuple d) := {x | ∀ i, 0 < coordAt p I x i}
def sectorAt (b : ℝ) (p : Family d) (I : Tuple d) (i : Idx d) :=
  {x | ∀ j, j ≠ i → 0 < coordAt p I x j} ∩ member b (p (I i))

lemma Columns.ray (h : Columns p I P) : rayAt p I = rays P := by
  simp only [rayAt,rays,h.coord]

lemma Columns.sect (h : Columns p I P) (b : ℝ) (i) : sectorAt b p I i = sector b P i := by
  simp only [sectorAt,sector,link,h.coord,h i]

lemma ray_meas (hu : Measurable u) (I : Tuple d) (hv : Measurable v) :
    MeasurableSet {z | v z ∈ rayAt (u z) I} := by
  change MeasurableSet {z | ∀ i, 0 < coordAt (u z) I (v z) i}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (coord_meas hu I hv i)

lemma member_joint_meas (b : ℝ) {t : α → X d} (ht : Measurable t) (hv : Measurable v) :
    MeasurableSet {z | v z ∈ member b (t z)} := by
  have hl := L_cont.measurable.comp (ht.prodMk hv)
  exact (measurableSet_lt (measurable_const (a := (0:ℝ))) hl).inter
    (measurableSet_le (hl.pow_const 2)
      ((measurable_const (a := b^2)).mul (diagonal_cont.measurable.comp hv)))

lemma sectorAt_meas (b : ℝ) (hu : Measurable u) (I : Tuple d) (i) (hv : Measurable v) :
    MeasurableSet {z | v z ∈ sectorAt b (u z) I i} := by
  have ht : Measurable (fun z => u z (I i)) := (measurable_pi_apply _).comp hu
  change MeasurableSet {z | (∀ j, j ≠ i → 0 < coordAt (u z) I (v z) j) ∧
    v z ∈ member b (u z (I i))}
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ (member_joint_meas b ht hv)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (coord_meas hu I hv j)

end Hyp
