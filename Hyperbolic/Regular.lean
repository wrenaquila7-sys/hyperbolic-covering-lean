module

public import Hyperbolic.Result
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Realisation and non-vacuity. Use the main diagonal as the centre and
the projections of the standard unit vectors as the spatial directions. -/

@[expose] public section

noncomputable section
open Real
open scoped Classical
namespace Hyp

variable {d : ℕ} {b q c : ℝ}

def axis (d : ℕ) : X d := fun _ => 1 / √(d+1:ℝ)
def unitCoord (i : Idx d) : X d := fun j => if i = j then 1 else 0
def spatial (i : Idx d) := unitCoord i - (1 / √(d+1:ℝ)) • axis d
def column (b s : ℝ) (i : Idx d) := b • axis d + s • spatial i

lemma axis_time (d : ℕ) : time (axis d) = 1 := by
  simp only [time,axis,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hp : 0 < (d+1:ℝ) := by positivity
  have hs := sqrt_pos.mpr hp
  field_simp
  nlinarith [sq_sqrt hp.le]

lemma axis_pair (x : X d) : L (axis d) x = time x := by
  rw [L,axis_time]
  simp only [axis,← Finset.mul_sum,time]
  ring

lemma axis_point (d : ℕ) : Point (axis d) := by
  rw [Point,axis_pair,axis_time]
  simp

lemma spatial_time (i : Idx d) : time (spatial i) = 0 := by
  rw [spatial,time_sub,time_smul,axis_time]
  simp [time,unitCoord]

lemma spatial_pair (i j : Idx d) :
    L (spatial i) (spatial j) = 1 / (d+1:ℝ) - (if i = j then 1 else 0) := by
  rw [show spatial i = unitCoord i - (1 / √(d+1:ℝ)) • axis d from rfl,L_sub,L_smul,axis_pair,spatial_time,mul_zero,sub_zero,L,spatial_time,
    mul_zero,zero_sub]
  have hu (x : X d) : ∑ k, unitCoord i k * x k = x i := by
    simp [unitCoord,ite_mul]
  rw [hu,spatial,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,unitCoord,axis,
    div_mul_div_comm,one_mul,← sq, sq_sqrt (by positivity)]
  simp only [eq_comm (a := j)]
  ring

lemma column_time (b s : ℝ) (i : Idx d) : time (column b s i) = b := by
  rw [column,time_add,time_smul,time_smul,axis_time,spatial_time]
  ring

lemma column_pair (hqc : q < c) (hb : q + d*c = (d+1:ℝ)*b^2)
    (i j : Idx d) :
    L (column b (√(c-q)) i) (column b (√(c-q)) j) = model d q c i j := by
  simp only [column,L_add,L_add_right,L_smul,L_smul_right,axis_pair,axis_time,
    L_comm (spatial i) (axis d),spatial_time,spatial_pair]
  have hs := sq_sqrt (sub_nonneg.mpr hqc.le)
  have hd : 0 < (d+1:ℝ) := by positivity
  have he : b^2 + (√(c-q))^2 * (1 / (d+1:ℝ)) = c := by
    rw [hs]
    field_simp
    linarith
  by_cases hij : i = j
  · simp only [model,ite_eq_left hij]
    linarith
  · simp only [model,ite_eq_right hij]
    linarith

lemma regular_independent {V : Idx d → X d} (hqc : q < c) (hb : 0 < b)
    (ht : ∀ i, time (V i) = b) (hg : ∀ i j, L (V i) (V j) = model d q c i j) :
    LinearIndependent ℝ V := by
  apply Fintype.linearIndependent_iff.mpr
  intro g he i
  have ha : (∑ j, g j * b) = 0 := by
    have hs := congrArg (L (axis d)) he
    rw [L_sum_right] at hs
    simp only [L_smul_right,axis_pair,ht] at hs
    simpa only [time, Pi.zero_apply,Finset.sum_const_zero,zero_div] using hs
  rw [← Finset.sum_mul] at ha
  have hs := (mul_eq_zero.mp ha).resolve_right hb.ne'
  have h (j) : L (V i) (g j • V j) = g j * c + (if i = j then g i * (q-c) else 0) := by
    rw [L_smul_right,hg,model]
    by_cases hij : i = j <;> simp [hij]; ring
  have hl := congrArg (L (V i)) he
  rw [L_sum_right] at hl
  simp_rw [h,Finset.sum_add_distrib,← Finset.sum_mul,hs] at hl
  have hh : g i * (q-c) = 0 := by simpa [L,time] using hl
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hqc.ne)

lemma realise (hqc : q < c) (hb : 0 < b) (he : q + d*c = (d+1:ℝ)*b^2) :
    ∃ U : Simplex d, (∀ i, time (U i) = b ∧ L (U i) (U i) = q) ∧ Common U b ∧ Regular U c := by
  have hi := regular_independent hqc hb (column_time b (√(c-q))) (column_pair hqc he)
  let U : Simplex d := basisOfPiSpaceOfLinearIndependent hi
  have hu : ⇑U = column b (√(c-q)) := coe_basisOfPiSpaceOfLinearIndependent hi
  refine ⟨U,?_,⟨axis d,axis_point d,?_⟩,?_⟩
  · intro i
    rw [hu,column_time,column_pair hqc he,model,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩
  · intro i
    rw [hu,axis_pair,column_time]
  · intro i j hij
    rw [hu,column_pair hqc he,model,ite_eq_right hij]

theorem regular_at (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ U : Simplex d, FiniteVerts U ∧ Common U (cosh r) ∧ Regular U (edgeAt d r) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hs := sinh_pos_iff.mpr hr
  have he : 1 < edgeAt d r := lt_add_of_pos_right _ (by positivity)
  obtain ⟨U,ht,hb,hg⟩ := realise he (cosh_pos r) (edgeAt_eq hd r)
  exact ⟨U,fun i => ⟨(ht i).1.symm ▸ cosh_pos r,(ht i).2⟩,hb,hg⟩

theorem regular_mean (hd : 2 ≤ d) {P : Simplex d} (h : FiniteVerts P) :
    ∃ U : Simplex d, FiniteVerts U ∧ Regular U (edgeMean P) := by
  let b := (1 + (d:ℝ)*edgeMean P)/(d+1:ℝ)
  have hb : 0 < b := by have := edgeMean_pos P; unfold b; positivity
  have he : 1 + (d:ℝ)*edgeMean P = (d+1:ℝ)*(√b)^2 := by
    rw [sq_sqrt hb.le]
    unfold b
    rw [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨U,ht,_,hg⟩ := realise (mean_gt_one hd h) (sqrt_pos.mpr hb) he
  exact ⟨U,fun i => ⟨(sqrt_pos.mpr hb).trans_eq (ht i).1.symm,(ht i).2⟩,hg⟩

theorem regular_ideal (hd : 2 ≤ d) :
    ∃ U : Simplex d, IdealVerts U ∧ Common U 1 ∧ Regular U (idealEdge d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he : 0 < idealEdge d := by unfold idealEdge; positivity
  obtain ⟨U,ht,hb,hg⟩ := realise he zero_lt_one (idealEdge_eq hd)
  exact ⟨U,fun i => ⟨zero_lt_one.trans_eq (ht i).1.symm,(ht i).2⟩,hb,hg⟩

end Hyp
