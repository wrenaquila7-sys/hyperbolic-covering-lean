module

public import Hyperbolic.StabilityStatement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The quadratic remainder in the proof of Proposition 12 of the
paper. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Classical
namespace Hyp

lemma log_remainder {z : ℝ} (hz : 0 < z) (h : z ≤ 2) :
    (z-1)^2 * (1/4) ≤ z-1-log z := by
  let f := fun x : ℝ => x-1-log x - (x-1)^2/4
  let g := fun x : ℝ => (x-1)*(2-x)/(2*x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hi := (hasDerivAt_id' x).sub_const 1
    convert (hi.sub (Real.hasDerivAt_log hx.ne')).sub ((hi.pow 2).div_const 4) using 1
    unfold g
    field_simp;ring
  have hn : f 1 = 0 := by norm_num [f]
  have ha : f 1 ≤ f z := by
    rcases le_total 1 z with hm|hm
    · have hh (x) (hx : x ∈ Icc (1:ℝ) 2) := hd x (zero_lt_one.trans_le hx.1)
      have hf : MonotoneOn f (Icc 1 2) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
          (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hh x (interior_subset hx)).hasDerivWithinAt) ?_
        intro x hx
        have he : x ∈ Icc (1:ℝ) 2 := interior_subset hx
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr he.1) (sub_nonneg.mpr he.2))
          (mul_nonneg (by norm_num) (zero_le_one.trans he.1))
      exact hf (by norm_num) ⟨hm,h⟩ hm
    have hh (x) (hx : x ∈ Icc z 1) := hd x (hz.trans_le hx.1)
    have hf : AntitoneOn f (Icc z 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
        (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hh x (interior_subset hx)).hasDerivWithinAt) ?_
      intro x hx
      have he : x ∈ Icc z 1 := interior_subset hx
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.2) (by linarith [he.2]))
        (mul_nonneg (by norm_num) (hz.le.trans he.1))
    exact hf ⟨le_rfl,hm⟩ ⟨hm,le_rfl⟩ hm
  rw [hn] at ha
  unfold f at ha
  linarith

variable {d : ℕ} {P : Simplex d} {q b c : ℝ} {i j : Idx d}

lemma edge_av_upper (hd : 2 ≤ d) (h : Shape P q) (hb : Common P b)
    (he : q + d*c = (d+1:ℝ)*b^2) (hi : i ≠ j) :
    av (fun σ : Sym d => gram P (σ i) (σ j)) ≤ c := by
  obtain ⟨z,hz,hb⟩ := hb
  have hs : L z (∑ i, P i) ≤ (d+1:ℝ)*b := by
    rw [L_sum_right]
    simpa [Idx] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hn : 0 ≤ L z (∑ i, P i) := by
    rw [L_sum_right]
    exact Finset.sum_nonneg fun i _ => (point_pair_pos hz (h.future i) (h.all i i)).le
  have hl := (reverse_sq hz _).trans (pow_le_pow_left₀ hn hs 2)
  rw [← gram_total,perm_total h.diag hi] at hl
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply le_of_mul_le_mul_left _ hd'
  apply le_of_add_le_add_left (a := q)
  apply le_of_mul_le_mul_left _ (show 0 < (d+1:ℝ) by positivity)
  rw [he]
  exact hl.trans_eq (by ring)

lemma edge_individual (h : Shape P q) (hb : Common P b) (hc : b^2 < c) (i j : Idx d) :
    gram P i j ≤ 2*c := by
  obtain ⟨z,hz,hb⟩ := hb
  have hh := reverse_sq hz (P i + P j)
  rw [L_add,L_add_right,L_add_right,L_comm (P j) (P i),L_add_right] at hh
  have hi := (point_pair_pos hz (h.future i) (h.all i i))
  have hj := (point_pair_pos hz (h.future j) (h.all j j))
  have he := pow_le_pow_left₀ (add_pos hi hj).le (add_le_add (hb i) (hb j)) 2
  change gram P i i + gram P i j + (gram P i j + gram P j j) ≤ _ at hh
  rw [h.diag,h.diag] at hh
  nlinarith [h.nonneg]

lemma edge_error_av (hd : 2 ≤ d) (P : Simplex d) (c : ℝ) (hi : i ≠ j) :
    edgeError c P = ENNReal.ofReal (av (fun σ : Sym d => (gram P (σ i) (σ j)/c - 1)^2)) := by
  let M : Table d := fun i j => if i = j then 0 else (gram P i j / c - 1)^2
  have hh (σ : Sym d) : M (σ i) (σ j) = (gram P (σ i) (σ j)/c-1)^2 :=
    ite_eq_right (σ.injective.ne hi)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  change ENNReal.ofReal ((∑ i, ∑ j, M i j) / ((d+1:ℝ)*d)) = _
  rw [perm_total (M := M) (q := 0) (fun i => ite_eq_left rfl) hi]
  simp_rw [hh,zero_add]
  congr 1;field_simp

lemma gain_lower (hd : 2 ≤ d) (h : Shape P q) (hb : Common P b)
    (he : q + d*c = (d+1:ℝ)*b^2) (hc : b^2 < c) :
    1 + ENNReal.ofReal (((d:ℝ)-1)/8) * edgeError c P ≤ gain c P := by
  obtain ⟨j,hj⟩ := exists_other hd (0 : Idx d)
  have hp : 0 < c := (sq_nonneg b).trans_lt hc
  let G := fun σ : Sym d => gram P (σ 0) (σ j)
  let E := fun σ : Sym d => (G σ / c - 1)^2
  have hl (σ) : E σ * (1/4) ≤ G σ * c⁻¹ - 1 - (log (G σ) - log c) := by
    have hz := h.pos _ _ (σ.injective.ne hj)
    rw [← log_div hz.ne' hp.ne',← div_eq_mul_inv]
    exact log_remainder (div_pos hz hp) ((div_le_iff₀ hp).mpr (edge_individual h hb hc _ _))
  have hs := av_mono hl
  rw [av_mul,av_sub,av_sub,av_mul,av_const,av_sub,av_const] at hs
  have hlog : av (fun σ => log (G σ)) = log (edgeMean P) := mean_log hj
  have hle : av G * c⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one hp]
    exact edge_av_upper hd h hb he hj
  have hq : av E / 4 ≤ log (c / edgeMean P) := by
    rw [log_div hp.ne' (edgeMean_pos _).ne']
    linarith
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 ≤ ((d:ℝ)-1)/8 := by linarith
  rw [gain,edge_error_av hd P c hj,Real.rpow_def_of_pos (div_pos hp (edgeMean_pos _)),
    ← ENNReal.ofReal_mul hn,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one
      (mul_nonneg hn (av_mono (fun σ => sq_nonneg (G σ / c - 1)) |>.trans' (by simp)))]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ ((d:ℝ)-1)/2 by linarith)]

end Hyp
