module

public import Hyperbolic.Projected

/-! On every positive ray compare the exponent at a regular link with
the averaged exponent after permuting all vertex labels. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp
variable {d : ℕ} {P U : Simplex d} {q c k : ℝ} {t : X d}

def entry (M : Table d) (i j l : Idx d) (t : X d) :=
  proj M i j l * rest i t j * rest i t l

lemma entry_av (P : Simplex d) (i j l : Idx d) (t : X d) :
    av (fun σ : Sym d => entry (relabel (gram P) σ) i j l t) =
    av (fun σ : Sym d => proj (relabel (gram P) σ) i j l) * rest i t j * rest i t l := by
  simp only [entry,av_mul]

lemma entry_le (h : Shape P q) (h' : Shape U q) (hu : Regular U c) (hc : edgeMean P ≤ c)
    (ht : ∀ j, 0 < t j) (i j l : Idx d) :
    entry (gram U) i j l t ≤ av (fun σ : Sym d => entry (relabel (gram P) σ) i j l t) := by
  rw [entry_av,entry]
  by_cases hj : j = i
  · simp [rest,hj]
  by_cases hl : l = i
  · simp [rest,hl]
  rw [rest,ite_eq_right hj,rest,ite_eq_right hl]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (proj_bound h h' hu hc hj hl)
    (ht j).le) (ht l).le

lemma mean_scatter (P : Simplex d) (i) (t : X d) :
    av (fun σ : Sym d => scatter (relabel (gram P) σ) i t) =
    ∑ j, ∑ l, av (fun σ : Sym d => entry (relabel (gram P) σ) i j l t) := by
  simp_rw [scatter,quad,entry,av_sum]

lemma scatter_le (h : Shape P q) (h' : Shape U q) (hu : Regular U c) (hc : edgeMean P ≤ c)
    (ht : ∀ j, 0 < t j) (i) :
    scatter (gram U) i t ≤ av (fun σ : Sym d => scatter (relabel (gram P) σ) i t) := by
  rw [mean_scatter]
  change (∑ j, ∑ l, entry (gram U) i j l t) ≤ _
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => entry_le h h' hu hc ht i j l

lemma scatter_strict (hd : 2 ≤ d) (h : Shape P 1) (h' : Shape U 1)
    (hu : Regular U (edgeMean P)) (hn : ¬ Regular P (edgeMean P))
    (ht : ∀ j, 0 < t j) (i) :
    scatter (gram U) i t < av (fun σ : Sym d => scatter (relabel (gram P) σ) i t) := by
  rw [mean_scatter]
  have hl := entry_le h h' hu le_rfl ht i
  obtain ⟨j,hj⟩ := exists_other hd i
  refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun l _ => hl j l)
    ⟨j,Finset.mem_univ _,Finset.sum_lt_sum (fun l _ => hl j l) ⟨j,Finset.mem_univ _,?_⟩⟩
  change entry (gram U) i j j t < _
  rw [entry_av,entry,rest,ite_eq_right hj.symm]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (proj_strict h h' hu hn hj.symm)
    (ht j)) (ht j)

lemma piece_mean (P : Simplex d) (q : ℝ) (i) (t : X d) :
    exp (bias q i t + av (fun σ : Sym d => scatter (relabel (gram P) σ) i t) * (q/2)
      - d*log (edgeMean P)) ≤ av (fun σ : Sym d => piece q (relabel (gram P) σ) i t) := by
  have hh := exp_av_le (fun σ : Sym d => bias q i t +
    scatter (relabel (gram P) σ) i t * (q/2) - cost (relabel (gram P) σ) i)
  rw [av_sub,av_add,av_const,av_mul,mean_cost] at hh
  exact hh

lemma ref_piece (P : Simplex d) (hu : Regular U c)
    (hk : 1 ≤ k) (he : k*edgeMean P = c) (q : ℝ) (i) (t : X d) :
    k^d * piece q (gram U) i t =
    exp (bias q i t + scatter (gram U) i t * (q/2) - d*log (edgeMean P)) := by
  have hp := zero_lt_one.trans_le hk
  rw [piece,regular_cost hu,← he,log_mul hp.ne' (edgeMean_pos P).ne']
  rw [← exp_log (pow_pos hp d), log_pow,← exp_add]
  congr 1
  ring

lemma piece_bound (h : Shape P q) (h' : Shape U q) (hu : Regular U c)
    (hk : 1 ≤ k) (he : k*edgeMean P = c) (ht : ∀ j, 0 < t j) (i) :
    k^d * piece q (gram U) i t ≤ av (fun σ : Sym d => piece q (relabel (gram P) σ) i t) := by
  rw [ref_piece P hu hk he]
  have hc := (le_mul_of_one_le_left (edgeMean_pos P).le hk).trans_eq he
  apply le_trans _ (piece_mean P q i t)
  apply exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right (scatter_le h h' hu hc ht i) (show 0 ≤ q/2 by linarith [h.nonneg])
  linarith

lemma piece_strict (hd : 2 ≤ d) (h : Shape P 1) (h' : Shape U 1)
    (hu : Regular U (edgeMean P)) (hn : ¬ Regular P (edgeMean P))
    (ht : ∀ j, 0 < t j) (i) :
    piece 1 (gram U) i t < av (fun σ : Sym d => piece 1 (relabel (gram P) σ) i t) := by
  rw [piece, regular_cost hu]
  apply lt_of_lt_of_le _ (piece_mean P 1 i t)
  rw [exp_lt_exp]
  linarith [scatter_strict hd h h' hu hn ht i]

end Hyp
