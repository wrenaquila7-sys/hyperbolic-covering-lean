module

public import Hyperbolic.AngleBound
public import Hyperbolic.HoroFormula

/-! Combining the two comparisons and identifying the equality cases. -/

@[expose] public section

noncomputable section
open Real
namespace Hyp

variable {d : ℕ} {P U : Simplex d} {q c b k : ℝ}

lemma factor_exp (d : ℕ) (hk : 0 < k) :
    k ^ (((d:ℝ)-1)/2) = k^d / (√k)^(d+1) := by
  rw [show ((d:ℝ)-1)/2 = (d:ℝ) - 1/2 * ((d+1:ℕ):ℝ) by push_cast; ring,
    rpow_sub hk, rpow_natCast,rpow_mul_natCast hk.le, sqrt_eq_rpow]

lemma quotient_bound (hd : 2 ≤ d) (h : Valid P q) (h' : Valid U q) (hu : Regular U c)
    (hc : edgeMean P ≤ c) :
    (c / edgeMean P) ^ (((d:ℝ)-1)/2) * (A q U / B U) ≤ A q P / B P := by
  let k := c / edgeMean P
  have hk : 1 ≤ k := (one_le_div (edgeMean_pos P)).mpr hc
  have he : k*edgeMean P = c := div_mul_cancel₀ c (edgeMean_pos P).ne'
  rw [factor_exp d (zero_lt_one.trans_le hk),div_mul_div_comm]
  exact div_le_div₀ h.A_pos.le (angle_bound h h' hu hk he) (h.1.B_pos hd)
    (volume_bound hd h.1 h'.1 hu hk he)

lemma quotient_eq (h : Shape P q) (h' : Shape U q) (hu : Regular U c) (hp : Regular P c) :
    A q P / B P = A q U / B U := by
  have he := (h.table hp).trans (h'.table hu).symm
  rw [A_eq_of_gram he,B_eq_of_gram he]

lemma quotient_strict (hd : 2 ≤ d) (h : Valid P 1) (h' : Valid U 1)
    (hu : Regular U (edgeMean P)) (hn : ¬ Regular P (edgeMean P)) :
    A 1 U / B U < A 1 P / B P := by
  have hb := volume_bound hd h.1 h'.1 hu (k := 1) le_rfl (one_mul _)
  rw [Real.sqrt_one,one_pow,one_mul] at hb
  exact div_lt_div₀ (angle_strict hd h h' hu hn) hb h.A_pos.le (h.1.B_pos hd)

lemma enclosure_regular (hd : 2 ≤ d) (h : Shape P q) (hb : Common P b)
    (he : q + d * edgeMean P = (d+1:ℝ)*b^2) :
    Regular P (edgeMean P) := by
  obtain ⟨z,hz,hb⟩ := hb
  have hsum : L z (∑ i, P i) ≤ (d+1:ℝ)*b := by
    rw [L_sum_right]
    simpa [Idx] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  have hn : 0 ≤ L z (∑ i, P i) := by
    rw [L_sum_right]
    exact Finset.sum_nonneg fun i _ => (point_pair_pos hz (h.future i) (h.all i i)).le
  have hh := (reverse_sq hz _).trans (pow_le_pow_left₀ hn hsum 2)
  intro i j hij
  by_contra hne
  have hav : edgeMean P < av (fun σ : Sym d => gram P (σ i) (σ j)) := by
    rw [← mean_gram P hij]
    refine gm_lt_of_ne (fun σ => h.pos _ _ (σ.injective.ne hij)) ⟨1,?_⟩
    rw [mean_gram P hij]
    exact hne
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [← gram_total,perm_total h.diag hij] at hh
  have he' : ((d+1:ℝ)*b)^2 = (d+1:ℝ)*(q + d*edgeMean P) := by rw [he]; ring
  rw [he'] at hh
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left
    (by linarith [mul_lt_mul_of_pos_left hav hd']) (by positivity))

lemma quotient_rigid (hd : 2 ≤ d) (h : Valid P q) (h' : Valid U q)
    (hu : Regular U c) (hc : edgeMean P ≤ c) (hb : Common P b)
    (he : q + d*c = (d+1:ℝ)*b^2) :
    A q P / B P = A q U / B U ↔ Regular P c := by
  refine ⟨fun heq => ?_, quotient_eq h.1 h'.1 hu⟩
  rcases hc.eq_or_lt with eq|lt
  · subst c
    exact enclosure_regular hd h.1 hb he
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hk := one_lt_rpow ((one_lt_div (edgeMean_pos P)).mpr lt)
    (show 0 < ((d:ℝ)-1)/2 by linarith)
  have hp := div_pos h'.A_pos (h'.1.B_pos hd)
  have hh := (mul_lt_mul_of_pos_right hk hp).trans_le (quotient_bound hd h h' hu hc)
  rw [heq, one_mul] at hh
  exact (lt_irrefl _ hh).elim

end Hyp
