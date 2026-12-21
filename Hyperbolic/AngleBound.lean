module

public import Hyperbolic.VolumeBound
public import Hyperbolic.Scatter

/-! Integrate the strict and weak permutation comparisons. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set
namespace Hyp

variable {d : ℕ} {P U : Simplex d} {q c k : ℝ}

lemma perm_rest (σ : Sym d) (i : Idx d) (t : X d) :
    rest (σ i) (permute σ t) = permute σ (rest i t) := by
  funext j
  obtain ⟨l,rfl⟩ := σ.surjective j
  simp only [rest,permute_apply,σ.injective.eq_iff]

lemma perm_others (σ : Sym d) (i : Idx d) (t : X d) :
    others (σ i) (permute σ t) = others i t := by
  rw [others,perm_rest,← Equiv.sum_comp σ (permute σ (rest i t))]
  simp only [permute_apply,others]

lemma perm_denom (M : Table d) (σ : Sym d) (i j : Idx d) :
    denom M (σ i) (σ j) = denom (relabel M σ) i j := by
  simp only [denom,σ.injective.eq_iff,relabel]

lemma perm_piece (q : ℝ) (M : Table d) (σ : Sym d) (i : Idx d) (t : X d) :
    piece q M (σ i) (permute σ t) = piece q (relabel M σ) i t := by
  have he : relabel (proj M (σ i)) σ = proj (relabel M σ) i := by
    funext j l
    simp only [relabel,proj,perm_denom]
  have hc : cost M (σ i) = cost (relabel M σ) i := by
    rw [cost,← Equiv.sum_comp σ (fun j => log (denom M (σ i) j))]
    simp only [perm_denom,cost]
  simp only [piece,bias,permute_apply,perm_others,scatter,perm_rest,perm_quad,he,hc]

def bar (q : ℝ) (P : Simplex d) (i : Idx d) (t : X d) :=
  av (fun σ : Sym d => piece q (relabel (gram P) σ) i t)

lemma Valid.perm_int (h : Valid P q) (i) (σ : Sym d) :
    Integrable (piece q (relabel (gram P) σ) i) (μ (d+1)) := by
  have hm : MeasurePreserving (permute σ) (μ (d+1)) (μ (d+1)) := permute_measure σ _
  have hi := (hm.integrable_comp_emb (permute σ).measurableEmbedding).mpr (h.2 (σ i))
  simpa only [Function.comp_def,perm_piece] using hi

lemma Valid.bar_int (h : Valid P q) (i) :
    Integrable (bar q P i) (μ (d+1)) :=
  (integrable_finsetSum Finset.univ (fun σ _ => h.perm_int i σ)).div_const _

lemma Valid.bar_sum (h : Valid P q) :
    ∑ i, (∫ t, bar q P i t ∂μ (d+1)) = A q P := by
  have he (σ : Sym d) (i) :
      (∫ t, piece q (relabel (gram P) σ) i t ∂μ (d+1)) =
      ∫ t, piece q (gram P) (σ i) t ∂μ (d+1) := by
    have hm : MeasurePreserving (permute σ) (μ (d+1)) (μ (d+1)) := permute_measure σ _
    simpa only [perm_piece] using hm.integral_comp' (piece q (gram P) (σ i))
  have hb (i) : (∫ t, bar q P i t ∂μ (d+1)) =
      av (fun σ : Sym d => ∫ t, piece q (gram P) (σ i) t ∂μ (d+1)) := by
    simp only [bar,av,integral_div,integral_finsetSum _ (fun σ _ => h.perm_int i σ),he]
  have hs (σ : Sym d) :
      (∑ i, ∫ t, piece q (gram P) (σ i) t ∂μ (d+1)) = A q P :=
    Equiv.sum_comp σ (fun i => ∫ t, piece q (gram P) i t ∂μ (d+1))
  simp_rw [hb]
  rw [← av_sum]
  simp_rw [hs,av_const]

theorem angle_bound (h : Valid P q) (h' : Valid U q) (hu : Regular U c)
    (hk : 1 ≤ k) (he : k*edgeMean P = c) :
    k^d * A q U ≤ A q P := by
  rw [← h.bar_sum,A,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← integral_const_mul]
  exact integral_mono_ae ((h'.2 i).const_mul _) (h.bar_int i)
    ((pos_ae _).mono fun _ ht => piece_bound h.1 h'.1 hu hk he ht i)

theorem angle_strict (hd : 2 ≤ d) (h : Valid P 1) (h' : Valid U 1)
    (hu : Regular U (edgeMean P)) (hn : ¬ Regular P (edgeMean P)) :
    A 1 U < A 1 P := by
  rw [← h.bar_sum,A]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact strict_integral (h'.2 i) (h.bar_int i)
    ((pos_ae _).mono fun _ ht => piece_strict hd h.1 h'.1 hu hn ht i)

end Hyp
