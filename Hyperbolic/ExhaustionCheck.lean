module

public import Hyperbolic.Compact

/-! Arithmetic check on the slice step in the proof of Lemma 11 of the
paper. In the notation there, u stands for |z−zⱼ|². All that is needed
for local finiteness is a uniform pairing bound over the compact slice. -/

@[expose] public section

noncomputable section
open Real Set
namespace Hyp

lemma slice_counterexample {h : ℝ} (hp : 0 < h) (hs : h^2 = 1/2) :
    (1:ℝ)/2 < 2/3 - 0 ∧ 1 < 3*(0+h^2)/(2*h) := by
  refine ⟨by norm_num,(lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [sq_nonneg (h-3/4)]

lemma slice_bound {α h u : ℝ} (ha : 0 < α) (hp : 0 < h) (hs : h^2 = 1/2)
    (ht : 1/2 ≤ 2/α - u) : α*(u+h^2)/(2*h) ≤ √2 := by
  have he : √2*h = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,sq_sqrt (by norm_num),hs]
    norm_num
  have hh := (le_div_iff₀ ha).mp (show u + h^2 ≤ 2/α by linarith)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

/-- The lifted slice meets only finitely many bounded pairing sublevels
even when the corresponding horoballs miss the slice. -/
lemma slice_finite {d : ℕ} {p : Family d} (hc : Cover 0 1 p)
    {K : Set (X d)} (hk : IsCompact K) (hne : K.Nonempty) (hf : ∀ y ∈ K, Future y)
    {h : ℝ} (hp : 0 < h) (hs : h^2 = 1/2) :
    {j | ∃ y ∈ K, ∃ α u : ℝ, 0 < α ∧ L y (p j) = α*(u+h^2)/(2*h) ∧
      1/2 ≤ 2/α - u}.Finite := by
  obtain ⟨s,h⟩ := hc.relevant le_rfl hk hne hf
  apply s.finite_toSet.subset
  rintro j ⟨y,hy,α,u,ha,he,ht⟩
  exact h y hy j (he.trans_le ((slice_bound ha hp hs ht).trans (by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])))

#print axioms slice_counterexample
#print axioms slice_finite

end Hyp
