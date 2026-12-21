module

public import Hyperbolic.Configurations
public import Hyperbolic.Future
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Enumerate successive bounded time levels, using a real Borel embedding
to order within levels, with repeated entries allowed. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function Real
open scoped Classical ENNReal
namespace Hyp
variable {d : ℕ} {q b : ℝ} {p : Family d}

lemma sort_keys (f : ℕ → ℝ) (hf : ∀ t, {i | f i ≤ t}.Finite) :
    ∃ σ : Equiv.Perm ℕ, Monotone (f ∘ σ) := by
  let g := fun i => toLex (f i, i)
  let s := fun j => {i | g i < g j}
  let r := fun j => (s j).ncard
  have hs (j) : (s j).Finite := by
    apply (hf (f j)).subset
    intro i hi
    rcases Prod.Lex.lt_iff.mp hi with h | ⟨h,_⟩
    · exact le_of_lt h
    · exact le_of_eq h
  have hr {i j} (h : g i < g j) : r i < r j := by
    apply Set.ncard_lt_ncard _ (hs j)
    exact ⟨fun _ hk => lt_trans hk h,fun he => lt_irrefl (g i) (he h)⟩
  have hi : Injective r := by
    intro i j he
    rcases lt_trichotomy (g i) (g j) with h | h | h
    · exact absurd he (hr h).ne
    · exact congrArg (fun a => (ofLex a).2) h
    · exact absurd he.symm (hr h).ne
  have ht : (Set.ofPred (· ∈ range r)).Infinite := infinite_range_of_injective hi
  let t := Nat.nth (· ∈ range r)
  have hl (n) : ∃ j, r j = t n := Nat.nth_mem_of_infinite ht n
  choose u hu using hl
  have hm : StrictMono (r ∘ u) := by
    rw [show r ∘ u = t from funext hu]
    exact Nat.nth_strictMono ht
  have hb : Bijective u := by
    refine ⟨Injective.of_comp hm.injective,fun j => ?_⟩
    have hj : r j ∈ range t := by rw [Nat.range_nth_of_infinite ht]; exact mem_range_self j
    obtain ⟨n,hn⟩ := hj
    exact ⟨n,hi ((hu n).trans hn)⟩
  refine ⟨Equiv.ofBijective u hb,fun i j hij => ?_⟩
  change f (u i) ≤ f (u j)
  exact le_of_not_gt fun h => (hm.monotone hij).not_gt (hr (Prod.Lex.lt_iff.mpr (.inl h)))

def orderKey (x : X d) : ℝ :=
  (⌊time x⌋₊ : ℝ) + (arctan (embeddingReal (X d) x) + π / 2) / π

lemma key_range (x : X d) : (⌊time x⌋₊ : ℝ) < orderKey x ∧
    orderKey x < (⌊time x⌋₊ : ℝ) + 1 := by
  unfold orderKey
  constructor
  · apply lt_add_of_pos_right
    exact div_pos (neg_lt_iff_pos_add.mp (neg_pi_div_two_lt_arctan _)) pi_pos
  apply add_lt_add_right
  rw [div_lt_one pi_pos]
  linarith [arctan_lt_pi_div_two (embeddingReal (X d) x)]

lemma key_embedding : MeasurableEmbedding (orderKey (d := d)) := by
  have h := measurableEmbedding_embeddingReal (X d)
  have hm : Measurable (orderKey (d := d)) := by
    have hc : Measurable fun x : X d => (⌊time x⌋₊ : ℝ) :=
      (measurable_from_nat (f := fun n => (n : ℝ))).comp time_cont.measurable.nat_floor
    exact hc.add
      (((continuous_arctan.measurable.comp h.measurable).add_const _).div_const _)
  apply hm.measurableEmbedding
  intro x y he
  have hlo (x y : X d) (he : orderKey x = orderKey y) : ⌊time x⌋₊ ≤ ⌊time y⌋₊ := by
    by_contra! hh
    have : (⌊time y⌋₊ : ℝ) + 1 ≤ ⌊time x⌋₊ := by exact_mod_cast hh
    linarith [(key_range x).1,(key_range y).2]
  have hf := le_antisymm (hlo x y he) (hlo y x he.symm)
  rw [orderKey,orderKey,hf,add_right_inj,div_left_inj₀ pi_pos.ne',add_left_inj] at he
  exact h.injective (arctan_injective he)

lemma Cover.sorted (h : Cover q b p) :
    ∃ p' : Family d, Monotone (orderKey ∘ p') ∧ configuration p' = configuration p := by
  have hf (t : ℝ) : {i | orderKey (p i) ≤ t}.Finite := by
    refine (h.2.1 (t+1)).subset fun i (hi : orderKey (p i) ≤ t) => ?_
    exact (Nat.lt_floor_add_one (time (p i))).le.trans
      (add_le_add_left ((key_range (p i)).1.le.trans hi) _)
  obtain ⟨σ,hσ⟩ := sort_keys (orderKey ∘ p) hf
  exact ⟨p ∘ σ,hσ,configuration_perm p σ⟩

end Hyp
