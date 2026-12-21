module

public import Hyperbolic.InfiniteCover
public import Hyperbolic.Rays
public import Mathlib.Analysis.Real.Cardinality

/-! The minimum in Section 5.1 of the paper is taken on the open
timelike cone. For every listed covering in dimension at least two,
there is a boundary direction at which the infimum is not attained. -/

@[expose] public section

noncomputable section
open Set Function Real
namespace Hyp
variable {d : ℕ} {q b : ℝ} {p : Family d}

lemma unlisted_direction (hd : 2 ≤ d) (h : Cover q b p) (hq : 0 ≤ q) :
    ∃ v, time v = 1 ∧ L v v = 0 ∧ ∀ i, 0 < L v (p i) := by
  let s := range fun j => (time (p j))⁻¹ • p j
  obtain ⟨f,hf⟩ := axis_frame d
  obtain ⟨g,hg,hu⟩ := unit_directions hd
  let t := fun a => f (1,g a)
  have hi : Injective t := fun _ _ he => hg (congrArg Prod.snd (f.injective he))
  have hs : (t ⁻¹' s).Countable := (countable_range _).preimage hi
  obtain ⟨a,_,ha⟩ := not_subset.mp (show ¬ (univ : Set ℝ) ⊆ t ⁻¹' s from
    fun h' => not_countable_univ (hs.mono h'))
  let v := t a
  have ht : time v = 1 := by rw [← axis_pair];exact hf.normal _ _
  have hl : L v v = 0 := by simp only [v,t,hf.square,hu,sub_self]
  refine ⟨v,ht,hl,fun i => ?_⟩
  have he : time (p i) • v ≠ time v • p i := by
    rw [ht,one_smul]
    intro he
    exact ha ⟨i,(inv_smul_eq_iff₀ (h.1 i).1.ne').mpr he.symm⟩
  have hh := pair_lower he
  rw [ht,hl,(h.1 i).2] at hh
  apply pos_of_mul_pos_right _ (h.1 i).1.le
  nlinarith

theorem boundary_unattained (hd : 2 ≤ d) (h : Cover q b p) (hq : 0 ≤ q) (hb : 0 < b) :
    ∃ v : X d, Lightlike v ∧ (∀ i, 0 < L v (p i)) ∧ IsGLB (range fun i => L v (p i)) 0 := by
  obtain ⟨v,ht,hl,hv⟩ := unlisted_direction hd h hq
  refine ⟨v,⟨zero_lt_one.trans_eq ht.symm,hl⟩,hv,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (hv i).le
  intro a ha
  by_contra! hn
  obtain ⟨x,hx,hh⟩ := approach_ideal ht hl hn hb
    (fun i => ⟨(h.1 i).1,ha (mem_range_self i)⟩)
  obtain ⟨i,hi⟩ := h.2.2 x hx
  exact (hh i).not_ge hi

#print axioms boundary_unattained
end Hyp
