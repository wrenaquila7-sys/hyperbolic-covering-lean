module

public import Hyperbolic.Incidence

/-! No finite family covers, even for lightlike columns. Choose a light
ray different from each listed one and approach it through unit points. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Function Real WithLp
open scoped Classical
namespace Hyp
variable {d : ℕ} {ι : Type*} {p : ι → X d} {q b : ℝ}

lemma unit_directions (hd : 2 ≤ d) :
    ∃ g : ℝ → Spatial d, Injective g ∧ ∀ t, ‖g t‖ = 1 := by
  have : NeZero d := ⟨by omega⟩
  let v := fun t : ℝ => (toLp 2 (fun i : Fin d => if i = 0 then (1:ℝ) else t) : Spatial d)
  have hv (t) : v t ≠ 0 := by
    intro he
    have h := congrArg (fun a : Spatial d => a 0) he
    simp [v] at h
  refine ⟨fun t => ‖v t‖⁻¹ • v t,fun t s he => ?_,fun t => ?_⟩
  · let i : Fin d := ⟨1,by omega⟩
    have hi : i ≠ 0 := by simp [i]
    have h0 := congrArg (fun a : Spatial d => a 0) he
    have h1 := congrArg (fun a : Spatial d => a i) he
    change (‖v t‖⁻¹ • v t) 0 = (‖v s‖⁻¹ • v s) 0 at h0
    change (‖v t‖⁻¹ • v t) i = (‖v s‖⁻¹ • v s) i at h1
    simp only [PiLp.smul_apply,smul_eq_mul,show ∀ u, v u 0 = 1 from fun _ => by simp [v],
      show ∀ u, v u i = u from fun _ => by simp [v,hi],mul_one] at h0 h1
    rw [h0] at h1
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (hv s))) h1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr (hv t))]

lemma outside_rays (hd : 2 ≤ d) (s : Set (X d)) (hs : s.Finite) :
    ∃ v, time v = 1 ∧ L v v = 0 ∧ v ∉ s := by
  obtain ⟨f,hf⟩ := axis_frame d
  obtain ⟨g,hg,hu⟩ := unit_directions hd
  let t := fun a => f (1,g a)
  have ht : Injective t := fun _ _ he => hg (congrArg Prod.snd (f.injective he))
  have h : ¬ range t ⊆ s := fun h' => infinite_range_of_injective ht (hs.subset h')
  obtain ⟨v,⟨a,rfl⟩,hh⟩ := not_subset.mp h
  exact ⟨t a,by rw [← axis_pair]; exact hf.normal _ _,
    by simp only [t,hf.square,hu,sub_self],hh⟩

lemma approach_ideal {v : X d} (ht : time v = 1) (hl : L v v = 0)
    {a : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : ∀ i, 0 < time (p i) ∧ a ≤ L v (p i)) :
    ∃ x, Point x ∧ ∀ i, b < L x (p i) := by
  let r := a / (b+1)
  have hr : 0 < r := by unfold r; positivity
  let t := √(1+r^2) - 1
  have hn : 0 ≤ t := sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith))
  let y := v + t • axis d
  have hs : L y y = r^2 := by
    simp only [y,L_add,L_add_right,L_smul,L_smul_right,L_comm v (axis d),axis_pair,ht,hl,axis_time]
    unfold t
    nlinarith [sq_sqrt (show 0 ≤ 1+r^2 by positivity)]
  have hf : Future y := by
    rw [Future,hs]
    exact ⟨by unfold y; rw [time_add,time_smul,ht,axis_time]; linarith,by positivity⟩
  refine ⟨_,normed_point hf,fun i => ?_⟩
  rw [L_smul,hs,sqrt_sq hr.le,lt_inv_mul_iff₀ hr]
  have h : r*b < a := by
    unfold r
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  have he := mul_nonneg hn (hv i).1.le
  unfold y
  rw [L_add,L_smul,axis_pair]
  exact (h.trans_le (hv i).2).trans_le (le_add_of_nonneg_right he)

lemma GeometricCover.infinite (h : GeometricCover q b p)
    (hd : 2 ≤ d) (hq : 0 ≤ q) (hb : 0 < b) : Infinite ι := by
  by_contra! hn
  let := Fintype.ofFinite ι
  have hu : Nonempty ι := (h.2.2 _ (axis_point d)).nonempty
  let s := range fun j => (time (p j))⁻¹ • p j
  obtain ⟨v,ht,hl,hv⟩ := outside_rays hd s (finite_range _)
  have hp (j : ι) : 0 < L v (p j) := by
    have he : time (p j) • v ≠ time v • p j := by
      rw [ht,one_smul]
      intro he
      exact hv ⟨j,inv_smul_eq_iff₀ (h.1 j).1.ne' |>.mpr he.symm⟩
    have hh := pair_lower he
    rw [ht,hl,(h.1 j).2] at hh
    apply pos_of_mul_pos_right _ (h.1 j).1.le
    nlinarith
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun j => L v (p j)) Finset.univ_nonempty
  obtain ⟨x,hx,hh⟩ := approach_ideal ht hl (hp j) hb
    (fun i => ⟨(h.1 i).1,hj i (Finset.mem_univ _)⟩)
  obtain ⟨i,hi⟩ := h.2.2 x hx
  exact (hh i).not_ge hi

theorem GeometricCover.listing (h : GeometricCover q b p)
    (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) :
    ∃ e : ℕ ≃ ι, Cover q b (p ∘ e) := by
  have := h.countable hq hb
  have := h.infinite hd (by rcases hq with rfl|rfl <;> norm_num) (zero_lt_one.trans_le hb)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  refine ⟨e,fun j => h.1 (e j),fun R => (h.finite_levels hq hb R).preimage e.injective.injOn,
    fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h.2.2 x hx
  exact ⟨e.symm i,by simpa using hi⟩

end Hyp
