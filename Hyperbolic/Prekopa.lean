module

public import Hyperbolic.Transport
public import Mathlib.Order.Interval.Set.Pi

/-! Tensorisation. The box is the same for every function. In applications
its side interval will exhaust the positive half-line. -/

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Real
namespace Hyp

abbrev Vec (n : ℕ) := Fin n → ℝ
def rect (n : ℕ) (s : Set ℝ) : Set (Vec n) := univ.pi fun _ => s

variable {n : ℕ} {a b : ℝ}
lemma rect_measure (n : ℕ) (s : Set ℝ) :
    (volume : Measure (Vec n)).restrict (rect n s) =
    Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict s) :=
  Measure.restrict_pi_pi (fun _ => volume) (fun _ => s)

lemma rect_compact (n : ℕ) (a b : ℝ) : IsCompact (rect n (Icc a b)) := by
  rw [rect, Set.pi_univ_Icc (fun _ => a) (fun _ => b)]
  exact isCompact_Icc

def marginal (a b : ℝ) (f : Vec (n+1) → ℝ) (v : Vec n) :=
  ∫ t in Icc a b, f (Fin.cons t v)

lemma marginal_cont {f : Vec (n+1) → ℝ} (hf : Continuous f) :
    Continuous (marginal a b f) := by
  apply continuous_parametric_integral_of_continuous
    (f := fun (v : Vec n) (t : ℝ) => f (Fin.cons t v)) _ isCompact_Icc
  exact hf.comp (continuous_snd.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_fst)

lemma marginal_pos (hab : a < b) {f : Vec (n+1) → ℝ} (hf : Continuous f)
    (hp : ∀ x, 0 < f x) (v : Vec n) : 0 < marginal a b f v :=
  mass_pos hab (hf.comp (continuous_id.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_const)) (fun _ => hp _)

set_option backward.isDefEq.respectTransparency false in
lemma marginal_integral {f : Vec (n+1) → ℝ} (hf : Continuous f) :
    (∫ x in rect (n+1) (Icc a b), f x) = ∫ v in rect n (Icc a b), marginal a b f v := by
  let μ := (volume : Measure ℝ).restrict (Icc a b)
  let F : ℝ × Vec n → ℝ := fun p => f (Fin.cons p.1 p.2)
  have hF : Continuous F := hf.comp (continuous_fst.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_snd)
  have hi : Integrable F (μ.prod (volume.restrict (rect n (Icc a b)))) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (rect_compact n a b))
  refine Eq.trans ?_ (integral_prod_symm F hi)
  rw [rect_measure, rect_measure,
    ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp' f]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero]
  rfl

lemma empty_integral (f : Vec 0 → ℝ) :
    (∫ x in rect 0 (Icc a b), f x) = f 0 := by
  rw [rect_measure, integral_unique]
  simp [measureReal_def, Measure.pi_empty_univ]
  exact congrArg f (Subsingleton.elim _ _)

variable {α : Type*} [Fintype α] [Nonempty α]

def mix (x : α → Vec n) : Vec n := fun j => gm (fun i => x i j)

omit [Nonempty α] in
lemma mix_cons (t : α → ℝ) (x : α → Vec n) :
    mix (fun i => (Fin.cons (t i) (x i) : Vec (n+1))) = Fin.cons (gm t) (mix x) := by
  funext j
  cases j using Fin.cases <;> simp [mix]

/-- A finite family version of multiplicative Prékopa–Leindler. -/
theorem prekopa_box (ha : 0 < a) (hab : a < b)
    {f : α → Vec n → ℝ} {g : Vec n → ℝ}
    (hf : ∀ i, Continuous (f i)) (hp : ∀ i x, 0 < f i x) (hg : Continuous g)
    (h : ∀ x : α → Vec n, (∀ i j, 0 < x i j) → gm (fun i => f i (x i)) ≤ g (mix x)) :
    gm (fun i => ∫ t in rect n (Icc a b), f i t) ≤ ∫ t in rect n (Icc a b), g t := by
  induction n with
  | zero =>
    simp_rw [empty_integral]
    have hh := h (fun _ => 0) fun _ j => Fin.elim0 j
    rwa [Subsingleton.elim (mix (fun _ : α => (0 : Vec 0))) 0] at hh
  | succ n ih =>
    simp_rw [marginal_integral (a := a) (b := b) (hf _), marginal_integral hg]
    apply ih (fun i => marginal_cont (hf i)) (fun i => marginal_pos hab (hf i) (hp i))
      (marginal_cont hg)
    intro x hx
    apply transport_Icc (f := fun i t => f i (Fin.cons t (x i)))
      (g := fun t => g (Fin.cons t (mix x))) ha hab
      (fun i => (hf i).comp (continuous_id.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_const))
      (fun i _ => hp i _) (hg.comp (continuous_id.finCons (A := fun _ : Fin (n+1) => ℝ) continuous_const))
    intro t ht
    rw [← mix_cons]
    apply h
    intro i j
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using ha.trans_le (ht i).1
    | succ j => simpa only [Fin.cons_succ] using hx i j

end Hyp
