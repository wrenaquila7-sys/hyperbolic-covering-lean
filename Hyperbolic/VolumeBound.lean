module

public import Hyperbolic.Jacobian

/-! The determinant-free volume inequality. No intermediate Gram matrix
needs to be the Gram matrix of an actual simplex. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Real Filter
namespace Hyp

variable {d : ℕ} {P U : Simplex d} {q c k : ℝ}

def relabel (M : Table d) (σ : Sym d) : Table d := fun i j => M (σ i) (σ j)

lemma perm_quad (M : Table d) (σ : Sym d) (t : X d) :
    quad M (permute σ t) = quad (relabel M σ) t := by
  rw [quad, ← perm_table (fun i j => M i j * permute σ t i * permute σ t j) σ]
  simp only [permute_apply,quad,relabel]

lemma perm_kernel (M : Table d) (σ : Sym d) (s : Set ℝ) :
    (∫ t in rect (d+1) s, kernel (relabel M σ) t) =
    ∫ t in rect (d+1) s, kernel M t := by
  simpa only [kernel,perm_quad] using (permute_measure σ s).integral_comp' (kernel M)

lemma quad_mix_entry (h : Shape P q) (x : Sym d → X d)
    (hx : ∀ σ i, 0 < x σ i) (i j : Idx d) :
    model d q (edgeMean P) i j * mix x i * mix x j ≤
      av (fun σ => gram P (σ i) (σ j) * x σ i * x σ j) := by
  have ht (σ) := hx σ i
  have hu (σ) := hx σ j
  by_cases hij : i = j
  · subst j
    by_cases hz : q = 0
    · simp [model,h.diag,hz]
    have hp := lt_of_le_of_ne h.nonneg (Ne.symm hz)
    simp_rw [h.diag,model]
    have hh := gm_le (fun σ => mul_pos (mul_pos hp (ht σ)) (ht σ))
    rw [gm_mul (fun σ => mul_pos hp (ht σ)) ht, gm_mul (fun _ => hp) ht, gm_const hp] at hh
    exact hh
  · have hv (σ : Sym d) := h.pos _ _ (σ.injective.ne hij)
    have hh := gm_le (fun σ => mul_pos (mul_pos (hv σ) (ht σ)) (hu σ))
    rw [gm_mul (fun σ => mul_pos (hv σ) (ht σ)) hu, gm_mul hv ht, mean_gram P hij] at hh
    rw [model,ite_eq_right hij]
    exact hh

lemma quad_mix (h : Shape P q) (x : Sym d → X d) (hx : ∀ σ i, 0 < x σ i) :
    quad (model d q (edgeMean P)) (mix x) ≤
      av (fun σ => quad (relabel (gram P) σ) (x σ)) := by
  simp_rw [quad,relabel,av_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => quad_mix_entry h x hx i j

lemma quad_scale_le (hu : Shape U q) (hr : Regular U c)
    (hk : 1 ≤ k) (he : k * edgeMean P = c) {t : X d} (ht : ∀ i, 0 < t i) :
    quad (gram U) ((√k)⁻¹ • t) ≤ quad (model d q (edgeMean P)) t := by
  have hk0 := zero_lt_one.trans_le hk
  rw [quad_scale,inv_pow,Real.sq_sqrt hk0.le,inv_mul_le_iff₀ hk0,hu.table hr]
  simp only [quad,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (ht j).le
  apply mul_le_mul_of_nonneg_right _ (ht i).le
  by_cases hij : i = j
  · simp only [model,hij]
    exact le_mul_of_one_le_left hu.nonneg hk
  simp [model,hij,he]

lemma kernel_mix (h : Shape P q) (hu : Shape U q) (hr : Regular U c)
    (hk : 1 ≤ k) (he : k * edgeMean P = c) (x : Sym d → X d)
    (hx : ∀ σ i, 0 < x σ i) :
    gm (fun σ => kernel (relabel (gram P) σ) (x σ)) ≤
      kernel (gram U) ((√k)⁻¹ • mix x) := by
  have hm := (quad_scale_le hu hr hk he (t := mix x) (fun _ => gm_pos _)).trans
    (quad_mix h x hx)
  simp only [kernel,gm,log_exp,exp_le_exp]
  rw [show (fun σ => -quad (relabel (gram P) σ) (x σ) / 2) =
    (fun σ => quad (relabel (gram P) σ) (x σ) * (-(1/2:ℝ))) from
      funext fun σ => by ring, av_mul]
  linarith

theorem volume_bound (hd : 2 ≤ d) (h : Shape P q) (hu : Shape U q) (hr : Regular U c)
    (hk : 1 ≤ k) (he : k * edgeMean P = c) :
    B P ≤ (√k)^(d+1) * B U := by
  have hk0 := zero_lt_one.trans_le hk
  let g := fun t : X d => kernel (gram U) ((√k)⁻¹ • t)
  have hg : Continuous g := by
    have hs : Continuous (fun t : X d => (√k)⁻¹ • t) := by fun_prop
    exact (kernel_cont (gram U)).comp hs
  have hgi : Integrable g (μ (d+1)) := by
    apply Integrable.of_integral_ne_zero
    rw [show (∫ t, g t ∂μ (d+1)) = _ from dilate_B U hk0]
    exact (mul_pos (pow_pos (sqrt_pos.mpr hk0) _) (hu.B_pos hd)).ne'
  rw [B,← dilate_B U hk0]
  refine le_of_tendsto_of_tendsto' (box_limit (h.kernel_int hd)) (box_limit hgi) ?_
  intro m
  have ha : 0 < 1/((m:ℝ)+1) := by positivity
  have hab : 1/((m:ℝ)+1) < m+2 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < m+1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hp := prekopa_box (n := d+1) ha hab
    (f := fun σ : Sym d => kernel (relabel (gram P) σ)) (fun _ => kernel_cont _)
    (fun _ _ => exp_pos _) hg (kernel_mix h hu hr hk he)
  have hn : NeZero (volume (box (d+1) m)) := by
    have hopen := isOpen_set_pi (s := fun _ : Idx d => Ioo (1/((m:ℝ)+1)) (m+2))
      finite_univ (fun _ _ => isOpen_Ioo)
    obtain ⟨u,hu'⟩ := nonempty_Ioo.mpr hab
    have hv := hopen.measure_pos volume ⟨fun _ => u, fun _ _ => hu'⟩
    have hs : Set.univ.pi (fun _ : Idx d => Ioo (1/((m:ℝ)+1)) (m+2)) ⊆ box (d+1) m :=
      fun _ hx i hi => Ioo_subset_Icc_self (hx i hi)
    exact ⟨(hv.trans_le (measure_mono hs)).ne'⟩
  have hb : 0 < ∫ t in box (d+1) m, kernel (gram P) t :=
    integral_exp_pos ((kernel_cont _).continuousOn.integrableOn_compact (rect_compact _ _ _))
  simp_rw [perm_kernel] at hp
  unfold box at hb
  rw [gm_const hb] at hp
  exact hp

end Hyp
