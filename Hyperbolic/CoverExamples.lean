module

public import Hyperbolic.InfiniteCover
public import Hyperbolic.Directions

/-! Existence of locally finite ball and horoball coverings. Select
strict members for the points of each compact shell, with a lower
bound on column time, and take finite subcovers. -/

@[expose] public section

noncomputable section
open Set Real
namespace Hyp
variable {d : ℕ} {q b : ℝ} {x : X d}

lemma high_light (hd : 2 ≤ d) (hx : Point x) :
    ∃ v, Lightlike v ∧ L x v = 1 ∧ time x ≤ time v := by
  obtain ⟨f,hf⟩ := exists_frame hx
  obtain ⟨g,_,hg⟩ := unit_directions hd
  let w := g 0
  have hw : ‖w‖ = 1 := hg _
  have ha := unit_light hx hf hw
  have hb := unit_light hx hf (show ‖-w‖ = 1 by rw [norm_neg,hw])
  have he : time (f (1,w)) + time (f (1,-w)) = 2 * time x := by
    rw [← time_add,← map_add,
      show ((1:ℝ),w)+(1,-w) = (2:ℝ) • ((1:ℝ),(0:Spatial d)) by ext <;> simp; ring,
      map_smul,hf.origin,time_smul]
  rcases le_or_gt (time x) (time (f (1,w))) with h|h
  · exact ⟨_,ha.light,ha.pairing,h⟩
  exact ⟨_,hb.light,hb.pairing,by linarith⟩

def Eligible (d : ℕ) (q : ℝ) (n : ℕ) :=
  {v : X d | 0 < time v ∧ L v v = q ∧ (n:ℝ) ≤ 2 * time v}

lemma shell_member (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b)
    (hx : Point x) {n : ℕ} (hn : (n:ℝ) ≤ time x) :
    ∃ v : Eligible d q n, L x v.val < b := by
  rcases hq with rfl|rfl
  · obtain ⟨v,hv,he,ht⟩ := high_light hd hx
    refine ⟨⟨(1/2:ℝ) • v,?_,?_,?_⟩,?_⟩
    · rw [time_smul];exact mul_pos (by norm_num) hv.1
    · rw [L_smul,L_smul_right,hv.2,mul_zero,mul_zero]
    · rw [time_smul]; linarith
    rw [L_smul_right,he];linarith
  exact ⟨⟨x,hx.1,hx.2,by linarith [hx.1]⟩,hx.2.trans_lt hlt⟩

lemma shell_cover (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b) (n : ℕ) :
    ∃ s : Finset (Eligible d q n), ∀ x, Point x → (n:ℝ) ≤ time x → time x ≤ n+1 →
      ∃ v ∈ s, L x v.val ≤ b := by
  let K := window d (n+1) ∩ {u | (n:ℝ) ≤ time u}
  have hk : IsCompact K := (window_compact _ _).inter_right (isClosed_le continuous_const time_cont)
  let V (v : Eligible d q n) := {u | L v.val u < b}
  have ho (v) : IsOpen (V v) := isOpen_lt (pair_cont _) continuous_const
  have hi : K ⊆ ⋃ v, V v := by
    intro u hu
    obtain ⟨v,hv⟩ := shell_member hd hq hb hlt hu.1.1 hu.2
    exact mem_iUnion.mpr ⟨v,(L_comm _ _).trans_lt hv⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V ho hi
  refine ⟨s,fun u hu ht ht' => ?_⟩
  obtain ⟨v,hv,hl⟩ := mem_iUnion₂.mp (hs ⟨⟨hu,ht'⟩,ht⟩)
  exact ⟨v,hv,(L_comm _ _).trans_le (show L v.val u < b from hl).le⟩

theorem covering_exists (hd : 2 ≤ d) (hq : q = 0 ∨ q = 1) (hb : 1 ≤ b) (hlt : q < b) :
    ∃ p : Family d, Cover q b p := by
  choose s hs using shell_cover hd hq hb hlt
  let ι := Σ n : ℕ, ↥(s n)
  let p : ι → X d := fun i => i.2.val.val
  have hp (i) : 0 < time (p i) ∧ L (p i) (p i) = q :=
    ⟨i.2.val.property.1,i.2.val.property.2.1⟩
  have hg : GeometricCover q b p := by
    refine ⟨hp,(compact_incidence_iff hq hb hp).mpr (fun R => ?_),fun u hu => ?_⟩
    · obtain ⟨N,hN⟩ := exists_nat_gt (2*R)
      let f (i : Fin N) (v : s i.val) : ι := ⟨i.val,v⟩
      apply (finite_iUnion (fun i => finite_range (f i))).subset
      rintro ⟨n,v⟩ h
      have hh : time v.val.val ≤ R := h
      have ht : n < N := Nat.cast_lt.mp (show (n:ℝ) < N by linarith [v.val.property.2.2])
      exact mem_iUnion.mpr ⟨⟨n,ht⟩,v,rfl⟩
    let n := ⌊time u⌋₊
    obtain ⟨v,hv,hl⟩ := hs n u hu (Nat.floor_le hu.1.le) (Nat.lt_floor_add_one _).le
    exact ⟨⟨n,⟨v,hv⟩⟩,hl⟩
  obtain ⟨e,he⟩ := hg.listing hd hq hb
  exact ⟨_,he⟩

#print axioms covering_exists
end Hyp
