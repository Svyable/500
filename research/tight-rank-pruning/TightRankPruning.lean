module
public import Mathlib

@[expose] public section

/-!
# The sharp finite-field threshold for preserving tight subspace constraints

The strict-cardinality union bound in Mathlib is used to find a point
outside all but one submodule. A projective pencil supplies the final
point even at equality. The dual application is the hyperplane-pruning
step in Li's four-test rank interpolation (Dec 2026).
-/
open scoped BigOperators
namespace TightRankPruning
open Set

variable {K M ι : Type*} [Field K] [Fintype K] [AddCommGroup M] [Module K M]

/-- At most q proper linear subspaces cannot cover a vector space over F_q.
No finite-dimensional assumption is needed. -/
theorem exists_avoiding_of_card_le [Fintype ι]
    (p : ι → Submodule K M) (hp : ∀ i, p i ≠ ⊤)
    (hc : Fintype.card ι ≤ Fintype.card K) :
    ∃ x : M, ∀ i, x ∉ p i := by
  classical
  by_cases he : IsEmpty ι
  · exact ⟨0, fun i => (he.false i).elim⟩
  have hi : Nonempty ι := not_isEmpty_iff.mp he
  let i0 : ι := Classical.choice hi
  let S := Finset.univ.erase i0
  have hS : S.card < Fintype.card K := by
    dsimp [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0),Finset.card_univ]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  have hS' : (S.card : ENat) < ENat.card K := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hS
  have hU := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt S p hp hS'
  obtain ⟨x,hx⟩ : ∃ x : M, x ∉ ⋃ i ∈ S, (p i : Set M) := by
    by_contra! h
    apply (Set.ssubset_univ_iff.mp hU)
    ext z
    simp [h z]
  have hx' : ∀ i, i ≠ i0 → x ∉ p i := by
    intro i hne hm
    apply hx
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨by simp [S,hne],hm⟩⟩
  by_cases hx0 : x ∈ p i0
  · have hne_top := hp i0
    obtain ⟨y,hy⟩ : ∃ y : M, y ∉ p i0 := by
      by_contra! h
      apply hne_top
      ext z
      simp [h z]
    let probe (t : K) : M := if t=0 then y else x+t • y
    have hp0 : ∀ t, probe t ∉ p i0 := by
      intro t ht
      by_cases ht0 : t=0
      · exact hy (by simpa [probe,ht0] using ht)
      · have ht' : x+t • y ∈ p i0 := by simpa [probe,ht0] using ht
        rw [(p i0).add_mem_iff_right hx0, (p i0).smul_mem_iff ht0] at ht'
        exact hy ht'
    by_contra! hall
    choose f hf using fun t : K => hall (probe t)
    have hfne : ∀ t, f t ≠ i0 := by
      intro t h
      exact hp0 t (by simpa only [h] using hf t)
    let F : K → ↥S := fun t => ⟨f t, by simp [S,hfne t]⟩
    have hF : Function.Injective F := by
      intro t u htu
      have hfu : f t = f u := congrArg Subtype.val htu
      have ht := hf t
      have hu : probe u ∈ p (f t) := by rw [hfu]; exact hf u
      have hxi := hx' (f t) (hfne t)
      by_contra! htu'
      by_cases ht0 : t=0
      · have hu0 : u≠0 := by intro h; exact htu' (ht0.trans h.symm)
        have hym : y ∈ p (f t) := by simpa [probe,ht0] using ht
        have hu' : x+u • y ∈ p (f t) := by simpa [probe,hu0] using hu
        rw [(p (f t)).add_mem_iff_left ((p (f t)).smul_mem u hym)] at hu'
        exact hxi hu'
      · have ht' : x+t • y ∈ p (f t) := by simpa [probe,ht0] using ht
        by_cases hu0 : u=0
        · have hym : y ∈ p (f t) := by simpa [probe,hu0] using hu
          rw [(p (f t)).add_mem_iff_left ((p (f t)).smul_mem t hym)] at ht'
          exact hxi ht'
        · have hu' : x+u • y ∈ p (f t) := by simpa [probe,hu0] using hu
          have hd : (t-u) • y ∈ p (f t) := by
            convert (p (f t)).sub_mem ht' hu' using 1
            module
          have hym := ((p (f t)).smul_mem_iff (sub_ne_zero.mpr htu')).mp hd
          rw [(p (f t)).add_mem_iff_left ((p (f t)).smul_mem t hym)] at ht'
          exact hxi ht'
    have hcard := Fintype.card_le_of_injective F hF
    rw [Fintype.card_coe] at hcard
    omega
  · refine ⟨x,?_⟩
    intro i
    by_cases h : i=i0
    · subst i
      exact hx0
    · exact hx' i h

/-- A simultaneous dual separator, at the sharp finite-field cardinality. -/
theorem dual_avoid_of_card_le [Fintype ι] (v : ι → M)
    (hv : ∀ i, v i ≠ 0) (hc : Fintype.card ι ≤ Fintype.card K) :
    ∃ f : Module.Dual K M, ∀ i, f (v i) ≠ 0 := by
  let p (i : ι) := LinearMap.ker (Module.Dual.eval K M (v i))
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i ht
    have h : ∀ f : Module.Dual K M, f (v i)=0 := by
      intro f
      have hf : f ∈ p i := by rw [ht]; exact Submodule.mem_top
      simpa [p] using hf
    exact hv i ((Module.forall_dual_apply_eq_zero_iff K (v i)).mp h)
  obtain ⟨f,hf⟩ := exists_avoiding_of_card_le p hp hc
  exact ⟨f,fun i => by simpa [p] using hf i⟩

/-- One preserved witness is enough for the shrunken subspace and the old
constraint space to span the whole original ambient subspace. -/
omit [Fintype K] in
theorem ker_sup_eq_top (f : Module.Dual K M) (s : Submodule K M)
    {v : M} (hv : v ∈ s) (hn : f v ≠ 0) :
    LinearMap.ker f ⊔ s = ⊤ := by
  apply top_unique
  intro x _
  refine Submodule.mem_sup.mpr ⟨x-(f x/f v) • v,?_,(f x/f v) • v,
    s.smul_mem _ hv,sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]

/-- A single hyperplane can protect the whole family of tight witnesses. -/
theorem simultaneous_pruning [Fintype ι] [Nonempty ι]
    (s : ι → Submodule K M) (v : ι → M)
    (hv : ∀ i, v i ∈ s i ∧ v i ≠ 0)
    (hc : Fintype.card ι ≤ Fintype.card K) :
    ∃ f : Module.Dual K M, LinearMap.ker f ≠ ⊤ ∧
      ∀ i, f (v i) ≠ 0 ∧ LinearMap.ker f ⊔ s i = ⊤ := by
  obtain ⟨f,hf⟩ := dual_avoid_of_card_le v (fun i => (hv i).2) hc
  refine ⟨f,?_,fun i => ⟨hf i,ker_sup_eq_top f (s i) (hv i).1 (hf i)⟩⟩
  intro ht
  let i := Classical.choice (inferInstance : Nonempty ι)
  have hm : v i ∈ LinearMap.ker f := by rw [ht]; exact Submodule.mem_top
  exact hf i (LinearMap.mem_ker.mp hm)

/-- Three tests over the two-element field cannot always be separated. -/
theorem binary_three_impossible :
    ¬ ∃ f : Module.Dual (ZMod 2) (ZMod 2 × ZMod 2),
      f (1,0) ≠ 0 ∧ f (0,1) ≠ 0 ∧ f (1,1) ≠ 0 := by
  rintro ⟨f,hx,hy,hxy⟩
  have h : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b=0 := by decide
  have he : ((1,1) : ZMod 2 × ZMod 2) = (1,0)+(0,1) := by decide
  apply hxy
  rw [he,map_add]
  exact h _ _ hx hy

end TightRankPruning

#print axioms TightRankPruning.exists_avoiding_of_card_le
#print axioms TightRankPruning.dual_avoid_of_card_le
#print axioms TightRankPruning.ker_sup_eq_top
#print axioms TightRankPruning.simultaneous_pruning
#print axioms TightRankPruning.binary_three_impossible
