module
public import PackingSurplus

@[expose] public section
open scoped BigOperators

namespace FirstEntryAntichain
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Visits along a deterministic stopped path, including time zero. -/
def Visits (f : V → V) (x y : V) : Prop :=
  ∃ n : ℕ, (f^[n]) x = y

omit [Fintype V] [DecidableEq V] in
theorem visits_refl (f : V → V) (x : V) : Visits f x x := ⟨0, rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem visits_trans {f : V → V} {x y z : V}
    (hxy : Visits f x y) (hyz : Visits f y z) : Visits f x z := by
  obtain ⟨m, hm⟩ := hxy
  obtain ⟨n, hn⟩ := hyz
  refine ⟨n+m, ?_⟩
  rwa [Function.iterate_add_apply, hm]

omit [Fintype V] [DecidableEq V] in
/-- A deterministic path that visits both targets orders them. -/
theorem visits_comparable {f : V → V} {x s t : V}
    (hs : Visits f x s) (ht : Visits f x t) : Visits f s t ∨ Visits f t s := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨n, hn⟩ := ht
  by_cases h : m ≤ n
  · left
    refine ⟨n-m, ?_⟩
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel h]
    exact hn
  · right
    refine ⟨m-n, ?_⟩
    rw [← hn, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hm

omit [Fintype V] [DecidableEq V] in
/-- Strict rank descent off fixed points is a checkable sufficient
condition for stopped-path antisymmetry. -/
theorem visits_antisymm_of_rank (f : V → V) (rank : V → ℕ)
    (hf : ∀ x, f x ≠ x → rank (f x) < rank x) :
    ∀ x y, Visits f x y → Visits f y x → x=y := by
  have h (x : V) (n : ℕ) : rank ((f^[n]) x) ≤ rank x ∧
      (rank ((f^[n]) x) = rank x → (f^[n]) x = x) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        by_cases he : f ((f^[n]) x) = (f^[n]) x
        · rw [he]
          exact ih
        · have hlt := hf _ he
          refine ⟨by omega, ?_⟩
          intro habs
          omega
  rintro x y ⟨n,hn⟩ ⟨m,hm⟩
  have hx := h x n
  have hy := h y m
  rw [hn] at hx
  rw [hm] at hy
  exact (hx.2 (by omega)).symm

/-- Include zero-mass vertices as distinct atoms. This is important on
unary chains, where two different vertices may have identical leaf sets. -/
noncomputable def support (f : V → V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => Visits f x v

omit [DecidableEq V] in
theorem mem_support (f : V → V) (x v : V) :
    x ∈ support f v ↔ Visits f x v := by
  classical
  simp [support]

omit [Fintype V] [DecidableEq V] in
/-- Antichain comparability is tested in the full stopped path, not just
on adjacent depth layers. -/
def Antichain (f : V → V) (A : Finset V) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, s ≠ t → ¬ (Visits f s t ∨ Visits f t s)

omit [DecidableEq V] in
theorem disjoint_support_iff (f : V → V) (s t : V) :
    Disjoint (support f s) (support f t) ↔ ¬ (Visits f s t ∨ Visits f t s) := by
  classical
  rw [Finset.disjoint_left]
  constructor
  · intro h ht
    rcases ht with hst | hts
    · exact h ((mem_support f s s).mpr (visits_refl f s)) ((mem_support f s t).mpr hst)
    · exact h ((mem_support f t s).mpr hts) ((mem_support f t t).mpr (visits_refl f t))
  · intro h x hx hy
    exact h (visits_comparable ((mem_support f x s).mp hx) ((mem_support f x t).mp hy))

omit [DecidableEq V] in
/-- Antisymmetry is exactly the acyclic stopped-path condition needed to
distinguish the support sets, even when leaf mass alone cannot. -/
theorem support_injective (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y) :
    Function.Injective (support f) := by
  intro x y h
  have hx : x ∈ support f x := (mem_support f x x).mpr (visits_refl f x)
  have hy : y ∈ support f y := (mem_support f y y).mpr (visits_refl f y)
  exact hacyc x y ((mem_support f x y).mp (h ▸ hx))
    ((mem_support f y x).mp (h.symm ▸ hy))

noncomputable def menu (f : V → V) : Finset (Finset V) := by
  classical
  exact Finset.univ.image (support f) ∪ Finset.univ.image fun x => ({x} : Finset V)

noncomputable def optionWeight (f : V → V) (m w : V → ℝ) (s : Finset V) : ℝ := by
  classical
  exact if h : ∃ v, support f v = s then w (Classical.choose h) else PackingSurplus.mass m s

omit [DecidableEq V] in
theorem optionWeight_support (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y)
    (m w : V → ℝ) (v : V) :
    optionWeight f m w (support f v) = w v := by
  classical
  unfold optionWeight
  split
  · rename_i h
    congr 1
    exact support_injective f hacyc (Classical.choose_spec h)
  · rename_i h
    exact (h ⟨v,rfl⟩).elim

theorem optionWeight_singleton (f : V → V) (m w : V → ℝ)
    (hLeaf : ∀ v, support f v = {v} → w v = m v) (x : V) :
    optionWeight f m w {x} = m x := by
  classical
  unfold optionWeight
  split
  · rename_i h
    have he := Classical.choose_spec h
    have hv : Classical.choose h ∈ support f (Classical.choose h) :=
      (mem_support f _ _).mpr (visits_refl f _)
    rw [he, Finset.mem_singleton] at hv
    rw [hv]
    apply hLeaf x
    simpa only [hv] using he
  · simp [PackingSurplus.mass]

theorem antichain_pack (f : V → V) (A : Finset V)
    (hA : Antichain f A) :
    PackingSurplus.Pack (menu f) (A.image (support f)) := by
  classical
  constructor
  · intro s hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
  · intro s hs t ht hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact (disjoint_support_iff f v u).mpr (hA v hv u hu (fun h => hne (congrArg (support f) h)))

noncomputable def vertices (f : V → V) (P : Finset (Finset V)) : Finset V := by
  classical
  exact Finset.univ.filter fun v => support f v ∈ P

theorem mem_vertices (f : V → V) (P : Finset (Finset V)) (v : V) :
    v ∈ vertices f P ↔ support f v ∈ P := by
  classical
  simp [vertices]

omit [DecidableEq V] in
theorem pack_antichain (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y)
    {P : Finset (Finset V)} (hP : PackingSurplus.Pack (menu f) P) :
    Antichain f (vertices f P) := by
  intro s hs t ht hne
  exact (disjoint_support_iff f s t).mp
    (hP.2 _ ((mem_vertices f P s).mp hs) _ ((mem_vertices f P t).mp ht)
      (fun h => hne (support_injective f hacyc h)))

noncomputable def vertexValue (w : V → ℝ) (A : Finset V) : ℝ := ∑ v ∈ A, w v
noncomputable def vertexSurplus (f : V → V) (m w : V → ℝ) (A : Finset V) : ℝ :=
  ∑ v ∈ A, (w v - PackingSurplus.mass m (support f v))

theorem value_image (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y)
    (m w : V → ℝ) (A : Finset V) :
    PackingSurplus.value (optionWeight f m w) (A.image (support f)) = vertexValue w A := by
  classical
  unfold PackingSurplus.value vertexValue
  rw [Finset.sum_image (fun _ _ _ _ h => support_injective f hacyc h)]
  apply Finset.sum_congr rfl
  intro v _
  exact optionWeight_support f hacyc m w v

theorem surplus_image (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y)
    (m w : V → ℝ) (A : Finset V) :
    PackingSurplus.surplus m (optionWeight f m w) (A.image (support f)) =
      vertexSurplus f m w A := by
  classical
  unfold PackingSurplus.surplus vertexSurplus
  rw [Finset.sum_image (fun _ _ _ _ h => support_injective f hacyc h)]
  apply Finset.sum_congr rfl
  intro v _
  rw [optionWeight_support f hacyc]

theorem image_vertices (f : V → V) (P : Finset (Finset V)) :
    (vertices f P).image (support f) = P.filter (fun s => ∃ v, support f v = s) := by
  classical
  ext s
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(mem_vertices f P v).mp hv, v, rfl⟩
  · rintro ⟨hs, v, rfl⟩
    exact ⟨v, (mem_vertices f P v).mpr hs, rfl⟩

/-- Zero-mass singleton atoms inserted to distinguish unary ancestors
carry no reward. Removing them preserves both totals exactly. -/
theorem discard_dummy (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y)
    (m w : V → ℝ) (hInternal : ∀ v, support f v ≠ {v} → m v = 0)
    {P : Finset (Finset V)} (hP : PackingSurplus.Pack (menu f) P) :
    PackingSurplus.value (optionWeight f m w) P = vertexValue w (vertices f P) ∧
    PackingSurplus.surplus m (optionWeight f m w) P = vertexSurplus f m w (vertices f P) := by
  classical
  have hd : ∀ s ∈ P, (¬ ∃ v, support f v = s) →
      optionWeight f m w s = 0 ∧ PackingSurplus.mass m s = 0 := by
    intro s hs hn
    have hm := hP.1 hs
    unfold menu at hm
    rcases Finset.mem_union.mp hm with hv | hv
    · obtain ⟨v, _, he⟩ := Finset.mem_image.mp hv
      exact (hn ⟨v, he⟩).elim
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      have hz := hInternal v (fun h => hn ⟨v,h⟩)
      have he : PackingSurplus.mass m {v} = 0 := by simpa [PackingSurplus.mass] using hz
      exact ⟨by simp [optionWeight, hn, he],he⟩
  rw [← value_image f hacyc m w, ← surplus_image f hacyc m w, image_vertices]
  have hval := Finset.sum_filter_add_sum_filter_not P
    (fun s => ∃ v, support f v = s) (optionWeight f m w)
  have hsur := Finset.sum_filter_add_sum_filter_not P
    (fun s => ∃ v, support f v = s) (fun s => optionWeight f m w s - PackingSurplus.mass m s)
  have hv : (∑ s ∈ P.filter (fun s => ¬ ∃ v, support f v = s), optionWeight f m w s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    exact (hd s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2).1
  have hs : (∑ s ∈ P.filter (fun s => ¬ ∃ v, support f v = s),
      (optionWeight f m w s - PackingSurplus.mass m s)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨a,b⟩ := hd s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
    rw [a,b,sub_self]
  unfold PackingSurplus.value PackingSurplus.surplus
  rw [hv, add_zero] at hval
  rw [hs, add_zero] at hsur
  exact ⟨hval.symm,hsur.symm⟩

/-- Exact attained finite first-entry antichain capacity. Nonnegative mass
is carried by actual leaves, whose rewards saturate their singleton mass.
The arbitrary rewards at internal vertices contribute only their positive
excess, subject to the original path-antichain constraint. -/
theorem exact_antichain_maxima (f : V → V)
    (hacyc : ∀ x y, Visits f x y → Visits f y x → x=y)
    (m w : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (hInternal : ∀ v, support f v ≠ {v} → m v = 0)
    (hLeaf : ∀ v, support f v = {v} → w v = m v) :
    ∃ A B : Finset V, Antichain f A ∧ Antichain f B ∧
      (∀ v ∈ B, 0 < w v - PackingSurplus.mass m (support f v)) ∧
      (∀ P, Antichain f P → vertexValue w P ≤ vertexValue w A) ∧
      (∀ P, Antichain f P → vertexSurplus f m w P ≤ vertexSurplus f m w B) ∧
      vertexValue w A = PackingSurplus.mass m Finset.univ + vertexSurplus f m w B := by
  classical
  obtain ⟨A,B,ha,hb,hpos,hbest,hbestS,heq⟩ :=
    PackingSurplus.exact_maxima m (optionWeight f m w) (menu f) Finset.univ
      (fun v _ => hm v) (fun s _ => Finset.subset_univ s)
      (fun x _ => ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩),
        optionWeight_singleton f m w hLeaf x⟩)
  have hva := discard_dummy f hacyc m w hInternal ha
  have hvb := discard_dummy f hacyc m w hInternal hb
  refine ⟨vertices f A, vertices f B, pack_antichain f hacyc ha, pack_antichain f hacyc hb,
    ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h := hpos _ ((mem_vertices f B v).mp hv)
    rwa [optionWeight_support f hacyc] at h
  · intro P hp
    have h := hbest _ (antichain_pack f P hp)
    rwa [value_image f hacyc m w, hva.1] at h
  · intro P hp
    have h := hbestS _ (antichain_pack f P hp)
    rwa [surplus_image f hacyc m w, hvb.2] at h
  · rwa [hva.1, hvb.2] at heq

omit [Fintype V] [DecidableEq V] in
theorem visits_iff_of_idempotent (f : V → V) (hf : ∀ x, f (f x) = f x) (x y : V) :
    Visits f x y ↔ x=y ∨ f x=y := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact Or.inl h
    | succ n =>
        right
        have he (k : ℕ) : (f^[k+1]) x = f x := by
          induction k with
          | zero => simp
          | succ k ih =>
              rw [Function.iterate_succ_apply', ih, hf]
        simpa only [he n] using h
  · rintro (h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,by simpa using h⟩

/- Actual anchored greedy endpoint n=5, with index i standing for offset i+1.
The direct test is exactly ProblemSpec.offset_selected_iff, translated
to this finite range. The rejected offset 3 has earlier selected owner 1.
No asymptotic arithmetic conclusion follows from the test. -/
def owner5 : Fin 4 → Fin 4 := ![0,1,0,3]

theorem greedy5_exact : ∀ i : Fin 4,
    i ≠ 2 ↔ Nat.Coprime (5-(i.val+1)) 5 ∧
      (∀ j : Fin 4, j < i → j ≠ 2 → Nat.Coprime (5-(i.val+1)) (5-(j.val+1))) := by
  decide

theorem owner5_exact : ∀ i : Fin 4,
    (i≠2 → owner5 i=i) ∧
    (i=2 → owner5 i < i ∧ owner5 i ≠ 2 ∧
      ¬ Nat.Coprime (5-(i.val+1)) (5-((owner5 i).val+1))) := by
  decide

theorem owner5_idempotent : ∀ i, owner5 (owner5 i)=owner5 i := by decide

theorem owner5_support : support owner5 0 = {0,2} := by
  classical
  ext i
  rw [mem_support,visits_iff_of_idempotent owner5 owner5_idempotent]
  fin_cases i <;> decide

noncomputable def reciprocal5 : Fin 4 → ℝ := ![1,1/2,1/3,1/4]
noncomputable def terminal5 : Fin 4 → ℝ := ![0,1/2,1/3,1/4]

/-- With an actual greedy blocker at a single endpoint, the owner has
reciprocal mass 1 but its terminal-descendant mass is only 1/3. Summing
both depths is not disjoint first-entry accounting. -/
theorem owner5_positive_surplus :
    reciprocal5 0 - PackingSurplus.mass terminal5 (support owner5 0) = 2/3 := by
  rw [owner5_support]
  norm_num [reciprocal5,terminal5,PackingSurplus.mass,Finset.sum_insert]

theorem owner5_not_antichain : ¬ Antichain owner5 ({0,2} : Finset (Fin 4)) := by
  intro h
  apply h 2 (by simp) 0 (by simp) (by decide)
  left
  exact ⟨1, by decide⟩

/-- The actual selected roots attain the maximum first-entry antichain
reward at this endpoint; the rejected descendant cannot be counted with
its owner. In contrast all four offset reciprocals sum to 25/12. -/
theorem owner5_capacity :
    (∀ A : Finset (Fin 4), Antichain owner5 A → vertexValue reciprocal5 A ≤ 7/4) ∧
    (∃ A : Finset (Fin 4), Antichain owner5 A ∧ vertexValue reciprocal5 A = 7/4) ∧
    vertexValue reciprocal5 Finset.univ = 25/12 := by
  have hnonneg (i : Fin 4) : 0 ≤ reciprocal5 i := by
    fin_cases i <;> norm_num [reciprocal5]
  have hcomp : Visits owner5 2 0 := ⟨1, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    by_cases h0 : (0 : Fin 4) ∈ A
    · have h2 : (2 : Fin 4) ∉ A := fun ht =>
        hA 2 ht 0 h0 (by decide) (Or.inl hcomp)
      have hsub : A ⊆ ({0,1,3} : Finset (Fin 4)) := by
        intro i hi
        fin_cases i
        · decide
        · decide
        · exact (h2 hi).elim
        · decide
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnonneg i)
      change vertexValue reciprocal5 A ≤ vertexValue reciprocal5 {0,1,3} at h
      have he : vertexValue reciprocal5 ({0,1,3} : Finset (Fin 4)) = 7/4 := by
        norm_num [vertexValue,reciprocal5,Finset.sum_insert]
      rwa [he] at h
    · have hsub : A ⊆ ({1,2,3} : Finset (Fin 4)) := by
        intro i hi
        fin_cases i
        · exact (h0 hi).elim
        · decide
        · decide
        · decide
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnonneg i)
      change vertexValue reciprocal5 A ≤ vertexValue reciprocal5 {1,2,3} at h
      have he : vertexValue reciprocal5 ({1,2,3} : Finset (Fin 4)) = 13/12 := by
        norm_num [vertexValue,reciprocal5,Finset.sum_insert]
      rw [he] at h
      linarith
  · refine ⟨{0,1,3}, ?_, ?_⟩
    · intro s hs t ht hne h
      have hs' : s ≠ 2 := by
        intro he
        rw [he] at hs
        exact (by decide : (2:Fin 4) ∉ ({0,1,3}:Finset (Fin 4))) hs
      have ht' : t ≠ 2 := by
        intro he
        rw [he] at ht
        exact (by decide : (2:Fin 4) ∉ ({0,1,3}:Finset (Fin 4))) ht
      have hfs := (owner5_exact s).1 hs'
      have hft := (owner5_exact t).1 ht'
      rcases h with hst | hts
      · rw [visits_iff_of_idempotent owner5 owner5_idempotent, hfs] at hst
        exact hne (hst.elim id id)
      · rw [visits_iff_of_idempotent owner5 owner5_idempotent, hft] at hts
        exact hne (hts.elim id id).symm
    · norm_num [vertexValue,reciprocal5,Finset.sum_insert]
  · norm_num [vertexValue,reciprocal5,Fin.sum_univ_succ]

#print axioms visits_refl
#print axioms visits_trans
#print axioms visits_comparable
#print axioms visits_antisymm_of_rank
#print axioms disjoint_support_iff
#print axioms support_injective
#print axioms optionWeight_support
#print axioms optionWeight_singleton
#print axioms antichain_pack
#print axioms pack_antichain
#print axioms value_image
#print axioms surplus_image
#print axioms image_vertices
#print axioms discard_dummy
#print axioms exact_antichain_maxima
#print axioms visits_iff_of_idempotent
#print axioms greedy5_exact
#print axioms owner5_exact
#print axioms owner5_support
#print axioms owner5_positive_surplus
#print axioms owner5_not_antichain
#print axioms owner5_capacity
end FirstEntryAntichain
