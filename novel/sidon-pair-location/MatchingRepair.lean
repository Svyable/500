import InsertionRepair

/-!
# Exact matching reduction for Sidon insertion

The graph vertices are the distinct mixed certificates. Two vertices are
adjacent when they share an old element. Matching is encoded as a
permutation of the certificate list into singleton and adjacent-pair blocks.
This avoids importing graph libraries and retains the full finite semantics.
-/

namespace SidonInsertionRepair

open SidonPairLocation

def Hits (v : Nat) (c : Triple) : Prop :=
  c.head = v ∨ c.lo = v ∨ c.hi = v

instance (v : Nat) (c : Triple) : Decidable (Hits v c) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def Covers (D : List Nat) (L : List Triple) : Prop :=
  ∀ c ∈ L, ∃ v ∈ D, Hits v c

/-- Number of paired blocks in a matching, allowing arbitrary ordering
of the vertices. On a duplicate-free list, all paired vertices are distinct. -/
inductive Pairing : List Triple → Nat → Prop
  | nil : Pairing [] 0
  | single (c : Triple) {L : List Triple} {m : Nat} :
      Pairing L m → Pairing (c :: L) m
  | pair (c e : Triple) (v : Nat) {L : List Triple} {m : Nat} :
      Hits v c → Hits v e → Pairing L m → Pairing (c :: e :: L) (m+1)
  | reorder {L L' : List Triple} {m : Nat} :
      L.Perm L' → Pairing L m → Pairing L' m

def avoid (v : Nat) (L : List Triple) : List Triple :=
  L.filter fun c => !decide (Hits v c)

theorem mem_avoid (v : Nat) (L : List Triple) (c : Triple) :
    c ∈ avoid v L ↔ c ∈ L ∧ ¬ Hits v c := by
  simp [avoid]

/-- A pairing with m pairs induces a cover of cost exactly |L|-m,
counting the selected labels as a list (duplicates allowed). -/
theorem pairing_to_cover {L : List Triple} {m : Nat} (hm : Pairing L m) :
    ∃ D : List Nat, Covers D L ∧ D.length + m = L.length := by
  induction hm with
  | nil =>
    exact ⟨[], by simp [Covers], rfl⟩
  | @single c L m h ih =>
    obtain ⟨D, hD, hn⟩ := ih
    refine ⟨c.head :: D, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with he | he
      · exact ⟨c.head, List.mem_cons_self, Or.inl (congrArg Triple.head he)⟩
      · obtain ⟨v, hv, hh⟩ := hD e he
        exact ⟨v, List.mem_cons_of_mem _ hv, hh⟩
    · simp only [List.length_cons]
      omega
  | @pair c e v L m hc he h ih =>
    obtain ⟨D, hD, hn⟩ := ih
    refine ⟨v :: D, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · exact ⟨v, List.mem_cons_self, hz.symm ▸ hc⟩
      · rcases List.mem_cons.mp hz with hz | hz
        · exact ⟨v, List.mem_cons_self, hz.symm ▸ he⟩
        · obtain ⟨w, hw, hh⟩ := hD z hz
          exact ⟨w, List.mem_cons_of_mem _ hw, hh⟩
    · simp only [List.length_cons]
      omega
  | @reorder L L' m hp h ih =>
    obtain ⟨D, hD, hn⟩ := ih
    exact ⟨D, fun c hc => hD c (hp.mem_iff.mpr hc), hn.trans hp.length_eq⟩

private theorem small_prepend (v : Nat) (U V : List Triple) (m : Nat)
    (hu : U.length ≤ 2) (hh : ∀ c ∈ U, Hits v c) (hm : Pairing V m) :
    ∃ n, Pairing (U ++ V) n ∧ U.length + m ≤ n + 1 := by
  cases U with
  | nil => exact ⟨m, hm, by simp⟩
  | cons c U =>
    cases U with
    | nil => exact ⟨m, .single c hm, by simp [Nat.add_comm]⟩
    | cons e U =>
      have h0 : U.length = 0 := by
        simp only [List.length_cons] at hu
        omega
      have he : U = [] := List.eq_nil_of_length_eq_zero h0
      subst U
      refine ⟨m+1, .pair c e v (hh c List.mem_cons_self)
        (hh e (List.mem_cons_of_mem _ List.mem_cons_self)) hm, ?_⟩
      simp only [List.length_cons, List.length_nil]
      omega

/-- The reverse direction uses the certified degree-two ownership bound:
each deleted label can hit at most two remaining certificates. -/
theorem cover_to_pairing {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (D : List Nat) (L : List Triple) (hn : L.Nodup)
    (hv : ∀ c ∈ L, Valid A x c) (hcover : Covers D L) :
    ∃ m, Pairing L m ∧ L.length ≤ D.length + m := by
  induction D generalizing L with
  | nil =>
    cases L with
    | nil => exact ⟨0, .nil, by simp⟩
    | cons c cs =>
      obtain ⟨v, hm, _⟩ := hcover c List.mem_cons_self
      simp at hm
  | cons v D ih =>
    let p : Triple → Bool := fun c => decide (Hits v c)
    let U := L.filter p
    let V := avoid v L
    have hUn : U.Nodup := List.Pairwise.filter _ hn
    have hVn : V.Nodup := List.Pairwise.filter _ hn
    have hUv : ∀ c ∈ U, Valid A x c := fun c hc =>
      hv c (List.mem_filter.mp hc).1
    have hVv : ∀ c ∈ V, Valid A x c := fun c hc =>
      hv c ((mem_avoid v L c).mp hc).1
    have hUh : ∀ c ∈ U, Hits v c := by
      intro c hc
      have h := (List.mem_filter.mp hc).2
      simpa [p] using h
    have hUlen : U.length ≤ 2 := by
      have h := cover_bound hA hx [v] U hUn hUv (by
        intro c hc
        simpa [Hits] using hUh c hc)
      simpa using h
    have hVc : Covers D V := by
      intro c hc
      obtain ⟨hcL, hno⟩ := (mem_avoid v L c).mp hc
      obtain ⟨w, hw, hh⟩ := hcover c hcL
      rcases List.mem_cons.mp hw with he | he
      · exact (hno (he ▸ hh)).elim
      · exact ⟨w, he, hh⟩
    obtain ⟨m, hm, hM⟩ := ih V hVn hVv hVc
    obtain ⟨n, hp, hP⟩ := small_prepend v U V m hUlen hUh hm
    have hperm : (U ++ V).Perm L := List.filter_append_perm p L
    have hlen := hperm.length_eq
    simp only [List.length_append] at hlen
    refine ⟨n, .reorder hperm hp, ?_⟩
    simp only [List.length_cons]
    omega

/-- Exact budget equivalence for a collision graph, without invoking
an optimization oracle. The witness m is the size of a matching. -/
theorem cover_budget_iff {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (L : List Triple) (hn : L.Nodup) (hv : ∀ c ∈ L, Valid A x c) (k : Nat) :
    (∃ D : List Nat, D.length ≤ k ∧ Covers D L) ↔
    (∃ m, Pairing L m ∧ L.length ≤ k + m) := by
  constructor
  · rintro ⟨D, hk, hD⟩
    obtain ⟨m, hm, h⟩ := cover_to_pairing hA hx D L hn hv hD
    exact ⟨m, hm, by omega⟩
  · rintro ⟨m, hm, hk⟩
    obtain ⟨D, hD, h⟩ := pairing_to_cover hm
    exact ⟨D, by omega, hD⟩

theorem mixed_budget_iff {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (k : Nat) :
    (∃ D : List Nat, D.length ≤ k ∧ Covers D (collisions A x)) ↔
    (∃ m, Pairing (collisions A x) m ∧ (collisions A x).length ≤ k + m) :=
  cover_budget_iff hA hx _ (collisions_nodup A x)
    (fun c hc => (mem_collisions A x c).mp hc) k

def MidpointCovered (A : List Nat) (x : Nat) (D : List Nat) : Prop :=
  ∀ b ∈ A, ∀ c ∈ A, x+x = b+c → b ∈ D ∨ c ∈ D

theorem mem_remaining (A D : List Nat) (a : Nat) :
    a ∈ remaining A D ↔ a ∈ A ∧ a ∉ D := by
  simp [remaining]

/-- The three possible placements of the new vertex in a bad sum give
the complete criterion: all mixed certificates and the midpoint must be hit. -/
theorem insertion_iff_covers {A D : List Nat} {x : Nat}
    (hA : IsSidon A) (hx : x ∉ A) :
    IsSidon (x :: remaining A D) ↔
      Covers D (collisions A x) ∧ MidpointCovered A x D := by
  constructor
  · intro hR
    have keep (a : Nat) (ha : a ∈ A) (hd : a ∉ D) :
        a ∈ x :: remaining A D :=
      List.mem_cons_of_mem x ((mem_remaining A D a).mpr ⟨ha, hd⟩)
    constructor
    · intro p hp
      have h := (mem_collisions A x p).mp hp
      by_cases hh : p.head ∈ D
      · exact ⟨p.head, hh, Or.inl rfl⟩
      · by_cases hl : p.lo ∈ D
        · exact ⟨p.lo, hl, Or.inr (Or.inl rfl)⟩
        · by_cases hr : p.hi ∈ D
          · exact ⟨p.hi, hr, Or.inr (Or.inr rfl)⟩
          · rcases hR x List.mem_cons_self p.head (keep _ h.1 hh)
                p.lo (keep _ h.2.1 hl) p.hi (keep _ h.2.2.1 hr) h.2.2.2.2 with he | he
            · exact (hx (he.1.symm ▸ h.2.1)).elim
            · exact (hx (he.1.symm ▸ h.2.2.1)).elim
    · intro b hb c hc he
      by_cases hd : b ∈ D
      · exact Or.inl hd
      · by_cases hd' : c ∈ D
        · exact Or.inr hd'
        · rcases hR x List.mem_cons_self x List.mem_cons_self b (keep _ hb hd)
              c (keep _ hc hd') he with h | h
          · exact (hx (h.1.symm ▸ hb)).elim
          · exact (hx (h.1.symm ▸ hc)).elim
  · rintro ⟨hcover, hmid⟩
    let R := remaining A D
    have old (a : Nat) (ha : a ∈ R) : a ∈ A :=
      ((mem_remaining A D a).mp ha).1
    have retained (a : Nat) (ha : a ∈ R) : a ∉ D :=
      ((mem_remaining A D a).mp ha).2
    have mixed (a b c : Nat) (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) :
        x+a ≠ b+c := by
      intro he
      by_cases hbc : b ≤ c
      · have hp : (⟨a,b,c⟩ : Triple) ∈ collisions A x :=
          (mem_collisions A x _).mpr ⟨old a ha, old b hb, old c hc, hbc, he⟩
        obtain ⟨v, hv, hh⟩ := hcover _ hp
        rcases hh with hh | hh | hh
        · exact retained a ha (by change a = v at hh; rw [hh]; exact hv)
        · exact retained b hb (by change b = v at hh; rw [hh]; exact hv)
        · exact retained c hc (by change c = v at hh; rw [hh]; exact hv)
      · have hp : (⟨a,c,b⟩ : Triple) ∈ collisions A x :=
          (mem_collisions A x _).mpr ⟨old a ha, old c hc, old b hb, by change c ≤ b; omega, by change x+a = c+b; omega⟩
        obtain ⟨v, hv, hh⟩ := hcover _ hp
        rcases hh with hh | hh | hh
        · exact retained a ha (by change a = v at hh; rw [hh]; exact hv)
        · exact retained c hc (by change c = v at hh; rw [hh]; exact hv)
        · exact retained b hb (by change b = v at hh; rw [hh]; exact hv)
    have midpoint (b c : Nat) (hb : b ∈ R) (hc : c ∈ R) :
        x+x ≠ b+c := by
      intro he
      rcases hmid b (old b hb) c (old c hc) he with hd | hd
      · exact retained b hb hd
      · exact retained c hc hd
    intro a ha b hb c hc d hd he
    rcases List.mem_cons.mp ha with hax | ha
    · subst a
      rcases List.mem_cons.mp hb with hbx | hb
      · subst b
        rcases List.mem_cons.mp hc with hcx | hc
        · subst c
          left; constructor <;> omega
        · rcases List.mem_cons.mp hd with hdx | hd
          · subst d
            right; constructor <;> omega
          · exact (midpoint c d hc hd he).elim
      · rcases List.mem_cons.mp hc with hcx | hc
        · subst c
          left; constructor <;> omega
        · rcases List.mem_cons.mp hd with hdx | hd
          · subst d
            right; constructor <;> omega
          · exact (mixed b c d hb hc hd he).elim
    · rcases List.mem_cons.mp hb with hbx | hb
      · subst b
        rcases List.mem_cons.mp hc with hcx | hc
        · subst c
          right; constructor <;> omega
        · rcases List.mem_cons.mp hd with hdx | hd
          · subst d
            left; constructor <;> omega
          · exact (mixed a c d ha hc hd (by omega)).elim
      · rcases List.mem_cons.mp hc with hcx | hc
        · subst c
          rcases List.mem_cons.mp hd with hdx | hd
          · subst d
            exact (midpoint a b ha hb (by omega)).elim
          · exact (mixed d a b hd ha hb (by omega)).elim
        · rcases List.mem_cons.mp hd with hdx | hd
          · subst d
            exact (mixed c a b hc ha hb (by omega)).elim
          · exact hA a (old a ha) b (old b hb) c (old c hc) d (old d hd) he

/-- In the absence of a midpoint, the matching criterion is exactly
the full insertion budget, not merely the mixed-collision budget. -/
theorem no_midpoint_budget_iff {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A)
    (hmid : ∀ b ∈ A, ∀ c ∈ A, x+x ≠ b+c) (k : Nat) :
    (∃ D : List Nat, D.length ≤ k ∧ IsSidon (x :: remaining A D)) ↔
      (∃ m, Pairing (collisions A x) m ∧ (collisions A x).length ≤ k + m) := by
  rw [← mixed_budget_iff hA hx k]
  constructor
  · rintro ⟨D, hk, h⟩
    exact ⟨D, hk, ((insertion_iff_covers hA hx).mp h).1⟩
  · rintro ⟨D, hk, h⟩
    exact ⟨D, hk, (insertion_iff_covers hA hx).mpr
      ⟨h, fun b hb c hc he => (hmid b hb c hc he).elim⟩⟩

/-- Fix one known midpoint pair. Sidon uniqueness implies that all
midpoint constraints are the same unordered pair. Pay for one endpoint
and then solve the residual mixed-collision graph. -/
theorem midpoint_budget_iff {A : List Nat} {x b c : Nat}
    (hA : IsSidon A) (hx : x ∉ A) (hb : b ∈ A) (hc : c ∈ A)
    (he : x+x = b+c) (k : Nat) :
    (∃ D : List Nat, D.length ≤ k ∧ IsSidon (x :: remaining A D)) ↔
      (∃ v, (v = b ∨ v = c) ∧ ∃ m,
        Pairing (avoid v (collisions A x)) m ∧
        (avoid v (collisions A x)).length + 1 ≤ k + m) := by
  have hn (v : Nat) : (avoid v (collisions A x)).Nodup :=
    List.Pairwise.filter _ (collisions_nodup A x)
  have hv (v : Nat) (p : Triple) (hp : p ∈ avoid v (collisions A x)) :
      Valid A x p :=
    (mem_collisions A x p).mp ((mem_avoid v _ p).mp hp).1
  constructor
  · rintro ⟨D, hk, hR⟩
    obtain ⟨hcover, hmid⟩ := (insertion_iff_covers hA hx).mp hR
    have hd := hmid b hb c hc he
    have hex : ∃ v, (v = b ∨ v = c) ∧ v ∈ D := by
      rcases hd with hd | hd
      · exact ⟨b, Or.inl rfl, hd⟩
      · exact ⟨c, Or.inr rfl, hd⟩
    obtain ⟨v, hbc, hD⟩ := hex
    have hres : Covers (D.erase v) (avoid v (collisions A x)) := by
      intro p hp
      obtain ⟨hp', hno⟩ := (mem_avoid v _ p).mp hp
      obtain ⟨w, hw, hh⟩ := hcover p hp'
      have hwv : w ≠ v := fun h => hno (h ▸ hh)
      exact ⟨w, (List.mem_erase_of_ne hwv).mpr hw, hh⟩
    obtain ⟨m, hm, hlen⟩ := cover_to_pairing hA hx (D.erase v)
      _ (hn v) (hv v) hres
    have hdel := List.length_erase_of_mem hD
    have hpos : 0 < D.length := List.length_pos_iff_exists_mem.mpr ⟨v,hD⟩
    exact ⟨v, hbc, m, hm, by omega⟩
  · rintro ⟨v, hbc, m, hm, hk⟩
    obtain ⟨D, hD, hlen⟩ := pairing_to_cover hm
    refine ⟨v :: D, by simp only [List.length_cons]; omega, ?_⟩
    apply (insertion_iff_covers hA hx).mpr
    constructor
    · intro p hp
      by_cases hh : Hits v p
      · exact ⟨v, List.mem_cons_self, hh⟩
      · obtain ⟨w, hw, he'⟩ := hD p ((mem_avoid v _ p).mpr ⟨hp, hh⟩)
        exact ⟨w, List.mem_cons_of_mem _ hw, he'⟩
    · intro b' hb' c' hc' he'
      have hsum : b+c = b'+c' := by omega
      have hu := hA b hb c hc b' hb' c' hc' hsum
      rcases hbc with hbc | hbc
      · rcases hu with hu | hu
        · exact Or.inl (by simp [← hu.1, ← hbc])
        · exact Or.inr (by simp [← hu.1, ← hbc])
      · rcases hu with hu | hu
        · exact Or.inr (by simp [← hu.2, ← hbc])
        · exact Or.inl (by simp [← hu.2, ← hbc])

-- Negative control: A={0,2}, x=1 has no mixed obstruction but has a midpoint.
example : collisions [0,2] 1 = [] := by decide
example : checkSidon [1,0,2] = false := by decide
example : checkSidon [1,2] = true := by decide

#print axioms pairing_to_cover
#print axioms cover_to_pairing
#print axioms cover_budget_iff
#print axioms mixed_budget_iff
#print axioms insertion_iff_covers
#print axioms no_midpoint_budget_iff
#print axioms midpoint_budget_iff

end SidonInsertionRepair
