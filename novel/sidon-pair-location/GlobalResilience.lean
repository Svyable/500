import MatchingRepair

/-! # Global collision budgets and common-deletion Sidon resilience

A certificate determines its candidate uniquely. Aggregate certificate
counts are bounded by a single old-label ledger. Low-collision candidates
can be repaired by short deletion lists. A block pigeonhole argument
chooses one small deletion list repairing many candidates individually.
-/

set_option autoImplicit false
set_option warningAsError true

namespace SidonInsertionRepair
open SidonPairLocation

def certificateLedger (A X : List Nat) : List Triple :=
  X.flatMap (collisions A)

def collisionMass (A X : List Nat) : Nat :=
  (X.map fun x => (collisions A x).length).sum

theorem ledger_length (A X : List Nat) :
    (certificateLedger A X).length = collisionMass A X :=
  List.length_flatMap

theorem ledger_nodup (A X : List Nat) (hn : X.Nodup) :
    (certificateLedger A X).Nodup := by
  induction X with
  | nil => exact List.nodup_nil
  | cons x X ih =>
    rw [List.nodup_cons] at hn
    change (collisions A x ++ certificateLedger A X).Nodup
    apply nodup_append (collisions_nodup A x) (ih hn.2)
    intro p hp hq
    obtain ⟨y,hy,hyc⟩ := List.mem_flatMap.mp hq
    have h₁ := ((mem_collisions A x p).mp hp).2.2.2.2
    have h₂ := ((mem_collisions A y p).mp hyc).2.2.2.2
    have he : x = y := by omega
    exact hn.1 (he.symm ▸ hy)

private theorem sum_constant {α : Type} (L : List α) (n : Nat) :
    (L.map fun _ => n).sum = L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]
    omega

private def rawSlots (A : List Nat) : List Triple :=
  A.flatMap fun a => A.flatMap fun b => A.map fun c => ⟨a,b,c⟩

private theorem rawSlots_length (A : List Nat) :
    (rawSlots A).length = A.length^3 := by
  unfold rawSlots
  simp only [List.length_flatMap,List.length_map,sum_constant]
  grind

/-- Universal cubic collision budget, for any distinct candidate list. -/
theorem global_collision_mass (A X : List Nat) (hn : X.Nodup) :
    collisionMass A X ≤ A.length^3 := by
  have hsub : certificateLedger A X ⊆ rawSlots A := by
    intro p hp
    obtain ⟨x,_,hc⟩ := List.mem_flatMap.mp hp
    have h := (mem_collisions A x p).mp hc
    exact List.mem_flatMap.mpr ⟨p.head,h.1,List.mem_flatMap.mpr
      ⟨p.lo,h.2.1,List.mem_map.mpr ⟨p.hi,h.2.2.1,by cases p; rfl⟩⟩⟩
  have h := (ledger_nodup A X hn).length_le_of_subset hsub
  rwa [ledger_length,rawSlots_length] at h

/-- Slots with head earlier than both tails in an increasing list. -/
def forwardSlots : List Nat → List Triple
  | [] => []
  | a :: A =>
    ((pairsWithRep A).map fun p => ⟨a,p.1,p.2⟩) ++ forwardSlots A

private theorem pair_order {A : List Nat} (hs : A.Pairwise (· < ·))
    {p : Nat × Nat} (hp : p ∈ pairsWithRep A) : p.1 ≤ p.2 := by
  induction A with
  | nil => cases hp
  | cons a A ih =>
    rw [List.pairwise_cons] at hs
    simp only [pairsWithRep,List.mem_append,List.mem_map] at hp
    rcases hp with hp | hp
    · obtain ⟨b,hb,rfl⟩ := hp
      rcases List.mem_cons.mp hb with h | h
      · omega
      · exact Nat.le_of_lt (hs.1 b h)
    · exact ih hs.2 hp

private theorem ordered_pair_mem {A : List Nat} (hs : A.Pairwise (· < ·))
    {b c : Nat} (hb : b ∈ A) (hc : c ∈ A) (hle : b ≤ c) :
    (b,c) ∈ pairsWithRep A := by
  rcases pair_mem_or_swap hb hc with h | h
  · exact h
  · have hcb := pair_order hs h
    have he : b = c := by omega
    simpa [he] using h

private theorem mem_forwardSlots {A : List Nat} (hs : A.Pairwise (· < ·))
    (p : Triple) (ha : p.head ∈ A) (hb : p.lo ∈ A) (hc : p.hi ∈ A)
    (hab : p.head < p.lo) (hac : p.head < p.hi) (hbc : p.lo ≤ p.hi) :
    p ∈ forwardSlots A := by
  induction A with
  | nil => cases ha
  | cons a A ih =>
    rw [List.pairwise_cons] at hs
    simp only [forwardSlots,List.mem_append,List.mem_map]
    rcases List.mem_cons.mp ha with ha | ha
    · have hb' := (List.mem_cons.mp hb).resolve_left (by omega)
      have hc' := (List.mem_cons.mp hc).resolve_left (by omega)
      exact Or.inl ⟨(p.lo,p.hi),ordered_pair_mem hs.2 hb' hc' hbc,by
        cases p
        simp_all⟩
    · have hlt := hs.1 p.head ha
      have hb' := (List.mem_cons.mp hb).resolve_left (by omega)
      have hc' := (List.mem_cons.mp hc).resolve_left (by omega)
      exact Or.inr (ih hs.2 ha hb' hc')

/-- Exact count of forward slots, including doubled tails. -/
theorem forward_slots_count (A : List Nat) :
    6*(forwardSlots A).length + A.length = A.length^3 := by
  induction A with
  | nil => decide
  | cons a A ih =>
    have h := two_mul_pairsWithRep_length A
    simp only [forwardSlots,List.length_append,List.length_map,List.length_cons]
    grind

/-- For candidates above the whole prefix, only forward slots can be used.
This sharpens the cubic ledger to k(k-1)(k+1)/6. -/
theorem forward_collision_mass (A X : List Nat)
    (hs : A.Pairwise (· < ·)) (hn : X.Nodup)
    (hside : ∀ x ∈ X, ∀ a ∈ A, a < x) :
    6*collisionMass A X + A.length ≤ A.length^3 := by
  have hsub : certificateLedger A X ⊆ forwardSlots A := by
    intro p hp
    obtain ⟨x,hx,hc⟩ := List.mem_flatMap.mp hp
    have h := (mem_collisions A x p).mp hc
    have hb := hside x hx p.lo h.2.1
    have hd := hside x hx p.hi h.2.2.1
    have he := h.2.2.2.2
    exact mem_forwardSlots hs p h.1 h.2.1 h.2.2.1 (by omega) (by omega) h.2.2.2.1
  have h := (ledger_nodup A X hn).length_le_of_subset hsub
  rw [ledger_length] at h
  have hcount := forward_slots_count A
  omega

private theorem remaining_mono {A D E : List Nat} {x : Nat}
    (hsub : D ⊆ E) (hS : IsSidon (x :: remaining A D)) :
    IsSidon (x :: remaining A E) := by
  apply isSidon_of_subset _ hS
  intro a ha
  rcases List.mem_cons.mp ha with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · obtain ⟨hA,hE⟩ := (mem_remaining A E a).mp h
    exact List.mem_cons.mpr (Or.inr ((mem_remaining A D a).mpr
      ⟨hA,fun hD => hE (hsub hD)⟩))

/-- Every candidate has an actual repair using at most M+1 old labels.
There is at most one midpoint pair, and choosing all mixed heads hits
every mixed certificate. No abstract repair-cost premise is assumed. -/
theorem short_repair {A : List Nat} {x : Nat} (hA : IsSidon A) (hx : x ∉ A) :
    ∃ D : List Nat, D ⊆ A ∧ D.length ≤ (collisions A x).length+1 ∧
      IsSidon (x :: remaining A D) := by
  let H := (collisions A x).map Triple.head
  have hH : H ⊆ A := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
    exact he ▸ ((mem_collisions A x p).mp hp).1
  have hcover : Covers H (collisions A x) :=
    fun p hp => ⟨p.head,List.mem_map.mpr ⟨p,hp,rfl⟩,Or.inl rfl⟩
  have hlen : H.length = (collisions A x).length := List.length_map _
  classical
  by_cases hmid : ∃ b ∈ A, ∃ c ∈ A, x+x = b+c
  · obtain ⟨b,hb,c,hc,he⟩ := hmid
    refine ⟨b::H,?_,?_,(insertion_iff_covers hA hx).mpr ⟨?_,?_⟩⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact h.symm ▸ hb
      · exact hH h
    · simp only [List.length_cons,hlen]
      omega
    · intro p hp
      obtain ⟨a,ha,hh⟩ := hcover p hp
      exact ⟨a,List.mem_cons_of_mem _ ha,hh⟩
    · intro u hu v hv he'
      have hs : b+c = u+v := by omega
      rcases hA b hb c hc u hu v hv hs with h | h
      · exact Or.inl (List.mem_cons.mpr (Or.inl h.1.symm))
      · exact Or.inr (List.mem_cons.mpr (Or.inl h.1.symm))
  · refine ⟨H,hH,by omega,(insertion_iff_covers hA hx).mpr ⟨hcover,?_⟩⟩
    intro b hb c hc he
    exact (hmid ⟨b,hb,c,hc,he⟩).elim

/-- Above the old prefix, the midpoint cannot occur and M labels suffice. -/
theorem short_forward_repair {A : List Nat} {x : Nat}
    (hA : IsSidon A) (hside : ∀ a ∈ A, a < x) :
    ∃ D : List Nat, D ⊆ A ∧ D.length = (collisions A x).length ∧
      IsSidon (x :: remaining A D) := by
  have hx : x ∉ A := fun h => Nat.lt_irrefl x (hside x h)
  let H := (collisions A x).map Triple.head
  refine ⟨H,?_,List.length_map _,(insertion_iff_covers hA hx).mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
    exact he ▸ ((mem_collisions A x p).mp hp).1
  · intro p hp
    exact ⟨p.head,List.mem_map.mpr ⟨p,hp,rfl⟩,Or.inl rfl⟩
  · intro b hb c hc he
    have h₁ := hside b hb
    have h₂ := hside c hc
    omega

def lowCandidates (A X : List Nat) (t : Nat) : List Nat :=
  X.filter fun x => !decide (t ≤ (collisions A x).length)

private theorem threshold_mass {α : Type} (L : List α) (f : α → Nat) (t : Nat) :
    t*(L.filter fun x => decide (t ≤ f x)).length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : t ≤ f x
    · simp [h,Nat.mul_succ]
      omega
    · simp [h]
      omega

/-- Exact finite quantile inequality; the actual mass, not an asymptotic
estimate, is charged against the high-collision candidates. -/
theorem low_candidate_count (A X : List Nat) (t : Nat) :
    t*X.length ≤ collisionMass A X + t*(lowCandidates A X t).length := by
  let p : Nat → Bool := fun x => decide (t ≤ (collisions A x).length)
  have hp : (X.filter p ++ lowCandidates A X t).Perm X := List.filter_append_perm p X
  have he := hp.length_eq
  simp only [List.length_append] at he
  have hmass : t*(X.filter p).length ≤ collisionMass A X :=
    threshold_mass X (fun x => (collisions A x).length) t
  calc
    t*X.length = t*((X.filter p).length+(lowCandidates A X t).length) := by rw [he]
    _ = t*(X.filter p).length+t*(lowCandidates A X t).length := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add_right hmass _

/-! ## Finite block pigeonhole -/

private def words {α : Type} (B : List α) : Nat → List (List α)
  | 0 => [[]]
  | t+1 => B.flatMap fun b => (words B t).map (List.cons b)

private theorem words_length {α : Type} (B : List α) (t : Nat) :
    (words B t).length = B.length^t := by
  induction t with
  | zero => simp [words]
  | succ t ih =>
    simp only [words,List.length_flatMap,List.length_map,ih,sum_constant,Nat.pow_succ]
    exact Nat.mul_comm _ _

private theorem mem_words {α : Type} (B : List α) (t : Nat) (W : List α) :
    W ∈ words B t ↔ W.length = t ∧ W ⊆ B := by
  induction t generalizing W with
  | zero =>
    constructor
    · intro h
      have he : W = [] := by simpa [words] using h
      subst W
      simp
    · intro h
      have he := List.eq_nil_of_length_eq_zero h.1
      simp [he,words]
  | succ t ih =>
    constructor
    · intro h
      obtain ⟨b,hb,hW⟩ := List.mem_flatMap.mp h
      obtain ⟨V,hV,he⟩ := List.mem_map.mp hW
      subst W
      have hh := (ih V).mp hV
      refine ⟨by simp [hh.1],?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact h.symm ▸ hb
      · exact hh.2 h
    · rintro ⟨hlen,hsub⟩
      cases W with
      | nil => simp at hlen
      | cons b W =>
        exact List.mem_flatMap.mpr ⟨b,hsub List.mem_cons_self,List.mem_map.mpr
          ⟨W,(ih W).mpr ⟨by simp at hlen; exact hlen,
            fun a ha => hsub (List.mem_cons_of_mem _ ha)⟩,rfl⟩⟩

private theorem some_member {α : Type} (L : List α) (hne : L ≠ []) : ∃ a, a ∈ L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons a L => exact ⟨a,List.mem_cons_self⟩

private theorem blocks_cover_word (B : List (List Nat)) (hne : B ≠ [])
    (D : List Nat) (hsub : D ⊆ B.flatten) (t : Nat) (ht : D.length ≤ t) :
    ∃ W ∈ words B t, D ⊆ W.flatten := by
  induction t generalizing D with
  | zero =>
    have hnil : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst D
    exact ⟨[],by simp [words],by simp⟩
  | succ t ih =>
    cases D with
    | nil =>
      obtain ⟨b,hb⟩ := some_member B hne
      obtain ⟨W,hW,_⟩ := ih [] (by simp) (by simp)
      exact ⟨b::W,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨W,hW,rfl⟩⟩,by simp⟩
    | cons a D =>
      obtain ⟨b,hb,ha⟩ := List.mem_flatten.mp (hsub List.mem_cons_self)
      obtain ⟨W,hW,hDW⟩ := ih D (fun v hv => hsub (List.mem_cons_of_mem _ hv)) (by
        simp only [List.length_cons] at ht
        omega)
      refine ⟨b::W,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨W,hW,rfl⟩⟩,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with he | hv
      · exact List.mem_flatten.mpr ⟨b,List.mem_cons_self,he.symm ▸ ha⟩
      · obtain ⟨c,hc,hvc⟩ := List.mem_flatten.mp (hDW hv)
        exact List.mem_flatten.mpr ⟨c,List.mem_cons_of_mem _ hc,hvc⟩

private theorem flatten_budget (W : List (List Nat)) (s : Nat)
    (hsize : ∀ b ∈ W, b.length ≤ s) : W.flatten.length ≤ W.length*s := by
  rw [List.length_flatten]
  induction W with
  | nil => simp
  | cons b W ih =>
    have hb := hsize b List.mem_cons_self
    have hh := ih (fun c hc => hsize c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- An arbitrary list can be partitioned into q blocks of size ≤ s
whenever its length is at most q*s; empty blocks are allowed. -/
theorem exists_blocks (A : List Nat) (q s : Nat) (h : A.length ≤ q*s) :
    ∃ B : List (List Nat), B.length = q ∧ B.flatten = A ∧
      ∀ b ∈ B, b.length ≤ s := by
  induction q generalizing A with
  | zero =>
    have ha : A = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst A
    exact ⟨[],by simp,by simp,by simp⟩
  | succ q ih =>
    have hd : (A.drop s).length ≤ q*s := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨B,hB,hflat,hsize⟩ := ih (A.drop s) hd
    refine ⟨A.take s :: B,by simp [hB],?_,?_⟩
    · change A.take s ++ B.flatten = A
      rw [hflat,List.take_append_drop]
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · subst b
        exact List.length_take_le _ _
      · exact hsize b h

private theorem filter_bound_sublist {α : Type} (X Y : List α) (h : List.Sublist Y X)
    (p : α → Bool) : (Y.filter p).length ≤ (X.filter p).length :=
  (h.filter p).length_le

private theorem cover_count {α β : Type} (K : List β) (X : List α)
    (P : β → α → Bool) (m : Nat)
    (hc : ∀ x ∈ X, ∃ k ∈ K, P k x = true)
    (hm : ∀ k ∈ K, (X.filter (P k)).length ≤ m) :
    X.length ≤ K.length*m := by
  induction K generalizing X with
  | nil =>
    cases X with
    | nil => simp
    | cons x X =>
      obtain ⟨k,hk,_⟩ := hc x List.mem_cons_self
      simp at hk
  | cons k K ih =>
    let Y := X.filter fun x => !P k x
    have hcY : ∀ x ∈ Y, ∃ j ∈ K, P j x = true := by
      intro x hx
      obtain ⟨hX,hno⟩ := List.mem_filter.mp hx
      obtain ⟨j,hj,hp⟩ := hc x hX
      rcases List.mem_cons.mp hj with he | he
      · subst j
        simp [hp] at hno
      · exact ⟨j,he,hp⟩
    have hmY : ∀ j ∈ K, (Y.filter (P j)).length ≤ m := by
      intro j hj
      exact Nat.le_trans (filter_bound_sublist X Y List.filter_sublist (P j))
        (hm j (List.mem_cons_of_mem _ hj))
    have hY := ih Y hcY hmY
    have hk := hm k List.mem_cons_self
    have hperm : (X.filter (P k) ++ Y).Perm X := List.filter_append_perm (P k) X
    have hsum := hperm.length_eq
    simp only [List.length_append] at hsum
    simp only [List.length_cons,Nat.succ_mul]
    omega

private theorem max_key {β : Type} (K : List β) (f : β → Nat)
    (hne : K ≠ []) : ∃ k ∈ K, ∀ j ∈ K, f j ≤ f k := by
  induction K with
  | nil => exact (hne rfl).elim
  | cons k K ih =>
    by_cases he : K = []
    · subst K
      exact ⟨k,List.mem_cons_self,by simp⟩
    · obtain ⟨j,hj,hmax⟩ := ih he
      by_cases h : f j ≤ f k
      · refine ⟨k,List.mem_cons_self,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · rw [hu]
          exact Nat.le_refl _
        · exact Nat.le_trans (hmax u hu) h
      · refine ⟨j,List.mem_cons_of_mem _ hj,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with hu | hu
        · rw [hu]
          omega
        · exact hmax u hu

/-- Generic common-deletion amplification: if every candidate has a repair
of at most t old labels, partition the old set into q blocks of size ≤ s.
One deletion list of size ≤ t*s repairs at least |X|/q^t candidates.
Each candidate is inserted separately, not simultaneously. -/
theorem common_deletion {A X : List Nat} (hnd : A.Nodup)
    (hx : ∀ x ∈ X, x ∉ A) (q s t : Nat) (hq : 0 < q)
    (hsize : A.length ≤ q*s)
    (hrepair : ∀ x ∈ X, ∃ D : List Nat, D ⊆ A ∧ D.length ≤ t ∧
      IsSidon (x :: remaining A D)) :
    ∃ D : List Nat, D ⊆ A ∧ D.length ≤ t*s ∧
      X.length ≤ q^t*(X.filter fun x => checkSidon (x :: remaining A D)).length := by
  obtain ⟨B,hB,hflat,hblock⟩ := exists_blocks A q s hsize
  have hne : B ≠ [] := by
    intro h
    rw [h] at hB
    simp at hB
    omega
  let K := words B t
  have hK : K.length = q^t := by
    change (words B t).length = q^t
    rw [words_length,hB]
  have hKne : K ≠ [] := by
    intro h
    rw [h] at hK
    have hpos := Nat.pow_pos hq (n := t)
    simp at hK
    omega
  let P : List (List Nat) → Nat → Bool := fun W x =>
    checkSidon (x :: remaining A W.flatten)
  have hcov : ∀ x ∈ X, ∃ W ∈ K, P W x = true := by
    intro x hX
    obtain ⟨D,hDA,hDt,hR⟩ := hrepair x hX
    have hDB : D ⊆ B.flatten := by rw [hflat]; exact hDA
    obtain ⟨W,hW,hDW⟩ := blocks_cover_word B hne D hDB t hDt
    refine ⟨W,hW,checkSidon_iff.mpr ⟨?_,remaining_mono hDW hR⟩⟩
    apply List.nodup_cons.mpr
    exact ⟨fun h => hx x hX ((mem_remaining A W.flatten x).mp h).1,
      List.Pairwise.filter _ hnd⟩
  obtain ⟨W,hW,hmax⟩ := max_key K (fun W => (X.filter (P W)).length) hKne
  have hcount := cover_count K X P (X.filter (P W)).length hcov hmax
  rw [hK] at hcount
  have hword := (mem_words B t W).mp hW
  refine ⟨W.flatten,?_,?_,hcount⟩
  · intro a ha
    obtain ⟨b,hb,ha⟩ := List.mem_flatten.mp ha
    rw [← hflat]
    exact List.mem_flatten.mpr ⟨b,hword.2 hb,ha⟩
  · have hh := flatten_budget W s (fun b hb => hblock b (hword.2 hb))
    rwa [hword.1] at hh

/-- Global resilience: for arbitrary outside candidates, with distinct
lists A and X, one small common deletion releases many individual candidates.
The sharper actual collision mass is retained in the inequality. -/
theorem global_resilience {A X : List Nat} (hA : IsSidon A) (hnd : A.Nodup)
    (hx : ∀ x ∈ X, x ∉ A) (q s t : Nat) (hq : 0 < q)
    (hsize : A.length ≤ q*s) :
    ∃ D : List Nat, D ⊆ A ∧ D.length ≤ t*s ∧
      t*X.length ≤ collisionMass A X +
        t*q^t*(X.filter fun x => checkSidon (x :: remaining A D)).length := by
  let G := lowCandidates A X t
  have hG (x : Nat) (h : x ∈ G) : x ∈ X ∧ (collisions A x).length < t := by
    simpa [G,lowCandidates] using h
  obtain ⟨D,hDA,hDt,hcount⟩ := common_deletion hnd
    (fun x hxG => hx x (hG x hxG).1) q s t hq hsize (by
      intro x hxG
      obtain ⟨D,hDA,hD,hR⟩ := short_repair hA (hx x (hG x hxG).1)
      exact ⟨D,hDA,by have := (hG x hxG).2; omega,hR⟩)
  have hmono : (G.filter fun x => checkSidon (x :: remaining A D)).length ≤
      (X.filter fun x => checkSidon (x :: remaining A D)).length :=
    filter_bound_sublist X G List.filter_sublist _
  have hcount' := Nat.le_trans hcount (Nat.mul_le_mul_left (q^t) hmono)
  have hmul := Nat.mul_le_mul_left t hcount'
  rw [← Nat.mul_assoc] at hmul
  exact ⟨D,hDA,hDt,Nat.le_trans (low_candidate_count A X t)
    (Nat.add_le_add_left hmul _)⟩


/-- Stronger exterior resilience: the absence of a midpoint saves one
label per candidate. Both the exact forward budget and the common
deletion guarantee hold in one unconditional statement. -/
theorem forward_resilience {A X : List Nat} (hA : IsSidon A) (hnd : A.Nodup)
    (hs : A.Pairwise (· < ·)) (hX : X.Nodup)
    (hside : ∀ x ∈ X, ∀ a ∈ A, a < x) (q s t : Nat)
    (hq : 0 < q) (hsize : A.length ≤ q*s) :
    ∃ D : List Nat, D ⊆ A ∧ D.length ≤ t*s ∧
      6*((t+1)*X.length)+A.length ≤ A.length^3 +
        6*((t+1)*(q^t*(X.filter fun x => checkSidon (x :: remaining A D)).length)) := by
  let G := lowCandidates A X (t+1)
  have hG (x : Nat) (h : x ∈ G) :
      x ∈ X ∧ (collisions A x).length < t+1 := by
    simpa [G,lowCandidates] using h
  obtain ⟨D,hDA,hDt,hcount⟩ := common_deletion (X := G) hnd
    (fun x hxG h => Nat.lt_irrefl x (hside x (hG x hxG).1 x h))
    q s t hq hsize (by
      intro x hxG
      obtain ⟨D,hDA,hD,hR⟩ := short_forward_repair hA (hside x (hG x hxG).1)
      exact ⟨D,hDA,by have := (hG x hxG).2; omega,hR⟩)
  have hmono : (G.filter fun x => checkSidon (x :: remaining A D)).length ≤
      (X.filter fun x => checkSidon (x :: remaining A D)).length :=
    filter_bound_sublist X G List.filter_sublist _
  have hcount' := Nat.le_trans hcount (Nat.mul_le_mul_left (q^t) hmono)
  have hmul := Nat.mul_le_mul_left (t+1) hcount'
  have hquant := Nat.le_trans (low_candidate_count A X (t+1))
    (Nat.add_le_add_left hmul (collisionMass A X))
  have h6 := Nat.mul_le_mul_left 6 hquant
  rw [Nat.mul_add] at h6
  have hmass := forward_collision_mass A X hs hX hside
  exact ⟨D,hDA,hDt,by omega⟩

private theorem uniform_mass_lower {α : Type} (X : List α) (f : α → Nat) (t : Nat)
    (h : ∀ x ∈ X, t ≤ f x) : t*X.length ≤ (X.map f).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

/-- A robustly blocked exterior interval must pay (t+1) collision
certificates per candidate. This is a precise necessary bound for any
attempt to improve the greedy exponent via local repair stability. -/
theorem forward_robust_bound {A X : List Nat} (hA : IsSidon A)
    (hs : A.Pairwise (· < ·)) (hX : X.Nodup)
    (hside : ∀ x ∈ X, ∀ a ∈ A, a < x) (t : Nat)
    (hrobust : ∀ x ∈ X, ∀ D : List Nat, D ⊆ A → D.length ≤ t →
      ¬ IsSidon (x :: remaining A D)) :
    6*((t+1)*X.length)+A.length ≤ A.length^3 := by
  have hM (x : Nat) (hx : x ∈ X) : t+1 ≤ (collisions A x).length := by
    obtain ⟨D,hDA,hD,hR⟩ := short_forward_repair hA (hside x hx)
    by_cases h : t+1 ≤ (collisions A x).length
    · exact h
    · exact (hrobust x hx D hDA (by omega) hR).elim
  have hm := uniform_mass_lower X (fun x => (collisions A x).length) (t+1) hM
  change (t+1)*X.length ≤ collisionMass A X at hm
  have h6 := Nat.mul_le_mul_left 6 hm
  have hb := forward_collision_mass A X hs hX hside
  omega

#print axioms ledger_nodup
#print axioms global_collision_mass
#print axioms forward_slots_count
#print axioms forward_collision_mass
#print axioms short_repair
#print axioms short_forward_repair
#print axioms low_candidate_count
#print axioms exists_blocks
#print axioms common_deletion
#print axioms global_resilience
#print axioms forward_resilience
#print axioms forward_robust_bound

end SidonInsertionRepair
