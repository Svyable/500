/- SPDX-License-Identifier: Apache-2.0
Uniform sharp repair bound for a family of outside edges in a common top.
The finite Hall argument replaces the fixed-rank numerical certificate.
-/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

namespace UniformTopRepair

open Finset Function

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Tail degrees in the two tagged levels, for an arbitrary number of tags. -/
theorem degree_balance (m k q : Nat) (hk : 1 ≤ k)
    (hm : 2*k-1 ≤ m) (hwide : m-k+1 ≤ q*k) :
    0 < (m-k+1).choose k ∧
      (m-k+1).choose k ≤ q * (m-k).choose (k-1) := by
  have hp : 0 < (m-k+1).choose k := Nat.choose_pos (by omega)
  refine ⟨hp, ?_⟩
  have hi := Nat.choose_mul (n := m-k+1) (k := k) (s := 1) hk
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.add_sub_cancel] at hi
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
  calc
    (m-k+1).choose k * k = (m-k+1) * (m-k).choose (k-1) := hi
    _ ≤ (q*k) * (m-k).choose (k-1) := Nat.mul_le_mul_right _ hwide
    _ = (q * (m-k).choose (k-1)) * k := by ac_rfl

/-- Finite Hall: minimum left degree at least the positive maximum right
degree suffices. The upper degree is allowed to be a bound. -/
theorem matching_of_degrees {ι γ : Type*} [Finite ι] [DecidableEq γ]
    (N : ι → Finset γ) (d : Nat) (hd : 0 < d)
    (hl : ∀ i, d ≤ (N i).card)
    (hr : ∀ (S : Finset ι) (y : γ),
      (S.filter (fun i => y ∈ N i)).card ≤ d) :
    ∃ f : ι → γ, Injective f ∧ ∀ i, f i ∈ N i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro S
  let T := S.biUnion N
  let rel : ι → γ → Prop := fun i y => y ∈ N i
  have hleft : ∀ i ∈ S, d ≤ (T.bipartiteAbove rel i).card := by
    intro i hi
    have he : T.bipartiteAbove rel i = N i := by
      ext y
      simp only [Finset.mem_bipartiteAbove, rel]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
    rw [he]
    exact hl i
  have hright : ∀ y ∈ T, (S.bipartiteBelow rel y).card ≤ d := by
    intro y _
    exact hr S y
  have h := Finset.card_mul_le_card_mul rel hleft hright
  exact Nat.le_of_mul_le_mul_right h hd

/-- Distinct tagged tails disjoint from each middle-layer tail, uniformly
in the rank and the size of the tag set. -/
theorem tagged_matching (U : Finset α) (W : Finset β) (k : Nat)
    (hk : 1 ≤ k) (hm : 2*k-1 ≤ U.card)
    (hwide : U.card-k+1 ≤ W.card*k) :
    ∃ f : (↥(U.powersetCard k)) → β × Finset α, Injective f ∧
      ∀ a, (f a).1 ∈ W ∧
        (f a).2 ⊆ U ∧ (f a).2.card = k-1 ∧ Disjoint a.val (f a).2 := by
  classical
  let N : (↥(U.powersetCard k)) → Finset (β × Finset α) :=
    fun a => W ×ˢ (U \ a.val).powersetCard (k-1)
  let d := (U.card-k+1).choose k
  have hd := degree_balance U.card k W.card hk hm hwide
  have hl : ∀ a, d ≤ (N a).card := by
    intro a
    have ha := Finset.mem_powersetCard.mp a.property
    change d ≤ (W ×ˢ (U \ a.val).powersetCard (k-1)).card
    rw [Finset.card_product, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset ha.1, ha.2]
    exact hd.2
  have hr : ∀ (S : Finset (↥(U.powersetCard k))) (y : β × Finset α),
      (S.filter (fun a => y ∈ N a)).card ≤ d := by
    intro S y
    let Z := S.filter (fun a => y ∈ N a)
    by_cases he : Z.Nonempty
    · obtain ⟨a,ha⟩ := he
      have hn := (Finset.mem_filter.mp ha).2
      have hT := Finset.mem_powersetCard.mp (Finset.mem_product.mp hn).2
      have hs : y.2 ⊆ U := (Finset.subset_sdiff.mp hT.1).1
      have sub : Z.image (fun x => x.val) ⊆ (U \ y.2).powersetCard k := by
        intro x hx
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
        have hbU := Finset.mem_powersetCard.mp b.property
        have hbN := (Finset.mem_filter.mp hb).2
        have hbT := Finset.mem_powersetCard.mp (Finset.mem_product.mp hbN).2
        exact Finset.mem_powersetCard.mpr
          ⟨Finset.subset_sdiff.mpr ⟨hbU.1,(Finset.subset_sdiff.mp hbT.1).2.symm⟩,hbU.2⟩
      have hc := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ Subtype.coe_injective,
        Finset.card_powersetCard, Finset.card_sdiff_of_subset hs, hT.2] at hc
      have hidx : U.card-(k-1) = U.card-k+1 := by omega
      rw [hidx] at hc
      exact hc
    · have hz : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      change Z.card ≤ d
      simp [hz]
  obtain ⟨f,hf,hN⟩ := matching_of_degrees N d hd.1 hl hr
  refine ⟨f,hf,?_⟩
  intro a
  have h := Finset.mem_product.mp (hN a)
  have hT := Finset.mem_powersetCard.mp h.2
  have hsub := Finset.subset_sdiff.mp hT.1
  exact ⟨h.1,hsub.1,hT.2,hsub.2.symm⟩

/-- Split representation of sets on a ground set with two distinguished
vertices, an exceptional block H, and a tail block U. -/
structure Edge (α β : Type*) where
  center : Finset Bool
  exc : Finset β
  tail : Finset α
  deriving DecidableEq

def Star (U : Finset α) (H : Finset β) (k : Nat) (e : Edge α β) : Prop :=
  e.center.Nonempty ∧ e.exc ⊆ H ∧ e.tail ⊆ U ∧
    e.center.card + e.exc.card + e.tail.card = k+1

def Disj (e f : Edge α β) : Prop :=
  Disjoint e.center f.center ∧ Disjoint e.exc f.exc ∧ Disjoint e.tail f.tail

def NoThree (F : Edge α β → Prop) : Prop :=
  ∀ a b c, F a → F b → F c → Disj a b → Disj a c → Disj b c → False

def commonEdge (c : Bool) (a : Finset α) : Edge α β := ⟨{c},∅,a⟩
def taggedEdge (c : Bool) (z : β) (b : Finset α) : Edge α β := ⟨{c},{z},b⟩
def outsideEdge (H : Finset β) (z : β) : Edge α β := ⟨∅,H.erase z,∅⟩

omit [DecidableEq α] [DecidableEq β] in
theorem common_star (U : Finset α) (H : Finset β) (k : Nat)
    (c : Bool) {a : Finset α} (ha : a ∈ U.powersetCard k) :
    Star U H k (commonEdge c a) := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ha
  simp [Star,commonEdge,hs,hc,Nat.add_comm]

omit [DecidableEq α] [DecidableEq β] in
theorem tagged_star (U : Finset α) (H : Finset β) (k : Nat) (hk : 1 ≤ k)
    (c : Bool) {z : β} {b : Finset α} (hz : z ∈ H)
    (hb : b ⊆ U) (hc : b.card = k-1) :
    Star U H k (taggedEdge c z b) := by
  simp [Star,taggedEdge,hz,hb,hc]
  omega

omit [DecidableEq α] in
theorem cross_obligation (H : Finset β) (F : Edge α β → Prop)
    (hn : NoThree F) (c : Bool) (a b : Finset α) (z : β)
    (hab : Disjoint a b) (hz : F (outsideEdge H z)) :
    ¬ (F (commonEdge c a) ∧ F (taggedEdge (!c) z b)) := by
  rintro ⟨ha,hb⟩
  apply hn (commonEdge c a) (taggedEdge (!c) z b) (outsideEdge H z) ha hb hz
  · cases c <;> simp [Disj,commonEdge,taggedEdge,hab]
  · simp [Disj,commonEdge,outsideEdge]
  · simp [Disj,taggedEdge,outsideEdge]

/-- Lower bound on actual distinct missing star edges, not on a
relaxation or a weighted surrogate. -/
theorem uniform_lower (U : Finset α) (H W : Finset β) (k : Nat)
    (hk : 1 ≤ k) (hW : W ⊆ H)
    (hm : 2*k-1 ≤ U.card) (hwide : U.card-k+1 ≤ W.card*k)
    (F : Edge α β → Prop) (hn : NoThree F)
    (hout : ∀ z ∈ W, F (outsideEdge H z)) :
    ∃ D : Finset (Edge α β), D.card = 2 * U.card.choose k ∧
      ∀ e ∈ D, Star U H k e ∧ ¬ F e := by
  classical
  obtain ⟨f,hf,hmatch⟩ := tagged_matching U W k hk hm hwide
  let I := Bool × (↥(U.powersetCard k))
  let a : I → Edge α β := fun i => commonEdge i.1 i.2.val
  let b : I → Edge α β := fun i => taggedEdge (!i.1) (f i.2).1 (f i.2).2
  have hai : Injective a := by
    intro i j h
    have hc : i.1 = j.1 := by simpa [a,commonEdge] using congrArg Edge.center h
    have ht : i.2.val = j.2.val := congrArg Edge.tail h
    exact Prod.ext hc (Subtype.ext ht)
  have hbi : Injective b := by
    intro i j h
    have hc : (!i.1) = (!j.1) := by simpa [b,taggedEdge] using congrArg Edge.center h
    have hz : (f i.2).1 = (f j.2).1 := by simpa [b,taggedEdge] using congrArg Edge.exc h
    have ht : (f i.2).2 = (f j.2).2 := congrArg Edge.tail h
    have hcb : i.1 = j.1 := by
      simpa using congrArg Bool.not hc
    exact Prod.ext hcb (hf (Prod.ext hz ht))
  have hdis : ∀ i j, a i ≠ b j := by
    intro i j h
    have he := congrArg Edge.exc h
    simp [a,b,commonEdge,taggedEdge] at he
  let pick : I → Edge α β := fun i => if F (a i) then b i else a i
  have hp : Injective pick := by
    intro i j h
    by_cases hi : F (a i) <;> by_cases hj : F (a j)
    · exact hbi (by simpa [pick,hi,hj] using h)
    · exact False.elim (hdis j i (by simpa [pick,hi,hj] using h.symm))
    · exact False.elim (hdis i j (by simpa [pick,hi,hj] using h))
    · exact hai (by simpa [pick,hi,hj] using h)
  let D : Finset (Edge α β) := Finset.univ.image pick
  refine ⟨D, ?_, ?_⟩
  · rw [show D = Finset.univ.image pick from rfl,
      Finset.card_image_of_injective _ hp, Finset.card_univ]
    simp [I,Fintype.card_coe,Finset.card_powersetCard]
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hz,hsub,hcard,hdisj⟩ := hmatch i.2
    have ha : Star U H k (a i) := common_star U H k i.1 i.2.property
    have hb : Star U H k (b i) := tagged_star U H k hk (!i.1) (hW hz) hsub hcard
    have hpair : ¬ (F (a i) ∧ F (b i)) :=
      cross_obligation H F hn i.1 i.2.val (f i.2).2 (f i.2).1 hdisj (hout _ hz)
    by_cases hi : F (a i)
    · have hj : ¬ F (b i) := fun h => hpair ⟨hi,h⟩
      simpa [pick,hi] using (show Star U H k (b i) ∧ ¬ F (b i) from ⟨hb,hj⟩)
    · simpa [pick,hi] using (show Star U H k (a i) ∧ ¬ F (a i) from ⟨ha,hi⟩)

/-- The common top construction: retain every double-center edge, and
every singleton-center edge meeting the exceptional block. -/
def Kept (U : Finset α) (H : Finset β) (k : Nat) (e : Edge α β) : Prop :=
  Star U H k e ∧ (e.center = Finset.univ ∨ e.exc.Nonempty)

def Top (H W : Finset β) (e : Edge α β) : Prop :=
  ∃ z ∈ W, e = outsideEdge H z

def sharpFamily (U : Finset α) (H W : Finset β) (k : Nat) (e : Edge α β) : Prop :=
  Top H W e ∨ Kept U H k e

omit [DecidableEq α] [DecidableEq β] in
theorem disj_sym {a b : Edge α β} (h : Disj a b) : Disj b a :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

omit [DecidableEq α] [DecidableEq β] in
theorem three_star (U : Finset α) (H : Finset β) (k : Nat)
    {a b c : Edge α β} (ha : Star U H k a) (hb : Star U H k b) (hc : Star U H k c)
    (hab : Disj a b) (hac : Disj a c) (hbc : Disj b c) : False := by
  obtain ⟨x,hx⟩ := ha.1
  obtain ⟨y,hy⟩ := hb.1
  obtain ⟨z,hz⟩ := hc.1
  have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hab.1 hx (h ▸ hy)
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hac.1 hx (h ▸ hz)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hbc.1 hy (h ▸ hz)
  cases x <;> cases y <;> cases z <;> simp_all

omit [DecidableEq α] in
theorem top_top_conflict (H W : Finset β) (hH : 3 ≤ H.card)
    {a b : Edge α β} (ha : Top H W a) (hb : Top H W b) : ¬ Disj a b := by
  obtain ⟨x,_,rfl⟩ := ha
  obtain ⟨y,_,rfl⟩ := hb
  intro hd
  have hsub : H ⊆ ({x,y} : Finset β) := by
    intro z hz
    by_cases hx : z = x
    · simp [hx]
    by_cases hy : z = y
    · simp [hy]
    exact False.elim (Finset.disjoint_left.mp hd.2.1
      (Finset.mem_erase.mpr ⟨hx,hz⟩) (Finset.mem_erase.mpr ⟨hy,hz⟩))
  have h := Finset.card_le_card hsub
  have h2 : ({x,y} : Finset β).card ≤ 2 := by
    by_cases he : x = y <;> simp [he]
  omega

omit [DecidableEq α] [DecidableEq β] in
theorem kept_exc (U : Finset α) (H : Finset β) (k : Nat)
    {a b : Edge α β} (ha : Kept U H k a) (hb : Kept U H k b) (hab : Disj a b) :
    a.exc.Nonempty := by
  rcases ha.2 with h|h
  · obtain ⟨x,hx⟩ := hb.1.1
    have hm : x ∈ a.center := by rw [h]; simp
    exact False.elim (Finset.disjoint_left.mp hab.1 hm hx)
  · exact h

omit [DecidableEq α] in
theorem top_two_kept (U : Finset α) (H W : Finset β) (k : Nat)
    {z a b : Edge α β} (hz : Top H W z) (ha : Kept U H k a)
    (hb : Kept U H k b) (hza : Disj z a) (hzb : Disj z b) (hab : Disj a b) :
    False := by
  obtain ⟨t,_,rfl⟩ := hz
  obtain ⟨x,hx⟩ := kept_exc U H k ha hb hab
  obtain ⟨y,hy⟩ := kept_exc U H k hb ha (disj_sym hab)
  have hx' : x = t := by
    by_contra hn
    exact Finset.disjoint_left.mp hza.2.1
      (Finset.mem_erase.mpr ⟨hn,ha.1.2.1 hx⟩) hx
  have hy' : y = t := by
    by_contra hn
    exact Finset.disjoint_left.mp hzb.2.1
      (Finset.mem_erase.mpr ⟨hn,hb.1.2.1 hy⟩) hy
  exact Finset.disjoint_left.mp hab.2.1 hx (by simpa [hx',hy'] using hy)

omit [DecidableEq α] in
theorem sharp_no_three (U : Finset α) (H W : Finset β) (k : Nat)
    (hH : 3 ≤ H.card) : NoThree (sharpFamily U H W k) := by
  intro a b c ha hb hc hab hac hbc
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc
  · exact top_top_conflict H W hH ha hb hab
  · exact top_top_conflict H W hH ha hb hab
  · exact top_top_conflict H W hH ha hc hac
  · exact top_two_kept U H W k ha hb hc hab hac hbc
  · exact top_top_conflict H W hH hb hc hbc
  · exact top_two_kept U H W k hb ha hc (disj_sym hab) hbc hac
  · exact top_two_kept U H W k hc ha hb (disj_sym hac) (disj_sym hbc) hab
  · exact three_star U H k ha.1 hb.1 hc.1 hab hac hbc

theorem center_singleton (s : Finset Bool) (hn : s.Nonempty)
    (hu : s ≠ Finset.univ) : ∃ c : Bool, s = {c} := by
  obtain ⟨c,hc⟩ := hn
  have hn' : (!c) ∉ s := by
    intro h
    apply hu
    ext b
    cases c <;> cases b <;> simp_all
  refine ⟨c,?_⟩
  ext b
  cases c <;> cases b <;> simp_all

def removed (U : Finset α) (k : Nat) : Finset (Edge α β) :=
  (Finset.univ ×ˢ U.powersetCard k).image (fun p : Bool × Finset α => commonEdge p.1 p.2)

theorem removed_card (U : Finset α) (k : Nat) :
    (removed (β := β) U k).card = 2 * U.card.choose k := by
  unfold removed
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_product,Finset.card_powersetCard]
  · intro a b h
    have hc : a.1 = b.1 := by simpa [commonEdge] using congrArg Edge.center h
    exact Prod.ext hc (congrArg Edge.tail h)

theorem removed_exact (U : Finset α) (H W : Finset β) (k : Nat) (e : Edge α β) :
    e ∈ removed U k ↔ Star U H k e ∧ ¬ sharpFamily U H W k e := by
  classical
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    have ha := (Finset.mem_product.mp hp).2
    refine ⟨common_star U H k p.1 ha,?_⟩
    intro h
    rcases h with h|h
    · obtain ⟨z,_,hz⟩ := h
      have hc := congrArg Edge.center hz
      simp [commonEdge,outsideEdge] at hc
    · rcases h.2 with hu|hu
      · have hn : (!p.1) ∈ (Finset.univ : Finset Bool) := by simp
        have hh : (!p.1) ∈ ({p.1} : Finset Bool) := by
          rw [← hu] at hn
          exact hn
        cases p.1 <;> simp at hh
      · simp [commonEdge] at hu
  · rintro ⟨hs,hn⟩
    have hu : e.center ≠ Finset.univ := fun h => hn (Or.inr ⟨hs,Or.inl h⟩)
    have he : e.exc = ∅ := by
      by_contra h
      exact hn (Or.inr ⟨hs,Or.inr (Finset.nonempty_iff_ne_empty.mpr h)⟩)
    obtain ⟨c,hc⟩ := center_singleton e.center hs.1 hu
    have ht := hs.2.2.2
    rw [hc,he,Finset.card_singleton,Finset.card_empty] at ht
    have htail : e.tail ∈ U.powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨hs.2.2.1,by omega⟩
    apply Finset.mem_image.mpr
    refine ⟨(c,e.tail),Finset.mem_product.mpr ⟨Finset.mem_univ _,htail⟩,?_⟩
    cases e
    simp_all [commonEdge]

/-- Complete sharpness certificate for every permitted top, with no
matching certificate and no hypothesis on the family beyond NoThree. -/
theorem sharp_uniform_repair (U : Finset α) (H W : Finset β) (k : Nat)
    (hH : H.card = k+2) (hk : 1 ≤ k) (hW : W ⊆ H)
    (hm : 2*k-1 ≤ U.card) (hwide : U.card-k+1 ≤ W.card*k) :
    (∀ F : Edge α β → Prop, NoThree F → (∀ z ∈ W, F (outsideEdge H z)) →
      ∃ D : Finset (Edge α β), D.card = 2*U.card.choose k ∧
        ∀ e ∈ D, Star U H k e ∧ ¬ F e) ∧
    NoThree (sharpFamily U H W k) ∧
    (∀ z ∈ W, sharpFamily U H W k (outsideEdge H z : Edge α β)) ∧
    (removed (β := β) U k).card = 2*U.card.choose k ∧
    (∀ e : Edge α β, e ∈ removed U k ↔ Star U H k e ∧ ¬ sharpFamily U H W k e) := by
  refine ⟨uniform_lower U H W k hk hW hm hwide,
    sharp_no_three U H W k (by omega), ?_, removed_card U k, removed_exact U H W k⟩
  intro z hz
  exact Or.inl ⟨z,hz,rfl⟩

#print axioms degree_balance
#print axioms matching_of_degrees
#print axioms tagged_matching
#print axioms uniform_lower
#print axioms sharp_no_three
#print axioms removed_card
#print axioms removed_exact
#print axioms sharp_uniform_repair

end UniformTopRepair
