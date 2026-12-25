/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos934Subcubic

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge cone beyond the oriented edge (a,b), with nonbacktracking steps. -/
def cone : ℕ → V → V → Finset (Sym2 V)
  | 0, a, b => {s(a,b)}
  | k+1, a, b => insert s(a,b)
      (((G.neighborFinset b).erase a).biUnion fun c => cone k b c)

/-- The edge itself and its two oriented cones, sharing the root edge. -/
def ball (k : ℕ) (a b : V) : Finset (Sym2 V) :=
  cone G k a b ∪ cone G k b a

def binaryBound : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+2*binaryBound k

theorem root_mem_cone (k : ℕ) (a b : V) : s(a,b) ∈ cone G k a b := by
  cases k <;> simp [cone]

theorem root_mem_ball (k : ℕ) (a b : V) : s(a,b) ∈ ball G k a b :=
  mem_union.mpr (Or.inl (root_mem_cone G k a b))

theorem ball_comm (k : ℕ) (a b : V) : ball G k a b = ball G k b a := by
  unfold ball
  exact union_comm _ _

theorem cone_child {k : ℕ} {a b c : V}
    (hbc : G.Adj b c) (hca : c ≠ a) :
    cone G k b c ⊆ cone G (k+1) a b := by
  intro e he
  apply mem_insert_of_mem
  exact mem_biUnion.mpr ⟨c, mem_erase.mpr ⟨hca, by simpa using hbc⟩, he⟩

theorem cone_mono_succ (k : ℕ) (a b : V) : cone G k a b ⊆ cone G (k+1) a b := by
  induction k generalizing a b with
  | zero =>
    intro e he
    have h : e = s(a,b) := by simpa [cone] using he
    subst e
    exact root_mem_cone G _ _ _
  | succ k ih =>
    intro e he
    simp only [cone, mem_insert, mem_biUnion] at he ⊢
    rcases he with he | ⟨c,hc,he⟩
    · exact Or.inl he
    · exact Or.inr ⟨c,hc,by simpa only [cone,mem_insert,mem_biUnion] using ih _ _ he⟩

theorem ball_mono_succ (k : ℕ) (a b : V) : ball G k a b ⊆ ball G (k+1) a b :=
  union_subset_union (cone_mono_succ G k a b) (cone_mono_succ G k b a)

theorem ball_mono {k l : ℕ} (h : k ≤ l) (a b : V) : ball G k a b ⊆ ball G l a b := by
  exact monotone_nat_of_le_succ (fun m => ball_mono_succ G m a b) h

/-- Moving the root across a shared endpoint costs at most one round. -/
theorem ball_step {k : ℕ} {a b c : V} (hbc : G.Adj b c) :
    ball G k b c ⊆ ball G (k+1) a b := by
  by_cases hca : c = a
  · subst c
    rw [ball_comm G k b a]
    exact ball_mono_succ G k a b
  · intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union.mpr (Or.inl (cone_child G hbc hca he))
    · cases k with
      | zero =>
        have h : e = s(c,b) := by simpa [cone] using he
        subst e
        apply mem_union.mpr
        left
        apply cone_child G hbc hca
        rw [Sym2.eq_swap]
        exact root_mem_cone G 0 b c
      | succ k =>
        simp only [cone, mem_insert, mem_biUnion] at he
        rcases he with he | ⟨d, hd, he⟩
        · subst e
          apply mem_union.mpr
          left
          apply cone_child G hbc hca
          rw [Sym2.eq_swap]
          exact root_mem_cone G _ _ _
        · obtain ⟨_,hbd⟩ := mem_erase.mp hd
          by_cases hda : d = a
          · subst d
            exact mem_union.mpr (Or.inr (cone_mono_succ G (k+1) b a
              (cone_mono_succ G k b a he)))
          · exact mem_union.mpr (Or.inl (cone_child G (by simpa using hbd) hda
              (cone_mono_succ G k b d he)))

/-- Every edge incident to the endpoint of a walk from a root endpoint lies
in the cone ball with one additional round. No shortest-path premise needed. -/
theorem walk_mem_ball {a b x y : V} (p : G.Walk b x) (hxy : G.Adj x y) :
    s(x,y) ∈ ball G (p.length+1) a b := by
  induction p generalizing a with
  | nil => exact ball_step G hxy (root_mem_ball G 0 _ _)
  | cons h p ih =>
    simpa only [Walk.length_cons, Nat.succ_eq_add_one] using ball_step G h (ih (a:=_) hxy)

theorem cone_card_le (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (k : ℕ) (a b : V) (hab : G.Adj a b) :
    (cone G k a b).card ≤ binaryBound k := by
  induction k generalizing a b with
  | zero => simp [cone,binaryBound]
  | succ k ih =>
    have ham : a ∈ G.neighborFinset b := by simpa using hab.symm
    have hc : ((G.neighborFinset b).erase a).card ≤ 2 := by
      rw [card_erase_of_mem ham]
      have := hdeg b
      omega
    calc
      _ ≤ 1+((((G.neighborFinset b).erase a).biUnion fun c => cone G k b c).card) := by
        simp only [cone]
        have := card_insert_le (s(a,b)) (((G.neighborFinset b).erase a).biUnion fun c => cone G k b c)
        omega
      _ ≤ 1+∑ c ∈ (G.neighborFinset b).erase a, (cone G k b c).card := by
        gcongr
        exact card_biUnion_le
      _ ≤ 1+∑ _c ∈ (G.neighborFinset b).erase a, binaryBound k := by
        apply Nat.add_le_add_left
        apply sum_le_sum
        intro c hc
        exact ih _ _ (by simpa using (mem_erase.mp hc).2)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, binaryBound]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

theorem cone_card_succ_le (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (k : ℕ) (a b : V) (hab : G.Adj a b) :
    (cone G (k+1) a b).card ≤ 1+((G.neighborFinset b).card-1)*binaryBound k := by
  have ham : a ∈ G.neighborFinset b := by simpa using hab.symm
  calc
    _ ≤ 1+((((G.neighborFinset b).erase a).biUnion fun c => cone G k b c).card) := by
      simp only [cone]
      have := card_insert_le (s(a,b)) (((G.neighborFinset b).erase a).biUnion fun c => cone G k b c)
      omega
    _ ≤ 1+∑ c ∈ (G.neighborFinset b).erase a, (cone G k b c).card := by
      gcongr
      exact card_biUnion_le
    _ ≤ 1+∑ _c ∈ (G.neighborFinset b).erase a, binaryBound k := by
      apply Nat.add_le_add_left
      apply sum_le_sum
      intro c hc
      exact cone_card_le G hdeg k b c (by simpa using (mem_erase.mp hc).2)
    _ = _ := by simp [card_erase_of_mem ham]

theorem ball_card_four (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (a b : V) (hab : G.Adj a b) :
    (ball G 4 a b).card ≤ 61 := by
  have h1 := cone_card_le G hdeg 4 a b hab
  have h2 := cone_card_le G hdeg 4 b a hab.symm
  norm_num [binaryBound] at h1 h2
  have hmem : s(a,b) ∈ cone G 4 a b ∩ cone G 4 b a := by
    refine mem_inter.mpr ⟨root_mem_cone G _ _ _, ?_⟩
    rw [Sym2.eq_swap]
    exact root_mem_cone G _ _ _
  have hpos := card_pos.mpr ⟨s(a,b), hmem⟩
  have he := card_union_add_card_inter (cone G 4 a b) (cone G 4 b a)
  unfold ball
  omega

theorem ball_card_four_low (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (a b : V) (hab : G.Adj a b) (hlow : (G.neighborFinset b).card ≤ 2) :
    (ball G 4 a b).card ≤ 46 := by
  have h1 := cone_card_succ_le G hdeg 3 a b hab
  have h2 := cone_card_le G hdeg 4 b a hab.symm
  norm_num [binaryBound] at h1 h2
  change (cone G 4 a b).card ≤ 1+((G.neighborFinset b).card-1)*15 at h1
  have hmem : s(a,b) ∈ cone G 4 a b ∩ cone G 4 b a := by
    refine mem_inter.mpr ⟨root_mem_cone G _ _ _, ?_⟩
    rw [Sym2.eq_swap]
    exact root_mem_cone G _ _ _
  have hpos := card_pos.mpr (Nonempty.of_mem hmem)
  have he := card_union_add_card_inter (cone G 4 a b) (cone G 4 b a)
  unfold ball
  omega

/-- Matches the FC endpoint-distance semantics. -/
def HasFarEdges (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u,v} : Set V), ∀ b ∈ ({w,x} : Set V), (t : ℕ∞) ≤ G.edist a b

theorem edge_subset_ball_four (h : ¬ HasFarEdges G 4) (a b : V) (hab : G.Adj a b) :
    G.edgeFinset ⊆ ball G 4 a b := by
  intro e he
  induction e using Sym2.inductionOn with
  | hf x y =>
    have hxy : G.Adj x y := by simpa using he
    have hn : ∃ p ∈ ({a,b}:Set V), ∃ q ∈ ({x,y}:Set V), G.edist p q < 4 := by
      by_contra! hc
      exact h ⟨a,b,x,y,hab,hxy,hc⟩
    obtain ⟨p,hp,q,hq,hd⟩ := hn
    have htop : G.edist p q ≠ ⊤ := by
      intro ht
      rw [ht] at hd
      exact (not_lt_of_ge le_top) hd
    obtain ⟨w,hw⟩ := G.exists_walk_of_edist_ne_top htop
    have hlen : w.length+1 ≤ 4 := by
      rw [← hw] at hd
      have hn : w.length < 4 := by exact_mod_cast hd
      omega
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rw [ball_comm G 4 a b]
      exact ball_mono G hlen _ _ (walk_mem_ball G w hxy)
    · rw [ball_comm G 4 a b,Sym2.eq_swap]
      exact ball_mono G hlen _ _ (walk_mem_ball G w hxy.symm)
    · exact ball_mono G hlen _ _ (walk_mem_ball G w hxy)
    · rw [Sym2.eq_swap]
      exact ball_mono G hlen _ _ (walk_mem_ball G w hxy.symm)

/-- The arbitrary subcubic edge-diameter-four bound, via a root edge. -/
theorem edge_card_four_le (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (h : ¬ HasFarEdges G 4) (a b : V) (hab : G.Adj a b) :
    G.edgeFinset.card ≤ 61 :=
  le_trans (card_le_card (edge_subset_ball_four G h a b hab)) (ball_card_four G hdeg a b hab)

/-- Sharp for nonregular connected subcubic graphs: a nonisolated vertex of
degree at most two is the witness for the smaller root ball. -/
theorem edge_card_four_low_le (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (h : ¬ HasFarEdges G 4) (a b : V) (hab : G.Adj a b)
    (hlow : (G.neighborFinset b).card ≤ 2) :
    G.edgeFinset.card ≤ 46 :=
  le_trans (card_le_card (edge_subset_ball_four G h a b hab)) (ball_card_four_low G hdeg a b hab hlow)

/-- Cone membership is a genuine short-distance certificate; the root itself
is the only exception to the positive-round form. -/
theorem cone_hit (k : ℕ) (a b x y : V) (he : s(x,y) ∈ cone G k a b) :
    s(x,y) = s(a,b) ∨ ∃ q ∈ ({x,y} : Set V), ∃ p : G.Walk b q, p.length < k := by
  induction k generalizing a b with
  | zero => exact Or.inl (by simpa [cone] using he)
  | succ k ih =>
    simp only [cone,mem_insert,mem_biUnion] at he
    rcases he with he | ⟨c,hc,he⟩
    · exact Or.inl he
    · have hbc : G.Adj b c := by simpa using (mem_erase.mp hc).2
      rcases ih b c he with hh | ⟨q,hq,p,hp⟩
      · right
        rcases Sym2.eq_iff.mp hh with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact ⟨b, by simp [hx], Walk.nil, by simp⟩
        · exact ⟨b, by simp [hy], Walk.nil, by simp⟩
      · exact Or.inr ⟨q,hq,Walk.cons hbc p,by simpa using Nat.succ_lt_succ hp⟩

theorem ball_hit_four {a b x y : V} (he : s(x,y) ∈ ball G 4 a b) :
    ∃ p ∈ ({a,b} : Set V), ∃ q ∈ ({x,y} : Set V), G.edist p q < 4 := by
  rcases mem_union.mp he with he | he
  · rcases cone_hit G 4 a b x y he with h | ⟨q,hq,w,hw⟩
    · rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨a,by simp,a,by simp [hx],by simp⟩
      · exact ⟨a,by simp,a,by simp [hy],by simp⟩
    · exact ⟨b,by simp,q,hq,lt_of_le_of_lt w.edist_le (by exact_mod_cast hw)⟩
  · rcases cone_hit G 4 b a x y he with h | ⟨q,hq,w,hw⟩
    · rcases Sym2.eq_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨b,by simp,b,by simp [hx],by simp⟩
      · exact ⟨b,by simp,b,by simp [hy],by simp⟩
    · exact ⟨a,by simp,q,hq,lt_of_le_of_lt w.edist_le (by exact_mod_cast hw)⟩

end Erdos934Subcubic
