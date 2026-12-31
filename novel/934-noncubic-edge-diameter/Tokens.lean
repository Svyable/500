/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeDiameter
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos934Subcubic

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Keep distinct walk words, even when their terminal edges coincide. -/
def words : ℕ → V → V → Finset (List V)
  | 0, _, _ => {[]}
  | k+1, a, b => insert []
    (((G.neighborFinset b).erase a).biUnion fun c => (words k b c).image (List.cons c))

def tipPair (a b : V) : List V → V × V
  | [] => (a,b)
  | c::cs => tipPair b c cs

def terminal (a b : V) (l : List V) : Sym2 V :=
  let t := tipPair a b l
  s(t.1,t.2)

omit [Fintype V] [DecidableEq V] in
theorem tipPair_append (a b c : V) (l : List V) :
    tipPair a b (l ++ [c]) = ((tipPair a b l).2,c) := by
  induction l generalizing a b with
  | nil => rfl
  | cons d ds ih => exact ih b d

omit [Fintype V] [DecidableEq V] in
theorem terminal_append (a b c : V) (l : List V) :
    terminal a b (l ++ [c]) = s((tipPair a b l).2,c) := by
  unfold terminal
  rw [tipPair_append]

theorem nil_mem_words (k : ℕ) (a b : V) : [] ∈ words G k a b := by
  cases k <;> simp [words]

theorem cons_mem_words {k : ℕ} {a b c : V} {l : List V} :
    c::l ∈ words G (k+1) a b ↔
      c ≠ a ∧ G.Adj b c ∧ l ∈ words G k b c := by
  simp only [words,mem_insert,mem_biUnion,mem_image,mem_erase,SimpleGraph.mem_neighborFinset,
    List.cons_ne_nil,false_or,List.cons.injEq]
  constructor
  · rintro ⟨d,⟨hd,hbd⟩,m,hm,rfl,rfl⟩
    exact ⟨hd,hbd,hm⟩
  · rintro ⟨hc,hbc,hl⟩
    exact ⟨c,⟨hc,hbc⟩,l,hl,rfl,rfl⟩

theorem words_mono (k : ℕ) (a b : V) : words G k a b ⊆ words G (k+1) a b := by
  induction k generalizing a b with
  | zero =>
    intro l hl
    have : l = [] := by simpa [words] using hl
    subst l
    exact nil_mem_words G _ _ _
  | succ k ih =>
    intro l hl
    cases l with
    | nil => exact nil_mem_words G _ _ _
    | cons c cs =>
      obtain ⟨hc,hbc,hcs⟩ := (cons_mem_words G).mp hl
      exact (cons_mem_words G).mpr ⟨hc,hbc,ih b c hcs⟩

theorem tip_adj {k : ℕ} {a b : V} {l : List V} (hab : G.Adj a b)
    (hl : l ∈ words G k a b) : G.Adj (tipPair a b l).1 (tipPair a b l).2 := by
  induction k generalizing a b l with
  | zero =>
    have : l = [] := by simpa [words] using hl
    subst l
    exact hab
  | succ k ih =>
    cases l with
    | nil => exact hab
    | cons c cs =>
      obtain ⟨_,hbc,hcs⟩ := (cons_mem_words G).mp hl
      exact ih (a:=b) (b:=c) (l:=cs) hbc hcs

theorem append_mem_words {k : ℕ} {a b c : V} {l : List V}
    (hl : l ∈ words G k a b) (hc : G.Adj (tipPair a b l).2 c)
    (hne : c ≠ (tipPair a b l).1) : l ++ [c] ∈ words G (k+1) a b := by
  induction k generalizing a b c l with
  | zero =>
    have : l = [] := by simpa [words] using hl
    subst l
    exact (cons_mem_words G).mpr ⟨hne,hc,nil_mem_words G _ _ _⟩
  | succ k ih =>
    cases l with
    | nil => exact (cons_mem_words G).mpr ⟨hne,hc,nil_mem_words G _ _ _⟩
    | cons d ds =>
      obtain ⟨hd,hbd,hds⟩ := (cons_mem_words G).mp hl
      exact (cons_mem_words G).mpr ⟨hd,hbd,ih hds hc hne⟩

theorem words_image_terminal (k : ℕ) (a b : V) :
    (words G k a b).image (terminal a b) = cone G k a b := by
  induction k generalizing a b with
  | zero => simp [words,terminal,tipPair,cone]
  | succ k ih =>
    ext e
    simp only [words, cone, mem_image,mem_insert,mem_biUnion]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rcases hl with rfl | ⟨c,hc,m,hm,rfl⟩
      · exact Or.inl rfl
      · right
        exact ⟨c,hc,by rw [← ih b c]; exact mem_image.mpr ⟨m,hm,rfl⟩⟩
    · rintro (rfl | ⟨c,hc,he⟩)
      · exact ⟨[],Or.inl rfl,rfl⟩
      · rw [← ih b c] at he
        obtain ⟨m,hm,rfl⟩ := mem_image.mp he
        exact ⟨c::m,Or.inr ⟨c,hc,m,hm,rfl⟩,rfl⟩

theorem words_card_eq (hcubic : ∀ a b, G.Adj a b → (G.neighborFinset b).card = 3)
    (k : ℕ) (a b : V) (hab : G.Adj a b) :
    (words G k a b).card = binaryBound k := by
  induction k generalizing a b with
  | zero => simp [words,binaryBound]
  | succ k ih =>
    let S := (G.neighborFinset b).erase a
    let F := fun c : V => (words G k b c).image (List.cons c)
    have hdis : (S : Set V).PairwiseDisjoint F := by
      intro i hi j hj hij
      change Disjoint (F i) (F j)
      rw [Finset.disjoint_left]
      intro l hl hr
      obtain ⟨p,hp,hpl⟩ := mem_image.mp hl
      obtain ⟨q,hq,hql⟩ := mem_image.mp hr
      exact hij (List.cons.inj (hpl.trans hql.symm)).1
    have hn : [] ∉ S.biUnion F := by
      simp [F]
    have hs : S.card = 2 := by
      unfold S
      rw [card_erase_of_mem (by simpa using hab.symm),hcubic a b hab]
    change (insert [] (S.biUnion F)).card = _
    rw [card_insert_of_notMem hn, card_biUnion hdis]
    have hF : ∀ c∈S, (F c).card = binaryBound k := by
      intro c hc
      have hbc : G.Adj b c := by simpa using (mem_erase.mp hc).2
      dsimp [F]
      rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      exact ih b c hbc
    rw [sum_congr rfl hF, sum_const, hs,nsmul_eq_mul]
    simp [binaryBound,add_comm]

/-- Distinct tokens: the left cone owns the root token, the right cone
explicitly drops its duplicate empty word. -/
def tokens (a b : V) : Finset (Sum (List V) (List V)) :=
  (words G 4 a b).image Sum.inl ∪ ((words G 4 b a).erase []).image Sum.inr

def tokenEdge (a b : V) : Sum (List V) (List V) → Sym2 V
  | Sum.inl l => terminal a b l
  | Sum.inr l => terminal b a l

theorem token_left {a b : V} {l : List V} (hl : l ∈ words G 4 a b) :
    Sum.inl l ∈ tokens G a b :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨l,hl,rfl⟩))

theorem token_right {a b : V} {l : List V} (hl : l ∈ words G 4 b a) (hn : l ≠ []) :
    Sum.inr l ∈ tokens G a b :=
  mem_union.mpr (Or.inr (mem_image.mpr ⟨l,mem_erase.mpr ⟨hn,hl⟩,rfl⟩))

theorem tokens_card_eq (hcubic : ∀ a b, G.Adj a b → (G.neighborFinset b).card = 3)
    {a b : V} (hab : G.Adj a b) : (tokens G a b).card = 61 := by
  have hdis : Disjoint ((words G 4 a b).image Sum.inl : Finset (Sum (List V) (List V)))
      (((words G 4 b a).erase []).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro z hz hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    obtain ⟨m,hm,h⟩ := mem_image.mp hw
    cases h
  unfold tokens
  rw [card_union_of_disjoint hdis,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,card_erase_of_mem (nil_mem_words G _ _ _),
    words_card_eq G hcubic 4 a b hab,words_card_eq G hcubic 4 b a hab.symm]
  decide

theorem tokens_image_ball (a b : V) :
    (tokens G a b).image (tokenEdge a b) = ball G 4 a b := by
  ext e
  simp only [tokens,ball,← words_image_terminal G,mem_image,mem_union,mem_erase]
  constructor
  · rintro ⟨z,(⟨l,hl,rfl⟩ | ⟨l,⟨hn,hl⟩,rfl⟩),rfl⟩
    · exact Or.inl ⟨l,hl,rfl⟩
    · exact Or.inr ⟨l,hl,rfl⟩
  · rintro (⟨l,hl,rfl⟩ | ⟨l,hl,rfl⟩)
    · exact ⟨Sum.inl l,Or.inl ⟨l,hl,rfl⟩,rfl⟩
    · by_cases hn : l=[]
      · subst l
        exact ⟨Sum.inl [],Or.inl ⟨[],nil_mem_words G _ _ _,rfl⟩,by simp [tokenEdge,terminal,tipPair,Sym2.eq_swap]⟩
      · exact ⟨Sum.inr l,Or.inr ⟨l,⟨hn,hl⟩,rfl⟩,rfl⟩

/-- A finite map with at most one excess domain point over its image has
at most one unordered pair of different preimages of the same value. -/
theorem unique_collision_pair {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (f : A → B) (h : S.card ≤ (S.image f).card+1)
    {p q r s : A} (hp : p∈S) (hq : q∈S) (hr : r∈S) (hs : s∈S)
    (hpq : p≠q) (hrs : r≠s) (h1 : f p=f q) (h2 : f r=f s) :
    (r=p ∧ s=q) ∨ (r=q ∧ s=p) := by
  have him : (S.erase q).image f = S.image f := by
    ext z
    constructor
    · rintro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨a,mem_of_mem_erase ha,rfl⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      by_cases he : a=q
      · subst a
        exact mem_image.mpr ⟨p,mem_erase.mpr ⟨hpq,hp⟩,h1⟩
      · exact mem_image.mpr ⟨a,mem_erase.mpr ⟨he,ha⟩,rfl⟩
  have heq : ((S.erase q).image f).card = (S.erase q).card := by
    have hle := card_image_le (s:=S.erase q) (f:=f)
    rw [him] at hle ⊢
    rw [card_erase_of_mem hq] at hle ⊢
    omega
  have hinj : Set.InjOn f (S.erase q : Set A) := card_image_iff.mp heq
  by_cases h_r : r=q
  · subst r
    right
    refine ⟨rfl,hinj (mem_erase.mpr ⟨Ne.symm hrs,hs⟩) (mem_erase.mpr ⟨hpq,hp⟩) ?_⟩
    exact h2.symm.trans h1.symm
  · by_cases h_s : s=q
    · subst s
      left
      exact ⟨hinj (mem_erase.mpr ⟨h_r,hr⟩) (mem_erase.mpr ⟨hpq,hp⟩) (h2.trans h1.symm),rfl⟩
    · exact False.elim (hrs (hinj (mem_erase.mpr ⟨h_r,hr⟩) (mem_erase.mpr ⟨h_s,hs⟩) h2))

end Erdos934Subcubic
