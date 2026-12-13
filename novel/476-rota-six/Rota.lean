import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Perm

/-! Two-row completion in rank six. A bit denotes the half of a balanced
partition selected by an entry. We use the same bit in both rows. -/
namespace ProofAtlas500.Rota
open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev I := Fin 6
abbrev Word := I → Bool
abbrev Side := I → Word

def bit (a b c d e f : Bool) : Word := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def code (k : Fin 64) : Word := fun i => k.val.testBit i.val
def plus (x y : Word) : Word := fun i => xor (x i) (y i)
def single (j : I) : Word := fun i => decide (i = j)
def fiber (s : Word) (b : Bool) : Finset I := univ.filter fun i => s i = b
def balanced (s : Word) : Prop := ∀ b, (fiber s b).card = 3
instance (s : Word) : Decidable (balanced s) := by unfold balanced; infer_instance
def misses (s v : Word) : Finset I := univ.filter fun i => s i ≠ v i
def fee (s v : Word) : ℕ := (misses s v).card - 4
def sphere : Finset (Fin 64) := univ.filter fun k => balanced (code k)

private theorem on_words (p : Word → Prop)
    (hp : ∀ a b c d e f, p (bit a b c d e f)) (v : Word) : p v := by
  have eq : v = bit (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  apply hp

private theorem cube_cost : ∀ v : Word, ∑ k : Fin 64, fee (code k) v = 8 := by
  apply on_words
  decide +kernel

private theorem sphere_size : sphere.card = 20 := by decide +kernel

private theorem sphere_cost : ∀ v : Word, ∑ k ∈ sphere, fee (code k) v ≤ 4 := by
  apply on_words
  decide +kernel

private theorem spheres : ∀ v : Word, ∀ j : I, ∃ k : Fin 64,
    balanced (code k) ∧
    (balanced (plus v (code k)) ∨ balanced (plus (plus v (single j)) (code k))) := by
  apply on_words
  decide +kernel

private theorem shift_fee (u v w : Word) : fee (plus u v) w = fee v (plus u w) := by
  have h : misses (plus u v) w = misses v (plus u w) := by
    ext i
    unfold misses
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, plus]
    cases u i <;> cases v i <;> cases w i <;> decide
  unfold fee
  rw [h]

def Half (F : Side) : Prop := ∀ i, balanced (F i)
def Slots (F : Side) (s : Word) (i : I) := fiber (F i) (s i)
def Fits (F : Side) (s : Word) : Prop :=
  ∃ p : Equiv.Perm I, ∀ i, F i (p i) = s i

def bill (F : Side) (s : Word) := ∑ x : I, fee s (fun i => F i x)

private theorem cheap_pair (F G : Side) : ∃ s, bill F s < 2 ∧ bill G s < 2 := by
  have tot (H : Side) : ∑ k : Fin 64, bill H (code k) = 48 := by
    unfold bill
    rw [Finset.sum_comm]
    simp [cube_cost]
  by_contra! h
  have hi : ∑ _k : Fin 64, 2 ≤ ∑ k : Fin 64, (bill F (code k) + bill G (code k)) := by
    refine sum_le_sum fun k _ => ?_
    have := h (code k)
    omega
  rw [sum_add_distrib, tot, tot] at hi
  simp at hi

private theorem cheap_sphere (F : Side) (u : Word) :
    ∃ v, balanced v ∧ bill F (plus u v) < 2 := by
  have tot : ∑ k ∈ sphere, bill F (plus u (code k)) ≤ 24 := by
    unfold bill
    rw [Finset.sum_comm]
    simp only [shift_fee]
    have h : (∑ x : I, ∑ k ∈ sphere, fee (code k) (plus u fun i => F i x)) ≤
        ∑ _x : I, 4 := sum_le_sum fun _ _ => sphere_cost _
    simpa using h
  by_contra! h
  have hi : (∑ _k ∈ sphere, 2) ≤ ∑ k ∈ sphere, bill F (plus u (code k)) :=
    sum_le_sum fun k hk => h _ (mem_filter.mp hk).2
  simp [sphere_size] at hi
  omega

#print axioms cheap_sphere
#print axioms cheap_pair
#print axioms spheres


/-- Two columns induce the same unlabelled partition. -/
def Same (a b : Word) : Prop := ∀ x y, a x = a y ↔ b x = b y

private theorem Same.trans {a b c : Word} (ab : Same a b) (bc : Same b c) :
    Same a c := fun x y => (ab x y).trans (bc x y)
private theorem Same.symm {a b : Word} (ab : Same a b) :
    Same b a := fun x y => (ab x y).symm

def Uniform (F : Side) := ∀ i j, Same (F i) (F j)
def Dominant (F : Side) : Prop :=
  ∃ (b : Word) (R : Finset I), balanced b ∧ 4 ≤ R.card ∧ ∀ i ∈ R, Same b (F i)

private theorem hall {F : Side} {s : Word}
    (h : ∀ S : Finset I, S.card ≤ (S.biUnion (Slots F s)).card) : Fits F s := by
  obtain ⟨f,hf,hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (Slots F s)).mp h
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),
    fun i => (mem_filter.mp (hg i)).2⟩

private theorem small {F : Side} (h : Half F) (s : Word) {S : Finset I}
    (hS : S.card ≤ 3) : S.card ≤ (S.biUnion (Slots F s)).card := by
  rcases S.eq_empty_or_nonempty with e | ⟨i,hi⟩
  · simp [e]
  have inc : Slots F s i ⊆ S.biUnion (Slots F s) :=
    fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  exact hS.trans ((h i (s i)).symm.le.trans (card_le_card inc))

private theorem common {v w : Word} {a b : Bool} (eq : fiber v a = fiber w b) :
    Same v w := by
  have he (x : I) : v x = a ↔ w x = b := by
    have := Finset.ext_iff.mp eq x
    simpa [fiber] using this
  intro x y
  have hx := he x
  have hy := he y
  revert hx hy
  cases a <;> cases b <;> cases v x <;> cases v y <;> cases w x <;> cases w y <;> decide

/-- A deficient set of four forces a common split. Five or six deficient
columns cost at least two units at the omitted slots. -/
theorem light_fits {F : Side} (hf : Half F) (nd : ¬ Dominant F) {s : Word}
    (hc : bill F s < 2) : Fits F s := by
  apply hall
  intro S
  by_cases hS : S.card ≤ 3
  · exact small hf s hS
  let U := S.biUnion (Slots F s)
  change S.card ≤ U.card
  have sub (i) (hi : i ∈ S) : Slots F s i ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  have hu : 4 ≤ U.card := by
    by_contra h
    have e (i) (hi : i ∈ S) : Slots F s i = U :=
      eq_of_subset_of_card_le (sub i hi) (by
        have he : (Slots F s i).card = 3 := hf i (s i)
        omega)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    exact nd ⟨F i, S, hf i, by omega, fun j hj => common ((e i hi).trans (e j hj).symm)⟩
  have bound : S.card ≤ 6 := by simpa using card_le_univ S
  by_contra insuff
  have cost : ∑ _x ∈ Uᶜ, (S.card - 4) ≤ bill F s := by
    refine le_trans (b := ∑ x ∈ Uᶜ, fee s (fun i => F i x)) ?_
      (Finset.sum_le_sum_of_subset (subset_univ _))
    refine sum_le_sum fun x hx => Nat.sub_le_sub_right (card_le_card ?_) _
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro eq
    exact (mem_compl.mp hx) (sub i hi (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
  simp [card_compl] at cost
  have cases : S.card = 5 ∨ S.card = 6 := by omega
  rcases cases with e|e <;> rw [e] at cost <;> omega


def overlap (b w : Word) (a d : Bool) := (fiber b a ∩ fiber w d).card

private theorem split_fiber (b w : Word) (a : Bool) (h : balanced b) :
    overlap b w a false + overlap b w a true = 3 := by
  have hd : Disjoint (fiber b a ∩ fiber w false) (fiber b a ∩ fiber w true) := by
    simp only [Finset.disjoint_left, mem_inter, fiber, mem_filter]
    grind
  have he : (fiber b a ∩ fiber w false) ∪ (fiber b a ∩ fiber w true) = fiber b a := by
    ext x
    simp only [mem_union, mem_inter, fiber, mem_filter]
    cases w x <;> simp
  unfold overlap
  rw [← card_union_of_disjoint hd, he, h]

private theorem orient (b w : Word) (hb : balanced b) (hw : balanced w) :
    ∃ m : Bool, ∀ a : Bool, 2 ≤ overlap b w a (xor m a) := by
  have f := split_fiber b w false hb
  have g := split_fiber b w true hb
  have j := split_fiber w b false hw
  unfold overlap at *
  rw [inter_comm (fiber w false) (fiber b false), inter_comm (fiber w false) (fiber b true)] at j
  by_cases h : 2 ≤ (fiber b false ∩ fiber w false).card
  · refine ⟨false, ?_⟩
    intro a
    cases a <;> simp <;> omega
  · refine ⟨true, ?_⟩
    intro a
    cases a <;> simp <;> omega

private theorem weak (b w : Word) (hb : balanced b) (hw : balanced w)
    (h : ¬ Same b w) (a d : Bool) : 1 ≤ overlap b w a d := by
  have u (c : Bool) : overlap b w a c < 3 := by
    by_contra hh
    have e : fiber b a = fiber w c := by
      have v : fiber b a ∩ fiber w c = fiber b a :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hb a]; exact Nat.le_of_not_lt hh)
      exact eq_of_subset_of_card_le (by rw [← v]; exact inter_subset_right)
        (by rw [hw c,hb a])
    exact h (common e)
  have r := split_fiber b w a hb
  have q := u true
  have t := u false
  cases d <;> omega

private theorem whole {b w : Word} (h : Same b w) (a d : Bool)
    (hp : 0 < overlap b w a d) : fiber b a ⊆ fiber w d := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  obtain ⟨ha,hd⟩ := Finset.mem_inter.mp hx
  intro y hy
  simp only [fiber, mem_filter, mem_univ, true_and] at *
  exact ((h y x).mp (hy.trans ha.symm)).trans hd

/-- All balanced requests about a majority orientation are feasible. We
may even reverse the orientation at one column off the common split. -/
private theorem heavy_fits {F : Side} {b m v : Word} {R : Finset I} {j : I}
    (hf : Half F) (hb : balanced b) (hR : 4 ≤ R.card)
    (h : ∀ i ∈ R, Same b (F i)) (hv : balanced v)
    (pos : ∀ i, 1 ≤ overlap b (F i) (v i) (plus m v i))
    (strong : ∀ i, i ≠ j → 2 ≤ overlap b (F i) (v i) (plus m v i)) :
    Fits F (plus m v) := by
  apply hall
  intro S
  by_cases hS : S.card ≤ 3
  · exact small hf _ hS
  let U := S.biUnion (Slots F (plus m v))
  change S.card ≤ U.card
  have sub (i) (hi : i ∈ S) : Slots F (plus m v) i ⊆ U :=
    fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  have both : ∃ i ∈ S, i ∈ R := by
    by_contra! hh
    have ss : S ⊆ Rᶜ := fun i hi => mem_compl.mpr (hh i hi)
    have := card_le_card ss
    rw [card_compl, Fintype.card_fin] at this
    omega
  obtain ⟨i,hi,ri⟩ := both
  let a := v i
  have full : fiber b a ⊆ U :=
    (whole (h i ri) (v i) _ (pos i)).trans (sub i hi)
  have ht := card_le_card full
  rw [hb] at ht
  have extra (k) (hk : k ∈ S) (hne : v k ≠ a) :
      3 + overlap b (F k) (v k) (plus m v k) ≤ U.card := by
    let W := fiber b (v k) ∩ Slots F (plus m v) k
    have hd : Disjoint (fiber b a) W := by
      rw [Finset.disjoint_left]
      intro x hx hw
      exact hne (((mem_filter.mp (mem_inter.mp hw).1).2).symm.trans (mem_filter.mp hx).2)
    have inc : fiber b a ∪ W ⊆ U :=
      union_subset full (inter_subset_right.trans (sub k hk))
    have hb' := card_le_card inc
    rw [card_union_of_disjoint hd, hb] at hb'
    exact hb'
  have h6 : S.card ≤ 6 := by simpa using card_le_univ S
  by_cases fullsize : 6 ≤ U.card
  · omega
  by_cases tall : 5 ≤ U.card
  · have bound : S ⊆ fiber v a ∪ Rᶜ := by
      intro k hk
      by_cases he : v k = a
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
      refine mem_union_right _ (mem_compl.mpr fun hr => ?_)
      have hh := extra k hk he
      have w := whole (h k hr) (v k) _ (pos k)
      have s : 3 ≤ overlap b (F k) (v k) (plus m v k) := by
        unfold overlap
        rw [inter_eq_left.mpr w, hb]
      omega
    have := (card_le_card bound).trans (card_union_le _ _)
    rw [hv, card_compl, Fintype.card_fin] at this
    omega
  by_cases mid : 4 ≤ U.card
  · have bound : S ⊆ insert j (fiber v a) := by
      intro k hk
      by_cases eq : k = j
      · exact mem_insert.mpr (.inl eq)
      apply mem_insert.mpr
      right
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra he
      have := extra k hk he
      have := strong k eq
      omega
    have hh := (card_le_card bound).trans (card_insert_le _ _)
    rw [hv] at hh
    omega
  have bound : S ⊆ fiber v a := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra he
    have := extra k hk he
    have := pos k
    omega
  exact (card_le_card bound).trans ((hv a).le.trans ht)


def Around (F : Side) (m : Word) := ∀ v, balanced v → Fits F (plus m v)

private theorem centers {F : Side} (hf : Half F) (hd : Dominant F) :
    ∃ m, Around F m ∧ (¬ Uniform F → ∃ j, Around F (plus m (single j))) := by
  obtain ⟨b,R,hb,hr,h⟩ := hd
  choose m hm using fun i => orient b (F i) hb (hf i)
  refine ⟨m, ?_, ?_⟩
  · intro v hv
    exact heavy_fits (j := 0) hf hb hr h hv
      (fun i => le_trans (by decide : 1 ≤ 2) (hm i (v i))) (fun i _ => hm i (v i))
  · intro bad
    obtain ⟨j,hj⟩ : ∃ j, ¬ Same b (F j) := by
      by_contra! eq
      exact bad fun i k => (eq i).symm.trans (eq k)
    refine ⟨j, ?_⟩
    intro v hv
    apply heavy_fits (j := j) hf hb hr h hv
    · intro i
      by_cases he : i = j
      · subst i
        exact weak _ _ hb (hf j) hj _ _
      simpa [plus, single, he] using le_trans (by decide : 1 ≤ 2) (hm i (v i))
    · intro i he
      simpa [plus, single, he] using hm i (v i)

def Joint (F G : Side) : Prop := ∃ s, Fits F s ∧ Fits G s

private theorem Joint.symm {F G : Side} (h : Joint F G) : Joint G F := by
  obtain ⟨s,f,g⟩ := h
  exact ⟨s,g,f⟩

private theorem combine (a b v : Word) : plus b (plus (plus a b) v) = plus a v := by
  funext i
  unfold plus
  cases a i <;> cases b i <;> cases v i <;> decide

theorem varied {F G : Side} (hf : Half F) (hg : Half G) (nu : ¬ Uniform F) :
    Joint F G := by
  by_cases df : Dominant F
  · obtain ⟨m,hm,hj⟩ := centers hf df
    by_cases dg : Dominant G
    · obtain ⟨n,hn,_⟩ := centers hg dg
      obtain ⟨j,hs⟩ := hj nu
      obtain ⟨k,hk,hk'⟩ := spheres (plus n m) j
      refine ⟨plus n (code k), ?_, hn _ hk⟩
      rcases hk' with h1 | h2
      · simpa only [combine] using hm _ h1
      · have eq : plus (plus n m) (single j) = plus n (plus m (single j)) := by
          funext i
          unfold plus
          cases n i <;> cases m i <;> cases single j i <;> decide
        rw [eq] at h2
        simpa only [combine] using hs _ h2
    · obtain ⟨v,hv,hc⟩ := cheap_sphere G m
      exact ⟨_,hm _ hv,light_fits hg dg hc⟩
  · by_cases dg : Dominant G
    · obtain ⟨n,hn,_⟩ := centers hg dg
      obtain ⟨v,hv,hc⟩ := cheap_sphere F n
      exact ⟨_,light_fits hf df hc,hn _ hv⟩
    · obtain ⟨s,a,b⟩ := cheap_pair F G
      exact ⟨s,light_fits hf df a,light_fits hg dg b⟩

#print axioms varied

end ProofAtlas500.Rota
