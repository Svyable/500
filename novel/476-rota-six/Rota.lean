import Mathlib.Combinatorics.Matroid.Basic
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


abbrev Board := I → I → Prop
def Done (B : I → Board) : Prop :=
  ∃ p q : Equiv.Perm I, ∀ i, B i (p i) (q i)

def Covers (B : I → Board) (F G : Side) : Prop :=
  ∀ i x y, F i x = G i y → B i x y

private theorem Fits.pin {F : Side} {s : Word} {j x : I}
    (hs : Fits F s) (hu : Uniform F) (hx : F j x = s j) :
    ∃ p : Equiv.Perm I, (∀ i, F i (p i) = s i) ∧ p j = x := by
  obtain ⟨p,hp⟩ := hs
  refine ⟨p.trans (Equiv.swap (p j) x), ?_, by simp⟩
  intro i
  have eq := (hu j i (p j) x).mp ((hp j).trans hx.symm)
  change F i (Equiv.swap (p j) x (p i)) = s i
  rw [← hp i]
  by_cases a : p i = p j
  · rw [a, Equiv.swap_apply_left, eq]
  by_cases c : p i = x
  · rw [c, Equiv.swap_apply_right, eq]
  rw [Equiv.swap_apply_of_ne_of_ne a c]

private theorem Uniform.around {F : Side} (hu : Uniform F) (hf : Half F) :
    ∃ m, Around F m := by
  obtain ⟨m,hm,_⟩ := centers hf ⟨F 0,univ,hf 0,by simp,fun i _ => hu 0 i⟩
  exact ⟨m,hm⟩

private theorem Around.flip {F : Side} {m v : Word} (hm : Around F m)
    (hv : balanced v) (b : Bool) : Fits F (fun i => xor b (plus m v i)) := by
  have he : (fun i => xor b (plus m v i)) = plus m (fun i => xor b (v i)) := by
    funext i
    simp only [plus]
    cases b <;> cases m i <;> cases v i <;> decide
  rw [he]
  apply hm
  intro a
  have eq : fiber (fun i => xor b (v i)) a = fiber v (xor b a) := by
    ext i
    simp only [fiber, mem_filter, mem_univ, true_and]
    cases b <;> cases a <;> cases v i <;> decide
  rw [eq, hv]

/-- Rigidity at degree three. A failure forces both common partitions,
and forbids even one edge outside the prescribed blocks. -/
theorem rigidity {F G : Side} {B : I → Board} (hf : Half F) (hg : Half G)
    (cover : Covers B F G) (bad : ¬ Done B) :
    Uniform F ∧ Uniform G ∧ ∀ j x y, B j x y ↔ F j x = G j y := by
  have fail : ¬ Joint F G := by
    rintro ⟨s,⟨p,hp⟩,q,hq⟩
    exact bad ⟨p,q,fun i => cover i _ _ ((hp i).trans (hq i).symm)⟩
  have uf : Uniform F := by
    by_contra h
    exact fail (varied hf hg h)
  have ug : Uniform G := by
    by_contra h
    exact fail (varied hg hf h).symm
  refine ⟨uf,ug,fun j x y => ⟨?_,cover j x y⟩⟩
  intro edge
  by_contra off
  obtain ⟨m,hm⟩ := uf.around hf
  obtain ⟨n,hn⟩ := ug.around hg
  obtain ⟨k,hk,h⟩ := spheres (plus n m) j
  rcases h with h1|h2
  · exact fail ⟨plus n (code k),by simpa only [combine] using hm _ h1, hn _ hk⟩
  let s := plus n (code k)
  let v := plus (plus (plus n m) (single j)) (code k)
  have rel (i) : plus m v i = xor (s i) (single j i) := by
    unfold v s plus
    cases n i <;> cases m i <;> cases code k i <;> cases single j i <;> decide
  let b := xor (s j) (G j y)
  have ry : G j y = xor b (s j) := by
    unfold b
    cases s j <;> cases G j y <;> decide
  have rx : F j x = xor b (plus m v j) := by
    rw [rel, show single j j = true by simp [single]]
    unfold b
    revert off
    cases F j x <;> cases G j y <;> cases s j <;> decide
  obtain ⟨p,hp,hpx⟩ := (hm.flip (v := v) h2 b).pin uf rx
  obtain ⟨q,hq,hqy⟩ := (hn.flip hk b).pin ug ry
  apply bad
  refine ⟨p,q,?_⟩
  intro i
  by_cases eq : i = j
  · subst i
    rwa [hpx,hqy]
  apply cover
  rw [hp,hq,rel]
  simp [single,eq,s]

#print axioms rigidity


abbrev Prefix := Fin 4 → I
abbrev Layout := Fin 4 → Equiv.Perm I
def atCol (L : Layout) (j : I) : Prefix := fun r => L r j
def Arrange (B : Prefix → Board) : Prop := ∃ L, Done (fun j => B (atCol L j))
def Blocks (b : Board) : Prop :=
  ∃ f g : Word, balanced f ∧ balanced g ∧ ∀ x y, f x = g y → b x y

private theorem two_slots (a b : I) (h : a ≠ b) :
    ∃ p : Equiv.Perm I, p 0 = a ∧ p 1 = b := by
  let q := Equiv.swap (0 : I) a
  have ha : q 0 = a := Equiv.swap_apply_left _ _
  have hn : a ≠ q 1 := by
    rw [← ha]
    exact q.injective.ne (by decide)
  refine ⟨q.trans (Equiv.swap (q 1) b), ?_, by simp⟩
  change Equiv.swap (q 1) b (q 0) = a
  rw [ha, Equiv.swap_apply_of_ne_of_ne hn h]

private theorem hit {w : Word} (hw : balanced w) (d : Bool) : ∃ x, w x = d := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiber w d).card by rw [hw]; decide)
  exact ⟨x,(mem_filter.mp hx).2⟩

/-- A single common parallel pair would have to survive every prefix.
Disjoint prefixes co-occur in a layout, and any two have a common neighbour. -/
theorem obstruction {B : Prefix → Board} (blocks : ∀ a, Blocks (B a))
    (bad : ¬ Arrange B) :
    ∃ x z : I, x ≠ z ∧ ∀ a, ∃ y, ¬ B a x y ∧ ¬ B a z y := by
  unfold Blocks at blocks
  choose f g hf hg cover using blocks
  have rig (L : Layout) := rigidity (F := fun j => f (atCol L j))
    (G := fun j => g (atCol L j)) (B := fun j => B (atCol L j))
    (fun j => hf _) (fun j => hg _) (fun j => cover _) (fun h => bad ⟨L,h⟩)
  have step (a b : Prefix) (disj : ∀ r, a r ≠ b r) : Same (f a) (f b) := by
    choose L h0 h1 using fun r => two_slots (a r) (b r) (disj r)
    have e0 : atCol L 0 = a := funext h0
    have e1 : atCol L 1 = b := funext h1
    simpa only [e0,e1] using (rig L).1 0 1
  have const (a b : Prefix) : Same (f a) (f b) := by
    have spare : ∀ u v : I, ∃ w : I, u ≠ w ∧ w ≠ v := by decide
    choose c ha hb using fun r => spare (a r) (b r)
    exact (step a c ha).trans (step c b hb)
  let a0 : Prefix := fun _ => 0
  obtain ⟨x,hx,z,hz,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (fiber (f a0) true).card by rw [hf a0]; decide)
  have eq (a) : f a x = f a z := (const a0 a x z).mp
    (((mem_filter.mp hx).2).trans (mem_filter.mp hz).2.symm)
  refine ⟨x,z,ne,?_⟩
  intro a
  let L : Layout := fun r => Equiv.swap 0 (a r)
  have e0 : atCol L 0 = a := funext fun _ => Equiv.swap_apply_left _ _
  have all := (rig L).2.2 0
  simp only [e0] at all
  obtain ⟨y,hy⟩ := hit (hg a) (!(f a x))
  refine ⟨y,?_⟩
  rw [all,all,← eq a,hy]
  cases f a x <;> decide

#print axioms obstruction

abbrev Point := I × I
def row (r : I) : Set Point := Set.range fun i : I => (r,i)
def Rows (M : Matroid Point) : Prop := ∀ r : I, M.IsBase (row r)
def first (a : Prefix) : Set Point := {(0,a 0), (1,a 1), (2,a 2), (3,a 3)}
def completion (M : Matroid Point) (a : Prefix) (x y : I) : Prop :=
  M.IsBase (insert (4,x) (insert (5,y) (first a)))

variable {M : Matroid Point}

private theorem six (hr : Rows M) {J : Set Point} (h : M.IsBase J) : J.ncard = 6 := by
  have inj : Function.Injective (fun i : I => ((0 : I),i)) :=
    fun _ _ e => congrArg Prod.snd e
  rw [h.ncard_eq_ncard_of_isBase (hr 0),row,Set.ncard_range_of_injective inj,
    Nat.card_eq_fintype_card,Fintype.card_fin]

private theorem full (hr : Rows M) {J : Set Point} (h : M.Indep J) (hc : J.ncard = 6) :
    M.IsBase J := by
  obtain ⟨K,hK,sub⟩ := h.exists_isBase_superset
  have e := Set.eq_of_subset_of_ncard_le sub ((six hr hK).trans hc.symm).le
  rwa [e]

private theorem addRow (hr : Rows M) {J : Set Point} (h : M.Indep J)
    (hc : J.ncard < 6) (r : I) : ∃ i, M.Indep (insert (r,i) J) := by
  obtain ⟨e,he,h'⟩ := h.exists_insert_of_not_isBase (fun b => hc.ne (six hr b)) (hr r)
  obtain ⟨i,rfl⟩ := he.1
  exact ⟨i,h'⟩

def quad (a b c d : I) : Prefix := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Complete a prescribed pair from row 4 with one entry of each earlier row. -/
private theorem pairBase (hr : Rows M) {x z : I} (ne : x ≠ z) :
    ∃ a : Prefix, M.IsBase (insert (4,x) (insert (4,z) (first a))) := by
  have h : M.Indep {(4,x),(4,z)} := by
    apply (hr 4).indep.subset
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl|hz
    · exact ⟨x,rfl⟩
    · exact ⟨z,(Set.mem_singleton_iff.mp hz).symm⟩
  obtain ⟨d,hd⟩ := addRow hr h (by simp +decide [ne]) 3
  obtain ⟨c,hc⟩ := addRow hr hd (by simp +decide [ne]) 2
  obtain ⟨b,hb⟩ := addRow hr hc (by simp +decide [ne]) 1
  obtain ⟨a,ha⟩ := addRow hr hb (by simp +decide [ne]) 0
  refine ⟨quad a b c d,?_⟩
  have eq : insert (4,x) (insert (4,z) (first (quad a b c d))) =
      ({(0,a),(1,b),(2,c),(3,d),(4,x),(4,z)} : Set Point) := by
    ext e
    simp only [first, Set.mem_insert_iff, Set.mem_singleton_iff]
    change _ ∨ _ ∨ e = (0,a) ∨ e = (1,b) ∨ e = (2,c) ∨ e = (3,d) ↔ _
    grind
  rw [eq]
  exact full hr ha (by simp +decide [ne])


private theorem byPair (hr : Rows M) {x z : I} {a : Prefix}
    (base : M.IsBase (insert (4,x) (insert (4,z) (first a)))) :
    ∀ y, (∃ u, completion M a u y) →
      completion M a x y ∨ completion M a z y := by
  rintro y ⟨u,hu⟩
  unfold completion at hu
  have h : M.Indep (insert (5,y) (first a)) :=
    hu.indep.subset (Set.subset_insert _ _)
  have card : (insert (5,y) (first a)).ncard = 5 := by simp +decide [first]
  obtain ⟨e,he,ind⟩ := h.exists_insert_of_not_isBase
    (fun b => by have := six hr b; omega) base
  have hb := full hr ind (by rw [Set.ncard_insert_of_notMem he.2,card])
  rcases Set.mem_insert_iff.mp he.1 with rfl|h'
  · exact Or.inl hb
  rcases Set.mem_insert_iff.mp h' with rfl|h''
  · exact Or.inr hb
  exact (he.2 (Set.mem_insert_of_mem _ h'')).elim

/-- At this prefix any row-5 entry usable at all can be paired with at
least one member of the prescribed pair. -/
theorem separate (hr : Rows M) {x z : I} (ne : x ≠ z) :
    ∃ a : Prefix, ∀ y, (∃ u, completion M a u y) →
      completion M a x y ∨ completion M a z y := by
  obtain ⟨a,base⟩ := pairBase hr ne
  exact ⟨a,byPair hr base⟩

/-- Rank-six Rota for the class admitting two complementary complete
3-by-3 blocks at every four-row prefix. Unused pairs may be arbitrary. -/
theorem rota_six (hr : Rows M) (blocks : ∀ a, Blocks (completion M a)) :
    ∃ p₀ p₁ p₂ p₃ p₄ p₅ : Equiv.Perm I, ∀ j : I,
      M.IsBase {(4,p₄ j),(5,p₅ j),(0,p₀ j),(1,p₁ j),(2,p₂ j),(3,p₃ j)} := by
  have good : Arrange (completion M) := by
    by_contra bad
    obtain ⟨x,z,ne,h⟩ := obstruction blocks bad
    obtain ⟨a,sep⟩ := separate hr ne
    obtain ⟨y,hx,hz⟩ := h a
    obtain ⟨f,g,hf,_,cov⟩ := blocks a
    obtain ⟨u,hu⟩ := hit hf (g y)
    exact (sep y ⟨u,cov _ _ hu⟩).elim hx hz
  obtain ⟨L,p,q,h⟩ := good
  exact ⟨L 0,L 1,L 2,L 3,p,q,h⟩

#print axioms separate
#print axioms rota_six


/-- Row numbers of the four prefix entries in the ground set. -/
def idx (r : Fin 4) : I := ⟨r.val,by omega⟩
def entry (a : Prefix) (r : Fin 4) : Point := (idx r, a r)
private theorem mem_first {a : Prefix} {u : Point} :
    u ∈ first a ↔ ∃ r, u = entry a r := by
  simp only [first,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨r,rfl⟩
    fin_cases r
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))

private theorem refill (hr : Rows M) {a : Prefix} {r : Fin 4}
    {x z : I} (ne : x ≠ z)
    (hi : M.Indep (insert (4,x) (insert (4,z) (first a \ {entry a r})))) :
    ∃ t : I, M.IsBase (insert (4,x) (insert (4,z) (first (Function.update a r t)))) := by
  let J := insert (4,x) (insert (4,z) (first a \ {entry a r}))
  have ji : M.Indep J := hi
  have jc : J.ncard = 5 := by
    have hcount : (first a).ncard = 4 := by simp +decide [first]
    have h4 (w : I) : (4,w) ∉ first a := by simp +decide [first]
    unfold J
    rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
      Set.ncard_sdiff_singleton_of_mem (mem_first.mpr ⟨r,rfl⟩),hcount]
    · exact fun h => h4 z h.1
    · intro h
      rcases Set.mem_insert_iff.mp h with h|h
      · exact ne (congrArg Prod.snd h)
      exact h4 x h.1
  obtain ⟨t,ht⟩ := addRow hr ji (by omega) (idx r)
  refine ⟨t,full hr (ht.subset ?_) (by simp +decide [first,ne])⟩
  intro u hu
  simp only [Set.mem_insert_iff] at hu
  rcases hu with rfl|rfl|hu
  · simp [J]
  · simp [J]
  obtain ⟨i,rfl⟩ := mem_first.mp hu
  by_cases hi : i = r
  · subst i
    simp [entry]
  have eq : entry (Function.update a r t) i = entry a i := by simp [entry,hi]
  rw [eq]
  refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    ⟨mem_first.mpr ⟨i,rfl⟩,?_⟩))
  intro hn
  have e' : idx i = idx r := congrArg Prod.fst (Set.mem_singleton_iff.mp hn)
  exact hi (Fin.ext (congrArg (fun u : I => u.val) e'))

/-- Keep three of the four prefix entries, even with a prescribed pair
from row 4. Only one of the first four rows can require a replacement. -/
theorem one_change (hr : Rows M) {x z y : I} {a : Prefix} (ne : x ≠ z)
    (valid : completion M a x y) :
    ∃ (r : Fin 4) (t : I), M.IsBase
      (insert (4,x) (insert (4,z) (first (Function.update a r t)))) := by
  have pair : M.Indep {(4,x),(4,z)} := by
    apply (hr 4).indep.subset
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl|hz
    · exact ⟨x,rfl⟩
    · exact ⟨z,(Set.mem_singleton_iff.mp hz).symm⟩
  let B := insert (4,x) (insert (5,y) (first a))
  have hb : M.IsBase B := valid
  obtain ⟨K,hk,inc,sub⟩ := pair.exists_isBase_subset_union_isBase hb
  have hx : (4,x) ∈ K := inc (by simp)
  have hz : (4,z) ∈ K := inc (by simp)
  have diff : K \ B = {(4,z)} := by
    ext u
    constructor
    · rintro ⟨hu,hout⟩
      rcases sub hu with h|h
      · rcases Set.mem_insert_iff.mp h with rfl|h'
        · exact (hout (by simp [B])).elim
        exact h'
      exact (hout h).elim
    · intro hu
      rw [Set.mem_singleton_iff.mp hu]
      exact ⟨hz,by simp +decide [B,first,ne.symm]⟩
  obtain ⟨e,he,heq⟩ := hk.eq_exchange_of_sdiff_eq_singleton hb diff
  obtain ⟨r,hr'⟩ : ∃ r, first a \ {entry a r} ⊆ K := by
    have away (u) (hu : u ∈ first a) (hne : u ≠ e) : u ∈ K := by
      have hu' : u ∈ B := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hu)
      rw [heq] at hu'
      exact (Set.mem_insert_iff.mp hu'.1).resolve_left hne
    by_cases h : e ∈ first a
    · obtain ⟨r,rfl⟩ := mem_first.mp h
      exact ⟨r,fun u hu => away u hu.1 (fun eq => hu.2 (Set.mem_singleton_iff.mpr eq))⟩
    exact ⟨0,fun u hu => away u hu.1 (fun eq => h (eq ▸ hu.1))⟩
  let J := insert (4,x) (insert (4,z) (first a \ {entry a r}))
  have ji : M.Indep J := hk.indep.subset
    (Set.insert_subset_iff.mpr ⟨hx,Set.insert_subset_iff.mpr ⟨hz,hr'⟩⟩)
  exact ⟨r,refill (a := a) (r := r) hr ne ji⟩

#print axioms one_change


def boards (M : Matroid Point) (L : Layout) (i : I) : Board := completion M (atCol L i)
def twist (L : Layout) (c : I) (r : Fin 4) (k : I) : Layout :=
  fun s => if s = r then (Equiv.swap c k).trans (L s) else L s

private theorem fixed (L : Layout) (c : I) (r : Fin 4) (k : I) :
    ∃ j, atCol (twist L c r k) j = atCol L j := by
  have spare : ∀ u v : I, ∃ w : I, w ≠ u ∧ w ≠ v := by decide
  obtain ⟨j,hj,hk⟩ := spare c k
  refine ⟨j,?_⟩
  funext s
  simp only [atCol,twist]
  split
  · simp [Equiv.swap_apply_of_ne_of_ne hj hk]
  · rfl

private theorem moved (L : Layout) (c : I) (r : Fin 4) (k : I) :
    atCol (twist L c r k) c = Function.update (atCol L c) r (L r k) := by
  funext s
  by_cases h : s = r
  · subst s
    simp [twist,atCol]
  simp [twist,atCol,h]

private theorem stuck {B : I → Board} (blocks : ∀ j, Blocks (B j)) (bad : ¬ Done B) :
    ∃ F G : Side, Half F ∧ Half G ∧ Uniform F ∧
      ∀ j x y, B j x y ↔ F j x = G j y := by
  unfold Blocks at blocks
  choose F G hf hg cov using blocks
  obtain ⟨uf,_,h⟩ := rigidity hf hg (B := B) cov bad
  exact ⟨F,G,hf,hg,uf,h⟩

/-- A column left unchanged by a swap transfers indistinguishability to
the new column, provided the new layout also fails. -/
private theorem transfer {B D : I → Board} {j c x z : I} (fixedCol : D j = B j)
    (same : ∀ y, B j x y ↔ B j z y)
    (blocks : ∀ i, Blocks (D i)) (bad : ¬ Done D) :
    ∃ y, (∃ u, D c u y) ∧ ¬ D c x y ∧ ¬ D c z y := by
  obtain ⟨F,G,hf,hg,uf,h⟩ := stuck blocks bad
  have eq : F c x = F c z := by
    apply (uf j c x z).mp
    obtain ⟨y,hy⟩ := hit (hg j) (F j x)
    have h' := same y
    rw [← fixedCol,h,h,hy] at h'
    exact (h'.mp rfl).symm
  obtain ⟨y,hy⟩ := hit (hg c) (!(F c x))
  obtain ⟨u,hu⟩ := hit (hf c) (G c y)
  refine ⟨y,⟨u,(h c u y).mpr hu⟩,?_⟩
  rw [h,h,← eq,hy]
  cases F c x <;> decide


/-- At most twenty nontrivial swaps, all touching the same column c.
The successful layout is exhibited within this very neighbourhood. -/
theorem repair (hr : Rows M) (L : Layout) (c : I)
    (blocks : ∀ r k j, Blocks (boards M (twist L c r k) j)) :
    ∃ r k, Done (boards M (twist L c r k)) := by
  have orig : twist L c 0 c = L := by
    funext s
    simp [twist]
  have good : ∀ i, Blocks (boards M L i) := orig ▸ blocks 0 c
  by_cases ok : Done (boards M L)
  · exact ⟨0,c,by rwa [orig]⟩
  obtain ⟨F,G,hf,hg,uf,h⟩ := stuck good ok
  obtain ⟨x,hx,z,hz,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (fiber (F c) true).card by rw [hf c]; decide)
  have eq (i) : F i x = F i z := (uf c i x z).mp
    (((mem_filter.mp hx).2).trans (mem_filter.mp hz).2.symm)
  obtain ⟨y,hy⟩ := hit (hg c) (F c x)
  obtain ⟨r,t,base⟩ := one_change (a := atCol L c) hr ne ((h c x y).mpr hy.symm)
  obtain ⟨k,rfl⟩ := (L r).surjective t
  rw [← moved] at base
  refine ⟨r,k,?_⟩
  by_contra fail
  obtain ⟨j,hj⟩ := fixed L c r k
  have he : boards M (twist L c r k) j = boards M L j := congrArg (completion M) hj
  have twins (w) : boards M L j x w ↔ boards M L j z w := by rw [h,h,eq]
  obtain ⟨w,hw,hn,hn'⟩ := transfer (c := c) he twins (blocks r k) fail
  exact (byPair hr base w hw).elim hn hn'

/-- A local sufficient condition for Rota's basis conjecture in rank six. -/
theorem rota_local (hr : Rows M) (L : Layout) (c : I)
    (blocks : ∀ r k j, Blocks (boards M (twist L c r k) j)) :
    ∃ p₀ p₁ p₂ p₃ p₄ p₅ : Equiv.Perm I, ∀ j : I,
      M.IsBase {(4,p₄ j),(5,p₅ j),(0,p₀ j),(1,p₁ j),(2,p₂ j),(3,p₃ j)} := by
  obtain ⟨r,k,p,q,h⟩ := repair hr L c blocks
  let A := twist L c r k
  exact ⟨A 0,A 1,A 2,A 3,p,q,h⟩

#print axioms repair
#print axioms rota_local


/- After prescribing opposite sides at c and k the other four signs
can still be respected, with a free choice of output at c. -/
set_option maxHeartbeats 50000000 in
private theorem two_spheres : ∀ v : Word, ∀ c k : I, c ≠ k → ∀ b : Bool,
    ∃ i : Fin 64, balanced (code i) ∧ code i c = b ∧ code i k = (!b) ∧
      (balanced (plus v (code i)) ∨ balanced (plus (plus v (single c)) (code i))) := by
  apply on_words
  decide +kernel

#print axioms two_spheres

private theorem const_fits {f s : Word} (hf : balanced f) (hs : balanced s) :
    Fits (fun _ => f) s := by
  let m : Word := fun _ => false
  have h (i : I) : 2 ≤ overlap f f (s i) (plus m s i) := by
    simp [overlap,plus,m,hf (s i)]
  have h' := heavy_fits (F := fun _ => f) (R := univ) (j := 0) (m := m)
    (fun _ => hf) hf (by simp) (fun _ _ _ _ => Iff.rfl) hs
    (fun i => le_trans (by decide : 1 ≤ 2) (h i)) (fun i _ => h i)
  have e : plus m s = s := by funext i; simp [plus,m]
  rwa [e] at h'

private theorem signs {v : Word} {c k : I} (ck : c ≠ k) (b : Bool) :
    ∃ s t : Word, balanced s ∧ balanced t ∧ s c = b ∧ s k = (!b) ∧
      ∀ j, j ≠ c → t j = xor (v j) (s j) := by
  obtain ⟨i,hi,hc,hk,h⟩ := two_spheres v c k ck b
  rcases h with ht|ht
  · exact ⟨_,_,hi,ht,hc,hk,fun _ _ => rfl⟩
  exact ⟨_,_,hi,ht,hc,hk,fun j hj => by simp [plus,single,hj]⟩


private theorem switched {f g : Word} (h : Same f g) (u : I) :
    g u = xor (xor (f 0) (g 0)) (f u) := by
  have e := h 0 u
  revert e
  cases f 0 <;> cases g 0 <;> cases f u <;> cases g u <;> decide

private theorem mask {F G : Side} {B : I → Board} (c : I)
    (uf : Uniform F) (ug : Uniform G) (cov : ∀ j u w, B j u w ↔ F j u = G j w) :
    ∃ v : Word, ∀ j u w, B j u w ↔ G c w = xor (v j) (F c u) := by
  let a := fun j => xor (F c 0) (F j 0)
  let b := fun j => xor (G c 0) (G j 0)
  refine ⟨fun j => xor (a j) (b j),?_⟩
  intro j u w
  have l : F j u = xor (a j) (F c u) := switched (uf c j) u
  have r : G j w = xor (b j) (G c w) := switched (ug c j) w
  change B j u w ↔ G c w = xor (xor (a j) (b j)) (F c u)
  rw [cov,l,r]
  cases a j <;> cases b j <;> cases F c u <;> cases G c w <;> decide

/-- Four columns have the original common partitions. At k only one
edge is required. At c either of two same-side entries can cover each
output. The known edge must use the opposite side. -/
theorem two_open {D : I → Board} {f g v : Word} {c k x z u w : I}
    (hf : balanced f) (hg : balanced g) (ck : c ≠ k)
    (same : f x = f z) (opp : f u = (!f x))
    (good : ∀ i, i ≠ c → i ≠ k → ∀ l r, g r = xor (v i) (f l) → D i l r)
    (left : ∀ y, D c x y ∨ D c z y) (right : D k u w) : Done D := by
  let a : Word := Function.update v k (xor (g w) (!f x))
  obtain ⟨s,t,hs,ht,sc,sk,rel⟩ := signs (v := a) ck (f x)
  have tw : g w = t k := by
    rw [rel k ck.symm,sk]
    simp only [a,Function.update_self]
    cases g w <;> cases f x <;> decide
  obtain ⟨p,hp,pk⟩ := (const_fits hf hs).pin (fun _ _ _ _ => Iff.rfl) (opp.trans sk.symm)
  obtain ⟨q,hq,qk⟩ := (const_fits hg ht).pin (fun _ _ _ _ => Iff.rfl) tw
  obtain ⟨l,hl,edge⟩ : ∃ l, f l = f x ∧ D c l (q c) := by
    rcases left (q c) with h|h
    · exact ⟨x,rfl,h⟩
    exact ⟨z,same.symm,h⟩
  let P := p.trans (Equiv.swap (p c) l)
  have pc : f (p c) = f l := ((hp c).trans sc).trans hl.symm
  have ph (i) : f (P i) = s i := by
    change f (Equiv.swap (p c) l (p i)) = s i
    rw [← hp i]
    by_cases e : p i = p c
    · rw [e,Equiv.swap_apply_left,pc]
    by_cases e' : p i = l
    · rw [e',Equiv.swap_apply_right,pc]
    rw [Equiv.swap_apply_of_ne_of_ne e e']
  refine ⟨P,q,?_⟩
  intro i
  by_cases ic : i = c
  · subst i
    simpa [P] using edge
  by_cases ik : i = k
  · subst i
    have nu : p k ≠ l := by
      intro e
      have := ((hp k).symm.trans (congrArg f e)).trans hl
      rw [sk] at this
      cases hfx : f x <;> simp [hfx] at this
    have pu : P k = u := (Equiv.swap_apply_of_ne_of_ne (p.injective.ne ck.symm) nu).trans pk
    rwa [pu,qk]
  apply good i ic ik
  rw [hq,ph,rel i ic]
  simp [a,ik]

#print axioms two_open


private theorem fresh (hr : Rows M) {J : Set Point} (hi : M.Indep J)
    (hc : J.ncard < 6) : ∃ x : I, (4,x) ∉ J ∧ M.Indep (insert (4,x) J) := by
  obtain ⟨e,he,h⟩ := hi.exists_insert_of_not_isBase (fun b => hc.ne (six hr b)) (hr 4)
  obtain ⟨x,rfl⟩ := he.1
  exact ⟨x,he.2,h⟩

/-- Freeze any three entries. Augment them with three X entries.
Two of those must have the same bit, even for an unbalanced colouring. -/
theorem frozen_three (hr : Rows M) {a : Prefix} (r : Fin 4) (f : Word)
    (ind : M.Indep (first a)) : ∃ x z t : I, x ≠ z ∧ f x = f z ∧
      M.IsBase (insert (4,x) (insert (4,z) (first (Function.update a r t)))) := by
  let J := first a \ {entry a r}
  have jc : J.ncard = 3 := by
    unfold J
    rw [Set.ncard_sdiff_singleton_of_mem (mem_first.mpr ⟨r,rfl⟩)]
    simp +decide [first]
  have ji : M.Indep J := ind.subset Set.sdiff_subset
  obtain ⟨x,hx,ix⟩ := fresh hr ji (by omega)
  obtain ⟨z,hz,iz⟩ := fresh hr ix (by rw [Set.ncard_insert_of_notMem hx,jc]; decide)
  obtain ⟨w,hw,iw⟩ := fresh hr iz (by
    rw [Set.ncard_insert_of_notMem hz,Set.ncard_insert_of_notMem hx,jc]; decide)
  have zx : z ≠ x := by intro h; exact hz (by simp [h])
  have wx : w ≠ x := by intro h; exact hw (by simp [h])
  have wz : w ≠ z := by intro h; exact hw (by simp [h])
  have tri : f z = f x ∨ f w = f x ∨ f w = f z := by
    cases f z <;> cases f w <;> cases f x <;> decide
  rcases tri with eq|eq|eq
  · obtain ⟨t,b⟩ := refill (a := a) (r := r) hr zx iz
    exact ⟨z,x,t,zx,eq,b⟩
  · have h : M.Indep (insert (4,w) (insert (4,x) J)) := by
      apply iw.subset
      intro e he
      simp only [Set.mem_insert_iff] at he ⊢
      grind
    obtain ⟨t,b⟩ := refill (a := a) (r := r) hr wx h
    exact ⟨w,x,t,wx,eq,b⟩
  · have h : M.Indep (insert (4,w) (insert (4,z) J)) := by
      apply iw.subset
      intro e he
      simp only [Set.mem_insert_iff] at he ⊢
      grind
    obtain ⟨t,b⟩ := refill (a := a) (r := r) hr wz h
    exact ⟨w,z,t,wz,eq,b⟩

#print axioms frozen_three

/-- For a fixed pivot, it suffices to keep all Y entries usable at the
pivot and some X entry from every triple usable at the swap partner.
No block condition on either modified board is needed. -/
def Usable (M : Matroid Point) (L : Layout) (c : I) (r : Fin 4) : Prop :=
  ∀ (k : I), c ≠ k →
    (∀ y, ∃ x, boards M (twist L c r k) c x y) ∧
    (∀ f : Word, balanced f → ∀ b : Bool, ∃ u w, f u = b ∧ boards M (twist L c r k) k u w)

theorem repair_usable (hr : Rows M) (L : Layout) (c : I) (r : Fin 4)
    (blocks : ∀ j, Blocks (boards M L j)) (useful : Usable M L c r) :
    ∃ k, Done (boards M (twist L c r k)) := by
  have orig : twist L c r c = L := by
    funext s
    simp [twist]
  by_cases ok : Done (boards M L)
  · exact ⟨c,by rwa [orig]⟩
  unfold Blocks at blocks
  choose F G hf hg cov using blocks
  obtain ⟨uf,ug,h⟩ := rigidity hf hg (B := boards M L) cov ok
  obtain ⟨v,valid⟩ := mask c uf ug (B := boards M L) h
  obtain ⟨y,hy⟩ := hit (hg c) (F c 0)
  have initial : completion M (atCol L c) 0 y := (h c 0 y).mpr hy.symm
  unfold completion at initial
  have ind : M.Indep (first (atCol L c)) :=
    initial.indep.subset (fun _ he => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he))
  obtain ⟨x,z,t,_,eq,base⟩ := frozen_three hr r (F c) ind
  obtain ⟨k,rfl⟩ := (L r).surjective t
  rw [← moved] at base
  have ck : c ≠ k := by
    intro e
    subst k
    rw [orig] at base
    obtain ⟨w,hw⟩ := hit (hg c) (!(F c x))
    obtain ⟨u,hu⟩ := hit (hf c) (G c w)
    have hh : boards M L c x w ∨ boards M L c z w :=
      byPair hr base w ⟨u,cov c u w hu⟩
    rw [h,h,← eq,hw] at hh
    cases e' : F c x <;> simp [e'] at hh
  obtain ⟨allY,avail⟩ := useful k ck
  obtain ⟨u,w,opp,edge⟩ := avail (F c) (hf c) (!(F c x))
  refine ⟨k,two_open (v := v) (hf c) (hg c) ck eq opp ?_
    (fun w' => byPair hr base w' (allY w')) edge⟩
  intro i ic ik l d he
  have fix : atCol (twist L c r k) i = atCol L i := by
    funext s
    simp only [atCol,twist]
    split
    · simp [Equiv.swap_apply_of_ne_of_ne ic ik]
    · rfl
  unfold boards
  rw [fix]
  exact (valid i l d).mpr he

#print axioms repair_usable


/-- These are local independence tests on sets of size five only.
For each actual swap all six Y extensions at the pivot must be
independent, and at least four X extensions at the partner. -/
def Nearby (M : Matroid Point) (L : Layout) (c : I) (r : Fin 4) : Prop :=
  ∀ k, c ≠ k →
    (∀ y, M.Indep (insert (5,y) (first (atCol (twist L c r k) c)))) ∧
    ∃ S : Finset I, 4 ≤ S.card ∧ ∀ x ∈ S,
      M.Indep (insert (4,x) (first (atCol (twist L c r k) k)))

theorem usable_of_nearby (hr : Rows M) {L : Layout} {c : I} {r : Fin 4} (localFive : Nearby M L c r) :
    Usable M L c r := by
  intro k ck
  obtain ⟨left,S,size,right⟩ := localFive k ck
  constructor
  · intro y
    obtain ⟨x,hx⟩ := addRow hr (left y) (by simp +decide [first]) 4
    exact ⟨x,full hr hx (by simp +decide [first])⟩
  · intro f hf b
    obtain ⟨u,hu,eq⟩ : ∃ u ∈ S, f u = b := by
      by_contra! h
      have inc : S ⊆ (fiber f b)ᶜ := fun u hu =>
        mem_compl.mpr fun he => h u hu (mem_filter.mp he).2
      have := card_le_card inc
      rw [card_compl,hf b,Fintype.card_fin] at this
      omega
    obtain ⟨w,hw⟩ := addRow hr (right u hu) (by simp +decide [first]) 5
    refine ⟨u,w,eq,?_⟩
    unfold boards completion
    rw [Set.insert_comm]
    exact full hr hw (by simp +decide [first])

/-- Local rank-six theorem. The first four rows change by at most one
swap in a prespecified row, and the two final permutations complete every column. -/
theorem rota_nearby (hr : Rows M) (L : Layout) (c : I) (r : Fin 4)
    (blocks : ∀ j, Blocks (boards M L j)) (localFive : Nearby M L c r) :
    ∃ (k : I) (p q : Equiv.Perm I), ∀ j : I,
      M.IsBase {(4,p j),(5,q j), (0,twist L c r k 0 j), (1,twist L c r k 1 j),
        (2,twist L c r k 2 j), (3,twist L c r k 3 j)} :=
  repair_usable hr L c r blocks (usable_of_nearby hr localFive)

#print axioms rota_nearby

/-- All prefixes remain independent after one extension in either
of the two unused rows. No assertion about two extensions at once. -/
def Five (M : Matroid Point) : Prop :=
  ∀ (a : Prefix) (u : I), M.Indep (insert (4,u) (first a)) ∧
    M.Indep (insert (5,u) (first a))

private theorem usable_of_five (hr : Rows M) (h5 : Five M) (L : Layout) (c : I) (r : Fin 4) :
    Usable M L c r := by
  apply usable_of_nearby hr
  intro k _
  exact ⟨fun y => (h5 _ y).2,univ,by simp,fun u _ => (h5 _ u).1⟩

/-- Only the six starting boards need the two blocks. -/
theorem rota_five (hr : Rows M) (h5 : Five M) (L : Layout)
    (blocks : ∀ j, Blocks (boards M L j)) :
    ∃ p₀ p₁ p₂ p₃ p₄ p₅ : Equiv.Perm I, ∀ j : I,
      M.IsBase {(4,p₄ j),(5,p₅ j),(0,p₀ j),(1,p₁ j),(2,p₂ j),(3,p₃ j)} := by
  obtain ⟨k,p,q,h⟩ := repair_usable hr L 0 0 blocks (usable_of_five hr h5 L 0 0)
  let A := twist L 0 0 k
  exact ⟨A 0,A 1,A 2,A 3,p,q,h⟩

#print axioms rota_five


private theorem parity : ∀ v : Word, ∀ s : Word, balanced s → balanced (plus v s) →
    (fiber v true).card % 2 = 0 := by
  apply on_words
  intro a b c d e f
  apply on_words
  revert a b c d e f
  decide +kernel

private theorem even_signs : ∀ v : Word, (fiber v true).card % 2 = 0 →
    ∃ i : Fin 64, balanced (code i) ∧ balanced (plus v (code i)) := by
  apply on_words
  decide +kernel

private theorem perm_balanced {f : Word} (hf : balanced f) (p : Equiv.Perm I) :
    balanced (fun i => f (p i)) := by
  intro b
  rw [← hf b]
  apply Finset.card_bij (fun i _ => p i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ j _ e
    exact p.injective e
  · intro j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩,rfl⟩

/-- Classification for a fixed collection of six boards. It includes
the converse, so the parity obstruction is genuine. -/
theorem failure_iff {B : I → Board} (blocks : ∀ j, Blocks (B j)) :
    ¬ Done B ↔ ∃ f g v : Word, balanced f ∧ balanced g ∧
      (fiber v true).card % 2 = 1 ∧ ∀ j x y, B j x y ↔ g y = xor (v j) (f x) := by
  constructor
  · intro bad
    unfold Blocks at blocks
    choose F G hf hg cov using blocks
    obtain ⟨uf,ug,h⟩ := rigidity hf hg (B := B) cov bad
    obtain ⟨v,eq⟩ := mask 0 uf ug h
    refine ⟨F 0,G 0,v,hf 0,hg 0,?_,eq⟩
    by_contra ho
    obtain ⟨i,hi,hi'⟩ := even_signs v (by omega)
    obtain ⟨p,hp⟩ := const_fits (hf 0) hi
    obtain ⟨q,hq⟩ := const_fits (hg 0) hi'
    exact bad ⟨p,q,fun j => (eq j _ _).mpr (by simp only [hp,hq,plus])⟩
  · rintro ⟨f,g,v,hf,hg,ho,eq⟩ ⟨p,q,h⟩
    have e : plus v (fun i => f (p i)) = fun i => g (q i) :=
      funext fun i => ((eq i _ _).mp (h i)).symm
    have hh := parity v _ (perm_balanced hf p) (by rw [e]; exact perm_balanced hg q)
    omega

#print axioms failure_iff

end ProofAtlas500.Rota
