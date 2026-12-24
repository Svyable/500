import Density
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 1000000
namespace Trifference.ThreeBlock
open Finset
open scoped Classical

variable {W A B : Type*} {s : Finset W} {a : W → A} {b : W → B} {c : W → Fin 3}

private theorem flipSep (h : Separates s a b c) : Separates s b a c := by
  intro x hx y hy z hz i j k
  rcases h x hx y hy z hz i j k with p|p|p
  · exact Or.inr (.inl p)
  · exact Or.inl p
  · exact Or.inr (.inr p)

private theorem different (h : Separates s a b c) (f : Faithful s a b c)
    {x y : W} (hx : x ∈ core s a b) (hy : y ∈ s) (ne : x ≠ y)
    (eq : a x = a y) : c x ≠ c y := by
  have h' : Separates s a c b := fun i hi j hj k hk u v w =>
    (h i hi j hj k hk u v w).imp_right Or.symm
  have f' : Faithful s a c b := fun i hi j hj u v w => f i hi j hj u w v
  exact fun e => private_of_collision h' f' (mem_filter.mp hx).1 hy ne eq e
    (mem_filter.mp hx).2.2

private theorem fourth {i j k l : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k)
    (p : i ≠ l) (q : j ≠ l) (r : k ≠ l) : False := by omega

/-- A third word at the same row forces the two core words to be parallel. -/
theorem parallel (h : Separates s a b c) (f : Faithful s a b c)
    {x y z : W} (hx : x ∈ core s a b) (hy : y ∈ core s a b) (hz : z ∈ s)
    (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) (u : a x = a y) (v : a x = a z) :
    b x = b y := by
  have xs := (mem_filter.mp hx).1
  have ys := (mem_filter.mp hy).1
  have ij := different h f hx ys i u
  have ik := different h f hx hz j v
  have jk := different h f hy hz k (u.symm.trans v)
  have hit (t : W) (ht : t ∈ s) (xt : x ≠ t) (yt : y ≠ t) (zt : z ≠ t)
      (bt : b x = b t ∨ b y = b t) : False := by
    have one := h x xs y ys t ht i xt yt
    have two := h x xs z hz t ht j xt zt
    have three := h y ys z hz t ht k yt zt
    apply fourth (l := c t) ij ik jk <;> unfold Apart at one two three <;> grind
  obtain ⟨p,hp,xp,bp⟩ := (mem_filter.mp hx).2.2
  obtain ⟨q,hq,yq,bq⟩ := (mem_filter.mp hy).2.2
  by_contra ne
  have zp : z = p := by
    by_contra e
    exact hit p hp xp (by grind) e (.inl bp)
  have zq : z = q := by
    by_contra e
    exact hit q hq (by grind) yq e (.inr bq)
  grind

private theorem local_cap (h : Separates s a b c) (f : Faithful s a b c)
    (hs : 3 < s.card) (r : A) :
    ((core s a b).filter (fun x => a x = r)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,y,z,hx,hy,hz,i,j,k⟩ := two_lt_card_iff.mp bad
  obtain ⟨X,ex⟩ := mem_filter.mp hx
  obtain ⟨Y,ey⟩ := mem_filter.mp hy
  obtain ⟨Z,ez⟩ := mem_filter.mp hz
  have xs := (mem_filter.mp X).1
  have ys := (mem_filter.mp Y).1
  have zs := (mem_filter.mp Z).1
  have xy := parallel h f X Y zs i j k (ex.trans ey.symm) (ex.trans ez.symm)
  have xz := parallel h f X Z ys j i k.symm (ex.trans ez.symm) (ex.trans ey.symm)
  have sub : s ⊆ ({x,y,z} : Finset W) := by
    intro t ht
    simp only [mem_insert, mem_singleton]
    by_contra! nt
    have one := h x xs y ys t ht i nt.1.symm nt.2.1.symm
    have two := h x xs z zs t ht j nt.1.symm nt.2.2.symm
    have three := h y ys z zs t ht k nt.2.1.symm nt.2.2.symm
    apply fourth (i := c x) (j := c y) (k := c z) (l := c t) <;>
      unfold Apart at one two three <;> grind
  exact (not_le_of_gt hs) ((card_le_card sub).trans card_le_three)

noncomputable def leaves (s : Finset W) (a : W → A) :=
  s.filter fun x => ¬ Shared s a x

/-- A private occurrence pays two units. Every core occurrence pays one. -/
noncomputable def load (s : Finset W) (a : W → A) (b : W → B) (r : A) :=
  2 * ((leaves s a).filter fun x => a x = r).card +
    ((core s a b).filter fun x => a x = r).card

theorem layer_load (h : Separates s a b c) (f : Faithful s a b c)
    (hs : 3 < s.card) (r : A) : load s a b r ≤ 2 := by
  let U := leaves s a
  let V := core s a b
  change 2 * (U.filter fun x => a x = r).card + (V.filter fun x => a x = r).card ≤ 2
  by_cases e : (U.filter fun x => a x = r).Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨ux,ex⟩ := mem_filter.mp hx
    have only (y : W) (hy : y ∈ s) (ey : a y = r) : x = y := by
      by_contra ne
      exact (mem_filter.mp ux).2 ⟨y,hy,ne,ex.trans ey.symm⟩
    have sub : (U.filter fun x => a x = r) ⊆ {x} := by
      intro y hy
      obtain ⟨uy,ey⟩ := mem_filter.mp hy
      exact mem_singleton.mpr (only y (mem_filter.mp uy).1 ey).symm
    have nil : (V.filter fun x => a x = r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨vy,ey⟩ := mem_filter.mp hy
      have eq := only y (mem_filter.mp vy).1 ey
      subst y
      exact (mem_filter.mp ux).2 (mem_filter.mp vy).2.1
    have bound := card_le_card sub
    rw [card_singleton] at bound
    rw [nil, card_empty]
    omega
  · rw [not_nonempty_iff_eq_empty.mp e, card_empty, mul_zero, zero_add]
    exact local_cap h f hs r

private theorem account [Fintype A] (h : Separates s a b c) (f : Faithful s a b c)
    (hs : 3 < s.card) :
    2 * (leaves s a).card + (core s a b).card ≤ 2 * Fintype.card A ∧
    (2 * (leaves s a).card + (core s a b).card = 2 * Fintype.card A →
      ∀ z ∈ s, Shared s a z → 1 < ((core s a b).filter fun x => a x = a z).card) := by
  let U := leaves s a
  let V := core s a b
  have key (r : A) :
      2 * (U.filter fun x => a x = r).card + (V.filter fun x => a x = r).card ≤ 2 :=
    layer_load h f hs r
  have count (T : Finset W) : (∑ r : A, (T.filter fun x => a x = r).card) = T.card := by
    simpa using (sum_card_fiberwise_eq_card_filter T (univ : Finset A) a)
  have total := sum_le_sum (s := (univ : Finset A)) (fun r _ => key r)
  constructor
  · rw [sum_add_distrib, ← mul_sum, count U, count V] at total
    simpa [U, V, Nat.mul_comm] using total
  intro tight z hz sh
  have no : (U.filter fun x => a x = a z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ut,et⟩ := mem_filter.mp ht
    apply (mem_filter.mp ut).2
    by_cases e : t = z
    · subst t
      exact sh
    · exact ⟨z,hz,e,et⟩
  by_contra bad
  have lt : (∑ r : A, (2 * (U.filter fun x => a x = r).card +
      (V.filter fun x => a x = r).card)) < ∑ _ : A, (2 : ℕ) := by
    apply sum_lt_sum (fun r _ => key r)
    refine ⟨a z, mem_univ _, ?_⟩
    rw [no, card_empty, mul_zero, zero_add]
    exact lt_of_not_ge bad
  rw [sum_add_distrib, ← mul_sum, count U, count V] at lt
  have contra : 2 * (leaves s a).card + (core s a b).card < 2 * Fintype.card A := by
    simpa [U, V, Nat.mul_comm] using lt
  exact contra.ne tight

theorem ternary_cap [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (hs : 3 < s.card) :
    s.card ≤ Fintype.card A + Fintype.card B := by
  have u := (account h f hs).1
  have v := (account (flipSep h) (fun i hi j hj p q r => f i hi j hj q p r) hs).1
  have eq : core s b a = core s a b := by simp [core, and_comm]
  rw [eq] at v
  have sub : s ⊆ leaves s a ∪ leaves s b ∪ core s a b := by
    intro i hi
    simp only [leaves, core, mem_union, mem_filter]
    grind
  have w := card_le_card sub
  have x := card_union_le (leaves s a) (leaves s b)
  have y := card_union_le (leaves s a ∪ leaves s b) (core s a b)
  omega

private theorem no_leaves [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (ha : 2 ≤ Fintype.card A)
    (hab : Fintype.card A ≤ Fintype.card B)
    (large : Fintype.card A + Fintype.card B ≤ s.card) : (leaves s b).card = 0 := by
  by_contra nonzero
  have hs : 3 < s.card := by omega
  have hf : Faithful s b a c := fun i hi j hj p q r => f i hi j hj q p r
  obtain ⟨u,sa⟩ := account h f hs
  obtain ⟨v,sb⟩ := account (flipSep h) hf hs
  have eq : core s b a = core s a b := by simp [core, and_comm]
  rw [eq] at v sb
  have sub : s ⊆ leaves s a ∪ leaves s b ∪ core s a b := by
    intro i hi
    simp only [leaves, core, mem_union, mem_filter]
    grind
  have w := card_le_card sub
  have union := card_union_add_card_inter (leaves s a) (leaves s b)
  have upper := card_union_le (leaves s a ∪ leaves s b) (core s a b)
  have dis : (leaves s a ∩ leaves s b).card = 0 := by omega
  have la := sa (by omega)
  have lb := sb (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (leaves s b).card by omega)
  obtain ⟨zs,zb⟩ := mem_filter.mp hz
  have za : Shared s a z := by
    by_contra bad
    have pos := card_pos.mpr (show (leaves s a ∩ leaves s b).Nonempty from
      ⟨z,mem_inter.mpr ⟨mem_filter.mpr ⟨zs,bad⟩,hz⟩⟩)
    omega
  obtain ⟨x,hx,y,hy,i⟩ := one_lt_card.mp (la z zs za)
  obtain ⟨X,ex⟩ := mem_filter.mp hx
  obtain ⟨Y,ey⟩ := mem_filter.mp hy
  have xs := (mem_filter.mp X).1
  have ys := (mem_filter.mp Y).1
  have nz (t) (ht : t ∈ core s a b) : t ≠ z := by
    rintro rfl
    exact zb (mem_filter.mp ht).2.2
  have xy := ex.trans ey.symm
  have bb := parallel h f X Y zs i (nz x X) (nz y Y) xy ex
  have col (t) (ht : t ∈ s) (tx : t ≠ x) (ty : t ≠ y) : Apart c x y t :=
    ((h x xs y ys t ht i tx.symm ty.symm).resolve_left
      (fun e => e.1 xy)).resolve_left (fun e => e.1 bb)
  have same (t) (ht : t ∈ s) (tx : t ≠ x) (ty : t ≠ y) : c z = c t := by
    have p := col z zs (nz x X).symm (nz y Y).symm
    have q := col t ht tx ty
    by_contra ne
    exact fourth p.1 p.2.1 p.2.2 q.2.1 q.2.2 ne
  have only (t) (ht : t ∈ core s a b) : b t = b x := by
    by_contra ne
    obtain ⟨ts,_,j,hj,tj,bj⟩ := mem_filter.mp ht
    exact different (flipSep h) hf (eq.symm ▸ ht) hj tj bj
      ((same t ts (by grind) (by grind)).symm.trans (same j hj (by grind) (by grind)))
  have subcore : core s a b ⊆ {x,y} := by
    intro t ht
    simp only [mem_insert,mem_singleton]
    by_contra! ne
    have ts := (mem_filter.mp ht).1
    have ct := same t ts ne.1 ne.2
    have bt := only t ht
    have sep := h x xs z zs t ts (nz x X) ne.1.symm (nz t ht).symm
    unfold Apart at sep
    grind
  have small := (card_le_card subcore).trans card_le_two
  have all : s ⊆ leaves s b ∪ core s a b := by
    intro t ht
    by_cases sh : Shared s b t
    · obtain ⟨j,hj,_,_,_⟩ := one_lt_card.mp (lb t ht sh)
      obtain ⟨J,bj⟩ := mem_filter.mp hj
      have bt := (only j J).symm.trans bj
      by_cases tx : t = x
      · exact mem_union_right _ (tx.symm ▸ X)
      by_cases ty : t = y
      · exact mem_union_right _ (ty.symm ▸ Y)
      have ct := same t ht tx ty
      have sep := h x xs z zs t ht (nz x X) (Ne.symm tx) (by
        intro e
        subst t
        exact zb sh)
      unfold Apart at sep
      grind
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,sh⟩)
  have last := (card_le_card all).trans (card_union_le _ _)
  omega

/-- Equality needs equally large blocks once the smaller one has two symbols. -/
theorem unequal_cap [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (ha : 2 ≤ Fintype.card A)
    (hab : Fintype.card A < Fintype.card B) :
    s.card < Fintype.card A + Fintype.card B := by
  by_contra! large
  have hs : 3 < s.card := by omega
  have nb := no_leaves h f ha hab.le large
  have u := (account h f hs).1
  have cov : s ⊆ leaves s a ∪ leaves s b ∪ core s a b := by
    intro i hi
    simp only [leaves, core, mem_union, mem_filter]
    grind
  have w := (card_le_card cov).trans (card_union_le _ _)
  have t := card_union_le (leaves s a) (leaves s b)
  omega

private theorem mates (h : Separates s a b c) (f : Faithful s a b c)
    (hs : 3 < s.card) (all : core s a b = s) :
    ∃ g : W → W, ∀ x ∈ s, g x ∈ s ∧ x ≠ g x ∧ a x = a (g x) ∧ g (g x) = x := by
  have pick (x : W) : ∃ y, x ∈ s → y ∈ s ∧ x ≠ y ∧ a x = a y := by
    by_cases hx : x ∈ s
    · have mem : x ∈ core s a b := by rw [all]; exact hx
      obtain ⟨y,hy,i,e⟩ := (mem_filter.mp mem).2.1
      exact ⟨y,fun _ => ⟨hy,i,e⟩⟩
    · exact ⟨x,fun e => (hx e).elim⟩
  choose g hg using pick
  refine ⟨g, ?_⟩
  intro x hx
  obtain ⟨hy,i,e⟩ := hg x hx
  obtain ⟨hz,j,d⟩ := hg (g x) hy
  refine ⟨hy,i,e,?_⟩
  by_contra ne
  have cap := local_cap h f hs (a x)
  rw [all] at cap
  exact (not_lt_of_ge cap) (two_lt_card_iff.mpr ⟨x,g x,g (g x),
    mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hy,e.symm⟩,
    mem_filter.mpr ⟨hz,(e.trans d).symm⟩,i,Ne.symm ne,j⟩)

private theorem perm_sum (g : W → W) (v : W → ℕ)
    (m : ∀ x ∈ s, g x ∈ s) (inv : ∀ x ∈ s, g (g x) = x) :
    ∑ x ∈ s, v (g x) = ∑ x ∈ s, v x := by
  apply sum_bij (fun x _ => g x)
  · exact m
  · intro x hx y hy e
    exact (inv x hx).symm.trans ((congrArg g e).trans (inv y hy))
  · intro x hx
    exact ⟨g x, m x hx, inv x hx⟩
  · intro x _
    rfl

/-- Equality in the two budgets forces the same number of words of each color. -/
theorem balanced_divides [Fintype A] [Fintype B] (h : Separates s a b c)
    (f : Faithful s a b c) (ha : 2 ≤ Fintype.card A)
    (hab : Fintype.card A = Fintype.card B)
    (tight : s.card = Fintype.card A + Fintype.card B) :
    3 ∣ Fintype.card A := by
  have hs : 3 < s.card := by omega
  have hf : Faithful s b a c := fun i hi j hj p q r => f i hi j hj q p r
  have nb := no_leaves h f ha (by omega) tight.ge
  have na := no_leaves (flipSep h) hf (by omega) (by omega) (by omega)
  have all : core s a b = s := by
    apply filter_true_of_mem
    intro x hx
    constructor
    · by_contra ne
      have pos := card_pos.mpr (show (leaves s a).Nonempty from
        ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩)
      omega
    · by_contra ne
      have pos := card_pos.mpr (show (leaves s b).Nonempty from
        ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩)
      omega
  have rev : core s b a = s := by
    rw [show core s b a = core s a b by simp [core, and_comm], all]
  obtain ⟨g,hg⟩ := mates h f hs all
  obtain ⟨k,hk⟩ := mates (flipSep h) hf hs rev
  let v : W → ℕ := fun x => if c x = 0 then 1 else 0
  have count (x : W) (hx : x ∈ s) : v x + v (g x) + v (k x) = 1 := by
    obtain ⟨gy,i,e,ig⟩ := hg x hx
    obtain ⟨ky,j,d,_⟩ := hk x hx
    have ne : g x ≠ k x := by
      intro bad
      have sub : s ⊆ ({x,g x} : Finset W) := by
        intro t ht
        simp only [mem_insert,mem_singleton]
        by_contra! outside
        have diff (u : W) (hu : u ∈ s) (ux : u ≠ x) (uy : u ≠ g x) : Apart c x (g x) u := by
          have sep := h x hx (g x) gy u hu i ux.symm uy.symm
          unfold Apart at sep ⊢
          grind
        obtain ⟨gu,ti,te,gi⟩ := hg t ht
        have p := diff t ht outside.1 outside.2
        have q := diff (g t) gu (by grind) (by grind)
        have neq := different h f (show t ∈ core s a b by rw [all]; exact ht) gu ti te
        exact fourth p.1 p.2.1 p.2.2 q.2.1 q.2.2 neq
      have small := (card_le_card sub).trans card_le_two
      omega
    have triple := ((h x hx (g x) gy (k x) ky i j ne).resolve_left
      (fun p => p.1 e)).resolve_left (fun p => p.2.1 d)
    unfold Apart at triple
    simp only [v]
    split_ifs <;> omega
  have total := sum_const_nat (s := s) (f := fun x => v x + v (g x) + v (k x)) count
  rw [sum_add_distrib, sum_add_distrib,
    perm_sum g v (fun x hx => (hg x hx).1) (fun x hx => (hg x hx).2.2.2),
    perm_sum k v (fun x hx => (hk x hx).1) (fun x hx => (hk x hx).2.2.2)] at total
  omega

def left6 (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩
def right6 (i : Fin 6) : Fin 3 := ⟨((i.val + 1) % 6) / 2, by omega⟩
def color6 (i : Fin 6) : Fin 3 := ⟨i.val % 3, by omega⟩

private theorem six : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
    Apart left6 x y z ∨ Apart right6 x y z ∨ Apart color6 x y z := by
  unfold Apart
  decide +kernel

private theorem pair6 : ∀ x y : Fin 6, left6 x = left6 y → right6 x = right6 y → x = y := by
  decide +kernel

/-- Disjoint six-cycles attain equality whenever the side is a multiple of three. -/
theorem six_cycles (n : ℕ) :
    let s := (univ : Finset (Fin n × Fin 6))
    let a := fun x : Fin n × Fin 6 => (x.1, left6 x.2)
    let b := fun x : Fin n × Fin 6 => (x.1, right6 x.2)
    let c := fun x : Fin n × Fin 6 => color6 x.2
    Separates s a b c ∧ Faithful s a b c ∧
      s.card = Fintype.card (Fin n × Fin 3) + Fintype.card (Fin n × Fin 3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ ⟨k,z⟩ _ u v w
    have xy := pair6 x y
    have xz := pair6 x z
    have yz := pair6 y z
    have sep := six x y z
    unfold Apart at sep ⊢
    simp only at u v w ⊢
    grind
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ u v _
    simp only [Prod.mk.injEq] at u v ⊢
    exact ⟨u.1, pair6 x y u.2 v.2⟩
  · simp [Fintype.card_prod]
    omega

#print axioms balanced_divides
#print axioms six_cycles

/-- The two central words have distinct ternary colors. All other
words have color zero and form two disjoint stars. -/
abbrev Index (P Q : Type*) := Sum P (Sum Unit (Sum Unit Q))

variable {P Q : Type*}

def row : Index P Q → Option P
  | .inl p => some p
  | .inr _ => none

def col : Index P Q → Option (Option Q)
  | .inl _ => none
  | .inr (.inl _) => some none
  | .inr (.inr (.inl _)) => some none
  | .inr (.inr (.inr q)) => some (some q)

def ink : Index P Q → Fin 3
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | _ => 0

set_option maxHeartbeats 1000000 in
theorem stars [Fintype P] [Fintype Q] :
    Separates (univ : Finset (Index P Q)) row col ink := by
  intro i _ j _ k _ u v w
  rcases i with i | (⟨⟩ | (⟨⟩ | i)) <;> rcases j with j | (⟨⟩ | (⟨⟩ | j)) <;>
    rcases k with k | (⟨⟩ | (⟨⟩ | k)) <;>
    simp_all [Apart, row, col, ink]

theorem stars_faithful [Fintype P] [Fintype Q] :
    Faithful (univ : Finset (Index P Q)) row col ink := by
  intro i _ j _ u v w
  rcases i with i | (⟨⟩ | (⟨⟩ | i)) <;> rcases j with j | (⟨⟩ | (⟨⟩ | j)) <;>
    simp_all [row, col, ink]

theorem sharp (m n : ℕ) :
    let s := (univ : Finset (Index (Fin m) (Fin n)))
    Separates s row col ink ∧ Faithful s row col ink ∧
    s.card + 1 = Fintype.card (Option (Fin m)) + Fintype.card (Option (Option (Fin n))) := by
  refine ⟨stars, stars_faithful, ?_⟩
  simp [Index, Fintype.card_sum, Fintype.card_option]
  omega

/-- Attainable numbers of distinct words on alphabets of sizes m,n,3. -/
def spectrum (m n : ℕ) : Set ℕ :=
  {k | ∃ (A B W : Type) (ia : Fintype A) (ib : Fintype B)
    (s : Finset W) (a : W → A) (b : W → B) (c : W → Fin 3),
    @Fintype.card A ia = m ∧ @Fintype.card B ib = n ∧
    Separates s a b c ∧ Faithful s a b c ∧ s.card = k}

theorem exact_maximum (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    IsGreatest (spectrum m n) (if m = n ∧ 3 ∣ m then m + n else m + n - 1) := by
  constructor
  · split
    · rename_i h
      obtain ⟨e,k,hk⟩ := h
      obtain ⟨sep,faith,_⟩ := six_cycles k
      refine ⟨Fin k × Fin 3, Fin k × Fin 3, Fin k × Fin 6, inferInstance, inferInstance,
        univ, (fun x => (x.1, left6 x.2)), (fun x => (x.1, right6 x.2)), (fun x => color6 x.2), ?_, ?_, sep, faith, ?_⟩ <;>
        simp <;> omega
    · obtain ⟨sep,faith,_⟩ := sharp (m-1) (n-2)
      refine ⟨Option (Fin (m-1)), Option (Option (Fin (n-2))), Index (Fin (m-1)) (Fin (n-2)),
        inferInstance, inferInstance, univ, row, col, ink, ?_, ?_, sep, faith, ?_⟩ <;>
        simp [Index] <;> omega
  · rintro k ⟨A,B,W,ia,ib,s,a,b,c,ma,nb,h,f,rfl⟩
    let _ : Fintype A := ia
    let _ : Fintype B := ib
    by_cases hs : 3 < s.card
    · have cap := ternary_cap h f hs
      split
      · omega
      · rename_i bad
        by_contra! big
        by_cases eq : m = n
        · have div := balanced_divides h f (by omega) (by omega) (by omega)
          exact bad ⟨eq, ma ▸ div⟩
        · have strict := unequal_cap h f (by omega) (by omega)
          omega
    · split <;> omega


/-- Swapping the first two coordinates preserves every attainable size. -/
theorem spectrum_swap (m n : ℕ) : spectrum m n = spectrum n m := by
  have forward (i j k : ℕ) (h : k ∈ spectrum i j) : k ∈ spectrum j i := by
    rcases h with ⟨A, B, W, ia, ib, s, a, b, c, ha, hb, hs, hf, hk⟩
    exact ⟨B, A, W, ib, ia, s, b, a, c, hb, ha, flipSep hs,
      fun x hx y hy u v w => hf x hx y hy v u w, hk⟩
  exact Set.ext (fun k => ⟨forward m n k, forward n m k⟩)

/-- Exact maximum for all pairs of sizes at least two, without choosing an order. -/
theorem exact_maximum_symmetric (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IsGreatest (spectrum m n) (if m = n ∧ 3 ∣ m then m + n else m + n - 1) := by
  rcases le_total m n with h | h
  · exact exact_maximum m n hm h
  · rw [spectrum_swap m n]
    have value :
        (if m = n ∧ 3 ∣ m then m + n else m + n - 1) =
          (if n = m ∧ 3 ∣ n then n + m else n + m - 1) := by
      by_cases e : m = n
      · subst n
        rfl
      · simp [e, Ne.symm e, Nat.add_comm]
    rw [value]
    exact exact_maximum n m hn h

#print axioms spectrum_swap
#print axioms exact_maximum_symmetric

#print axioms exact_maximum

#print axioms unequal_cap
#print axioms stars
#print axioms stars_faithful
#print axioms sharp

#print axioms parallel
#print axioms ternary_cap
end Trifference.ThreeBlock
