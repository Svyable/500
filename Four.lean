module
public import Ternary

@[expose] public section


set_option maxHeartbeats 2000000
namespace Trifference.ThreeBlock
open Finset
open scoped Classical
variable {W A B C : Type*} {s : Finset W} {a : W → A} {b : W → B} {c : W → C}

/-- Each active symbol divides a budget among its incident words.
At degree d the price per word is D - d, truncated at zero. -/
private theorem prices (t : Finset W) (a : W → A) (D L : ℕ)
    (bound : ∀ d : ℕ, d * (D - d) ≤ L) :
    (∑ x ∈ t, (D - (fiber t a x).card)) ≤ (t.image a).card * L := by
  let p := fun x => D - (fiber t a x).card
  change (∑ x ∈ t, p x) ≤ _
  rw [← sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem a hx) p]
  have key (r : A) : (∑ x ∈ t with a x = r, p x) ≤ L := by
    let u := t.filter fun x => a x = r
    have eq : (∑ x ∈ u, p x) = ∑ _x ∈ u, (D - u.card) := by
      apply sum_congr rfl
      intro x hx
      simp only [p, fiber, (mem_filter.mp hx).2, u]
    change (∑ x ∈ u, p x) ≤ L
    rw [eq]
    simpa using bound u.card
  simpa using sum_le_sum (s := t.image a) (fun r _ => key r)

private theorem unused [Fintype A] (s : Finset W) (a : W → A) (b : W → B) :
    (leaves s a).card + ((core s a b).image a).card ≤ Fintype.card A := by
  have inj : Set.InjOn a ↑(leaves s a) := by
    intro x hx y hy e
    by_contra ne
    exact (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,ne,e⟩
  have dis : Disjoint ((leaves s a).image a) ((core s a b).image a) := by
    rw [disjoint_left]
    intro r hr ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    apply (mem_filter.mp hx).2
    by_cases e : x = y
    · subst y
      exact (mem_filter.mp hy).2.1
    exact ⟨y,(mem_filter.mp hy).1,e,eq.symm⟩
  rw [← card_image_of_injOn inj, ← card_union_of_disjoint dis]
  exact card_le_univ _

/-- Uniform bound for any palette if the first two coordinates determine a word. -/
theorem simple_density [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c)
    (simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y)
    (L : ℕ) (large : Fintype.card C + 1 ≤ L)
    (budget : ∀ d : ℕ, d * (Fintype.card C + 1 - d) ≤ L) :
    s.card * (Fintype.card C + 1) ≤ (Fintype.card A + Fintype.card B) * L := by
  let t := core s a b
  let D := Fintype.card C + 1
  have key (x : W) (hx : x ∈ t) :
      D ≤ (D - (fiber t a x).card) + (D - (fiber t b x).card) := by
    let X := fiber t a x
    let Y := fiber t b x
    have hu : (X ∪ Y).card ≤ Fintype.card C :=
      (card_le_card_of_injOn c (fun _ _ => mem_univ _) (decode h f (mem_filter.mp hx).1)).trans
        (card_le_univ _)
    have sub : X ∩ Y ⊆ {x} := by
      intro y hy
      obtain ⟨u,v⟩ := mem_inter.mp hy
      exact mem_singleton.mpr (simple y (mem_filter.mp (mem_filter.mp u).1).1 x
        (mem_filter.mp hx).1 (mem_filter.mp u).2 (mem_filter.mp v).2)
    have hi := card_le_card sub
    rw [card_singleton] at hi
    have e := card_union_add_card_inter X Y
    change Fintype.card C + 1 ≤ (Fintype.card C + 1 - X.card) + (Fintype.card C + 1 - Y.card)
    omega
  have cost := sum_le_sum (s := t) key
  rw [sum_const, sum_add_distrib] at cost
  have total : t.card * D ≤ (t.image a).card * L + (t.image b).card * L := by
    simpa using cost.trans (Nat.add_le_add (prices t a D L budget) (prices t b D L budget))
  have ua := unused s a b
  have ub := unused s b a
  rw [show core s b a = core s a b by simp [core, and_comm]] at ub
  have cap := Nat.mul_le_mul_right L (Nat.add_le_add ua ub)
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at cap
  have sub : s ⊆ leaves s a ∪ leaves s b ∪ t := by
    intro i hi
    simp only [leaves, t, core, mem_union, mem_filter]
    grind
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (Nat.le_refl t.card)))
  apply (Nat.mul_le_mul_right D cnt).trans
  rw [Nat.add_mul]
  have lp := Nat.mul_le_mul_left ((leaves s a).card + (leaves s b).card) large
  rw [Nat.add_mul _ _ L] at lp
  apply le_trans _ cap
  unfold D t at total
  unfold D t
  omega

private theorem only_two {i j x y z : Fin 4} (ij : i ≠ j)
    (u : i ≠ x ∧ j ≠ x) (v : i ≠ y ∧ j ≠ y) (w : i ≠ z ∧ j ≠ z) :
    ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by omega

/-- Removing a doubled cell leaves only two colors. -/
theorem doubled_cell [Fintype A] [Fintype B] {ink : W → Fin 4}
    (h : Separates s a b ink) (f : Faithful s a b ink)
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    {i j : W} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (ea : a i = a j) (eb : b i = b j) :
    s.card ≤ Fintype.card A + Fintype.card B := by
  let t := (s.erase i).erase j
  have size : t.card + 2 = s.card := by
    have u := card_erase_add_one hi
    have v := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hj⟩ : j ∈ s.erase i)
    unfold t
    omega
  have sub (x : W) (hx : x ∈ t) : x ∈ s :=
    (mem_erase.mp (mem_erase.mp hx).2).2
  have avoid (x : W) (hx : x ∈ t) : ink i ≠ ink x ∧ ink j ≠ ink x := by
    obtain ⟨xj,hx'⟩ := mem_erase.mp hx
    rcases h i hi j hj x (sub x hx) ne (mem_erase.mp hx').1.symm xj.symm with p|p|p
    · exact False.elim (p.1 ea)
    · exact False.elim (p.1 eb)
    exact p.2
  have sep (x : W) (hx : x ∈ t) (y : W) (hy : y ∈ t) (z : W) (hz : z ∈ t)
      (u : x ≠ y) (v : x ≠ z) (w : y ≠ z) : Apart a x y z ∨ Apart b x y z := by
    rcases h x (sub x hx) y (sub y hy) z (sub z hz) u v w with p|p|p
    · exact .inl p
    · exact .inr p
    exact False.elim (only_two (fun e => ne (f i hi j hj ea eb e))
      (avoid x hx) (avoid y hy) (avoid z hz) p)
  by_cases small : t.card ≤ 2
  · omega
  let g := fun x => (a x,b x)
  have inj : Set.InjOn g ↑t := by
    intro x hx y hy eq
    by_contra xy
    have rem : ((t.erase x).erase y).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩), card_erase_of_mem hx]
      omega
    obtain ⟨z,hz⟩ := rem
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    rcases sep x hx y hy z hz xy zx.symm zy.symm with p|p
    · exact p.1 (congrArg Prod.fst eq)
    · exact p.1 (congrArg Prod.snd eq)
  have good : Trifference.TwoBlock.DistinguishesInABlock (t.image g) := by
    intro x hx y hy z hz
    obtain ⟨i',hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j',hj',rfl⟩ := mem_image.mp hy
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hz
    intro u v w
    exact sep i' hi' j' hj' k' hk' (mt (congrArg g) u) (mt (congrArg g) v) (mt (congrArg g) w)
  have bound := Trifference.TwoBlock.card_le_of_distinguishes _ good ha hb
  rw [card_image_of_injOn inj] at bound
  omega

theorem four_cap [Fintype A] [Fintype B] {ink : W → Fin 4}
    (h : Separates s a b ink) (f : Faithful s a b ink)
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B) :
    s.card * 5 ≤ (Fintype.card A + Fintype.card B) * 6 := by
  by_cases simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y
  · have price (d : ℕ) : d * (5 - d) ≤ 6 := by
      by_cases e : 5 ≤ d
      · rw [Nat.sub_eq_zero_of_le e, Nat.mul_zero]; omega
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide
    simpa using simple_density h f simple 6 (by simp) (by simpa using price)
  push Not at simple
  obtain ⟨i,hi,j,hj,u,v,w⟩ := simple
  have := doubled_cell h f ha hb hi hj w u v
  omega

/-- Incidences of vertices and edges of K₄, colored by the opposite endpoint. -/
def vertex : Fin 12 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | 4 => 0
  | 5 => 3
  | 6 => 1
  | 7 => 2
  | 8 => 1
  | 9 => 3
  | 10 => 2
  | 11 => 3
def edge : Fin 12 → Fin 6
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 3
  | 8 => 4
  | 9 => 4
  | 10 => 5
  | 11 => 5
def opposite : Fin 12 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0
  | 4 => 3
  | 5 => 0
  | 6 => 2
  | 7 => 1
  | 8 => 3
  | 9 => 1
  | 10 => 3
  | 11 => 2
private theorem twelve : ∀ x y z : Fin 12, x ≠ y → x ≠ z → y ≠ z →
    Apart vertex x y z ∨ Apart edge x y z ∨ Apart opposite x y z := by
  unfold Apart
  decide +kernel

private theorem pair12 : ∀ x y : Fin 12, vertex x = vertex y → edge x = edge y → x = y := by
  decide +kernel

/-- Disjoint copies of the incidence graph attain the four-color bound. -/
theorem tetrahedra (n : ℕ) :
    let s := (univ : Finset (Fin n × Fin 12))
    let a := fun x : Fin n × Fin 12 => (x.1, vertex x.2)
    let b := fun x : Fin n × Fin 12 => (x.1, edge x.2)
    let c := fun x : Fin n × Fin 12 => opposite x.2
    Separates s a b c ∧ Faithful s a b c ∧
      s.card = 12 * n := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ ⟨k,z⟩ _ u v w
    have xy := pair12 x y
    have xz := pair12 x z
    have yz := pair12 y z
    have sep := twelve x y z
    unfold Apart at sep ⊢
    simp only at u v w ⊢
    grind
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ u v _
    simp only [Prod.mk.injEq] at u v ⊢
    exact ⟨u.1, pair12 x y u.2 v.2⟩
  · simp [Fintype.card_prod, Nat.mul_comm]


/-- The exact optimum on 4n rows, 6n columns and four colors. -/
theorem exact_four (n : ℕ) (hn : 0 < n) :
    IsGreatest {k : ℕ | ∃ (a : Fin k → Fin n × Fin 4) (b : Fin k → Fin n × Fin 6)
      (c : Fin k → Fin 4), Separates univ a b c ∧ Faithful univ a b c} (12 * n) := by
  constructor
  · let e := (Fintype.equivFinOfCardEq (α := Fin n × Fin 12)
      (show Fintype.card (Fin n × Fin 12) = 12 * n by simp [Fintype.card_prod, Nat.mul_comm])).symm
    refine ⟨fun x => ((e x).1, vertex (e x).2), fun x => ((e x).1, edge (e x).2),
      fun x => opposite (e x).2, ?_, ?_⟩
    · intro x _ y _ z _ u v w
      exact (tetrahedra n).1 _ (mem_univ (e x)) _ (mem_univ (e y)) _ (mem_univ (e z))
        (mt (fun he => e.injective he) u) (mt (fun he => e.injective he) v) (mt (fun he => e.injective he) w)
    · intro x _ y _ u v w
      exact e.injective ((tetrahedra n).2.1 _ (mem_univ (e x)) _ (mem_univ (e y)) u v w)
  · rintro k ⟨a,b,c,h,f⟩
    have cap := four_cap h f (by simp [Fintype.card_prod]; omega)
      (by simp [Fintype.card_prod]; omega)
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at cap
    omega


private def mixedRow {u v : ℕ} :
    (Fin u × Fin 12) ⊕ (Fin v × Fin 12) → (Fin u × Fin 4) ⊕ (Fin v × Fin 6)
  | .inl (i, x) => .inl (i, vertex x)
  | .inr (i, x) => .inr (i, edge x)

private def mixedCol {u v : ℕ} :
    (Fin u × Fin 12) ⊕ (Fin v × Fin 12) → (Fin u × Fin 6) ⊕ (Fin v × Fin 4)
  | .inl (i, x) => .inl (i, edge x)
  | .inr (i, x) => .inr (i, vertex x)

private def mixedInk {u v : ℕ} : (Fin u × Fin 12) ⊕ (Fin v × Fin 12) → Fin 4
  | .inl (_, x) => opposite x
  | .inr (_, x) => opposite x

private theorem mixed_valid (u v : ℕ) :
    Separates univ (mixedRow (u := u) (v := v)) mixedCol mixedInk ∧
      Faithful univ (mixedRow (u := u) (v := v)) mixedCol mixedInk := by
  constructor
  · rintro (⟨i,x⟩ | ⟨i,x⟩) _ (⟨j,y⟩ | ⟨j,y⟩) _ (⟨k,z⟩ | ⟨k,z⟩) _ hxy hxz hyz
    all_goals
      have pxy := pair12 x y
      have pxz := pair12 x z
      have pyz := pair12 y z
      have sep := twelve x y z
      simp only [mixedRow, mixedCol, mixedInk, Apart] at *
      grind
  · rintro (⟨i,x⟩ | ⟨i,x⟩) _ (⟨j,y⟩ | ⟨j,y⟩) _ hrow hcol _
    all_goals
      have pxy := pair12 x y
      simp only [mixedRow, mixedCol] at *
      grind

/-- The four-color bound is attained by any nonempty mixture of the two tetrahedron orientations. -/
theorem exact_four_mixed (u v : ℕ) (h : 0 < u + v) :
    IsGreatest {k : ℕ | ∃
      (a : Fin k → (Fin u × Fin 4) ⊕ (Fin v × Fin 6))
      (b : Fin k → (Fin u × Fin 6) ⊕ (Fin v × Fin 4))
      (c : Fin k → Fin 4), Separates univ a b c ∧ Faithful univ a b c}
      (12 * (u + v)) := by
  constructor
  · let e := (Fintype.equivFinOfCardEq
      (α := (Fin u × Fin 12) ⊕ (Fin v × Fin 12))
      (show Fintype.card ((Fin u × Fin 12) ⊕ (Fin v × Fin 12)) = 12 * (u + v) by
        simp [Fintype.card_sum, Fintype.card_prod]
        omega)).symm
    obtain ⟨hs, hf⟩ := mixed_valid u v
    refine ⟨mixedRow ∘ e, mixedCol ∘ e, mixedInk ∘ e, ?_, ?_⟩
    · intro x _ y _ z _ hxy hxz hyz
      exact hs _ (mem_univ (e x)) _ (mem_univ (e y)) _ (mem_univ (e z))
        (mt (fun he => e.injective he) hxy) (mt (fun he => e.injective he) hxz)
        (mt (fun he => e.injective he) hyz)
    · intro x _ y _ hrow hcol hink
      exact e.injective (hf _ (mem_univ (e x)) _ (mem_univ (e y)) hrow hcol hink)
  · rintro k ⟨a, b, c, hs, hf⟩
    have cap := four_cap hs hf (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
      (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    simp only [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at cap
    omega

#print axioms exact_four_mixed

#print axioms simple_density
#print axioms doubled_cell
#print axioms four_cap
#print axioms tetrahedra
#print axioms exact_four
end Trifference.ThreeBlock
