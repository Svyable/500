module
public import Four

@[expose] public section


set_option maxHeartbeats 2000000
namespace Trifference.ThreeBlock
open Finset
open scoped Classical
variable {W A B C : Type*} {s : Finset W} {a : W → A} {b : W → B} {c : W → C}

/-- Each active symbol divides a budget among its incident words.
At degree d the price per word is D - 2*d, truncated at zero. -/
private theorem prices (t : Finset W) (a : W → A) (D L : ℕ)
    (bound : ∀ d : ℕ, d * (D - 2*d) ≤ L) :
    (∑ x ∈ t, (D - 2*(fiber t a x).card)) ≤ (t.image a).card * L := by
  let p := fun x => D - 2*(fiber t a x).card
  change (∑ x ∈ t, p x) ≤ _
  rw [← sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem a hx) p]
  have key (r : A) : (∑ x ∈ t with a x = r, p x) ≤ L := by
    let u := t.filter fun x => a x = r
    have eq : (∑ x ∈ u, p x) = ∑ _x ∈ u, (D - 2*u.card) := by
      apply sum_congr rfl
      intro x hx
      simp only [p, fiber, (mem_filter.mp hx).2, u]
    change (∑ x ∈ u, p x) ≤ L
    rw [eq]
    simpa using bound u.card
  simpa using sum_le_sum (s := t.image a) (fun r _ => key r)

private theorem pricesExtra (t : Finset W) (a : W → A) (D L : ℕ)
    (bound : ∀ d : ℕ, d * (D - 2*d + if d = 1 then 1 else 0) ≤ L) :
    (∑ x ∈ t, (D - 2*(fiber t a x).card + if (fiber t a x).card = 1 then 1 else 0)) ≤ (t.image a).card * L := by
  let p := fun x => D - 2*(fiber t a x).card + if (fiber t a x).card = 1 then 1 else 0
  change (∑ x ∈ t, p x) ≤ _
  rw [← sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem a hx) p]
  have key (r : A) : (∑ x ∈ t with a x = r, p x) ≤ L := by
    let u := t.filter fun x => a x = r
    have eq : (∑ x ∈ u, p x) = ∑ _x ∈ u, (D - 2*u.card + if u.card = 1 then 1 else 0) := by
      apply sum_congr rfl
      intro x hx
      simp only [p, fiber, (mem_filter.mp hx).2, u]
    change (∑ x ∈ u, p x) ≤ L
    rw [eq]
    simpa using bound u.card
  simpa using sum_le_sum (s := t.image a) (fun r _ => key r)

private theorem unused [Fintype A] (s : Finset W) (a : W → A) (t : Finset W) (sub : t ⊆ s) :
    (leaves s a \ t).card + ((t).image a).card ≤ Fintype.card A := by
  have inj : Set.InjOn a ↑(leaves s a \ t) := by
    intro x hx y hy e
    by_contra ne
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2 ⟨y,(mem_filter.mp (mem_sdiff.mp hy).1).1,ne,e⟩
  have dis : Disjoint ((leaves s a \ t).image a) ((t).image a) := by
    rw [disjoint_left]
    intro r hr ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hy)
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2 ⟨y,sub hy,ne,eq.symm⟩
  rw [← card_image_of_injOn inj, ← card_union_of_disjoint dis]
  exact card_le_univ _


private theorem extendDecode {t : Finset W} (sub : t ⊆ s)
    (one : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x ∈ core s a b ∨ y ∈ core s a b) (h : Separates s a b c) (f : Faithful s a b c)
    {e : W} (he : e ∈ s) :
    Set.InjOn c ↑(fiber t a e ∪ fiber t b e) := by
  classical
  have unpack (x : W)
      (hx : x ∈ fiber t a e ∪ fiber t b e) :
      x ∈ t ∧ (a x = a e ∨ b x = b e) := by
    rcases mem_union.mp hx with ha | hb
    · exact ⟨(mem_filter.mp ha).1, Or.inl (mem_filter.mp ha).2⟩
    · exact ⟨(mem_filter.mp hb).1, Or.inr (mem_filter.mp hb).2⟩
  intro x hx y hy ec
  obtain ⟨xt,xp⟩ := unpack x hx
  obtain ⟨yt,yp⟩ := unpack y hy
  by_contra ne
  have xs := sub xt
  have ys := sub yt
  have alt := one x xt y yt ne
  have na : a x ≠ a y := by
    intro eq
    have h' : Separates s a c b := fun u hu v hv w hw i j k =>
      (h u hu v hv w hw i j k).imp_right Or.symm
    have f' : Faithful s a c b := fun u hu v hv i j k => f u hu v hv i k j
    rcases alt with h₁|h₂
    · exact private_of_collision h' f' xs ys ne eq ec (mem_filter.mp h₁).2.2
    · exact private_of_collision h' f' ys xs (Ne.symm ne) eq.symm ec.symm (mem_filter.mp h₂).2.2
  have nb : b x ≠ b y := by
    intro eq
    have h' : Separates s b c a := by
      intro u hu v hv w hw i j k
      rcases h u hu v hv w hw i j k with r | r | r
      · exact Or.inr (Or.inr r)
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
    have f' : Faithful s b c a := fun u hu v hv i j k => f u hu v hv k i j
    rcases alt with h₁|h₂
    · exact private_of_collision h' f' xs ys ne eq ec (mem_filter.mp h₁).2.1
    · exact private_of_collision h' f' ys xs (Ne.symm ne) eq.symm ec.symm (mem_filter.mp h₂).2.1
  have xe : x ≠ e := by
    intro eq
    subst e
    exact yp.elim (fun t => na t.symm) (fun t => nb t.symm)
  have ye : y ≠ e := by
    intro eq
    subst e
    exact xp.elim na nb
  rcases h x xs y ys e he ne xe ye with ha | hb | hc
  · exact nb ((xp.resolve_left ha.2.1).trans (yp.resolve_left ha.2.2).symm)
  · exact na ((xp.resolve_right hb.2.1).trans (yp.resolve_right hb.2.2).symm)
  · exact hc.1 ec

/-- Independent row and column budgets. The slopes may be scaled together. -/
theorem rectangular {t : Finset W} (subt : t ⊆ s) (keep : core s a b ⊆ t)
    (one : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → x ∈ core s a b ∨ y ∈ core s a b) [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c)
    (simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y)
    (R S L M K : ℕ) (la : K ≤ L) (lb : K ≤ M ∨ leaves s b ⊆ t)
    (row : ∀ d : ℕ, d * (R - 2*d) ≤ L)
    (col : ∀ d : ℕ, d * (S - 2*d + if d = 1 then 1 else 0) ≤ M)
    (pay : K + 2*(Fintype.card C + 1) ≤ R + S) :
    s.card * K + (t.filter (fun x => (fiber t b x).card = 1)).card ≤ Fintype.card A * L + Fintype.card B * M := by

  have key (x : W) (hx : x ∈ t) :
      K ≤ (R - 2*(fiber t a x).card) + (S - 2*(fiber t b x).card) := by
    let X := fiber t a x
    let Y := fiber t b x
    have hu : (X ∪ Y).card ≤ Fintype.card C :=
      (card_le_card_of_injOn c (fun _ _ => mem_univ _) (extendDecode subt one h f (subt hx))).trans
        (card_le_univ _)
    have sub : X ∩ Y ⊆ {x} := by
      intro y hy
      obtain ⟨u,v⟩ := mem_inter.mp hy
      exact mem_singleton.mpr (simple y (subt (mem_filter.mp u).1) x
        (subt hx) (mem_filter.mp u).2 (mem_filter.mp v).2)
    have hi := card_le_card sub
    rw [card_singleton] at hi
    have e := card_union_add_card_inter X Y

    change K ≤ (R - 2*X.card) + (S - 2*Y.card)
    omega
  have cost := sum_le_sum (s := t) key
  rw [sum_const, sum_add_distrib] at cost
  have total : t.card * K + (t.filter (fun x => (fiber t b x).card = 1)).card ≤
      (t.image a).card * L + (t.image b).card * M := by
    have pc := pricesExtra t b S M col
    rw [sum_add_distrib, ← sum_filter, sum_const] at pc
    simp at pc
    simp at cost
    exact (Nat.add_le_add_right cost _).trans (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add (prices t a R L row) pc)
  have ua := Nat.mul_le_mul_right L (unused s a t subt)
  have ub := Nat.mul_le_mul_right M (unused s b t subt)
  rw [Nat.add_mul] at ua ub
  have sub : s ⊆ (leaves s a \ t) ∪ (leaves s b \ t) ∪ t := by
    intro i hi
    have aux : i ∈ core s a b → i ∈ t := fun hi' => keep hi'
    simp only [leaves, core, mem_union, mem_sdiff, mem_filter] at aux ⊢
    grind
  have cnt := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (Nat.le_refl t.card)))
  have cnt' := Nat.mul_le_mul_right K cnt
  rw [Nat.add_mul, Nat.add_mul] at cnt'
  have pa := Nat.mul_le_mul_left (leaves s a \ t).card la
  have pb : (leaves s b \ t).card * K ≤ (leaves s b \ t).card * M := by
    rcases lb with le|incl
    · exact Nat.mul_le_mul_left _ le
    · simp [sdiff_eq_empty_iff_subset.mpr incl]
  omega

/-- Unrestricted four-color bound, including arbitrary cell multiplicities. -/
theorem long_side [Fintype A] [Fintype B] {ink : W → Fin 4}
    (h : Separates s a b ink) (f : Faithful s a b ink)
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B) :
    3*Fintype.card A < 2*Fintype.card B → 2*s.card < 3*Fintype.card A + 2*Fintype.card B := by
  intro wide
  by_cases simple : ∀ x ∈ s, ∀ y ∈ s, a x = a y → b x = b y → x = y
  · have row (d : ℕ) : d * (11 - 2*d) ≤ 15 := by
      by_cases e : 6 ≤ d
      · rw [Nat.sub_eq_zero_of_le (by omega : 11 ≤ 2*d), Nat.mul_zero]; omega
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have col (d : ℕ) : d * (9 - 2*d + if d = 1 then 1 else 0) ≤ 10 := by
      by_cases e : 5 ≤ d
      · rw [Nat.sub_eq_zero_of_le (by omega : 9 ≤ 2*d), ite_eq_right (by omega : d ≠ 1), Nat.add_zero, Nat.mul_zero]; omega
      have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases has : (leaves s b).Nonempty
    · obtain ⟨x,hx⟩ := has
      have xs := (mem_filter.mp hx).1
      let t := insert x (core s a b)
      have sub : t ⊆ s := insert_subset xs (filter_subset _ _)
      have one : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i ∈ core s a b ∨ j ∈ core s a b := by
        simp only [t, mem_insert]
        grind
      have cap := rectangular sub (subset_insert _ _) one h f simple 11 9 15 10 10
        (by decide) (.inl (by decide)) row col (by simp)
      have leaf : fiber t b x = {x} := by
        ext y
        simp only [fiber, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hy,e⟩
          by_contra ne
          exact (mem_filter.mp hx).2 ⟨y,sub hy,(Ne.symm ne),e.symm⟩
        · rintro rfl
          exact ⟨mem_insert_self _ _,rfl⟩
      have pos : 0 < (t.filter (fun i => (fiber t b i).card = 1)).card :=
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_insert_self _ _,by rw [leaf,card_singleton]⟩⟩
      omega
    · have col' (d : ℕ) : d * (8 - 2*d + if d = 1 then 1 else 0) ≤ 8 := by
        by_cases e : 4 ≤ d
        · rw [Nat.sub_eq_zero_of_le (by omega : 8 ≤ 2*d), ite_eq_right (by omega : d ≠ 1),
            Nat.add_zero, Nat.mul_zero]; omega
        have cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
        rcases cases with rfl|rfl|rfl|rfl <;> decide
      have incl : leaves s b ⊆ core s a b := fun i hi => False.elim (has ⟨i,hi⟩)
      have cap := rectangular (t := core s a b) (filter_subset _ _) (fun _ hi => hi)
        (fun _ hi _ _ _ => .inl hi) h f simple 11 8 15 8 9
        (by decide) (.inr incl) row col' (by simp)
      omega
  push Not at simple
  obtain ⟨i,hi,j,hj,u,v,w⟩ := simple
  have := doubled_cell h f ha hb hi hj w u v
  omega

#print axioms rectangular
#print axioms long_side

end Trifference.ThreeBlock
