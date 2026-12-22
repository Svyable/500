module
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

@[expose] public section


/-! # The two-block trifference obstruction -/

namespace Trifference.TwoBlock

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A chosen pair is an edge. A three-edge path here is exactly an L of occupied cells. -/
def NoCorner (s : Finset (A × B)) : Prop :=
  ∀ a a' : A, ∀ b b' : B, a ≠ a' → b ≠ b' →
    (a, b) ∈ s → (a, b') ∈ s → (a', b) ∈ s → False

private def ThinLeft (s : Finset (A × B)) (a : A) : Prop :=
  ∀ b b', (a, b) ∈ s → (a, b') ∈ s → b = b'

private def ThinRight (s : Finset (A × B)) (b : B) : Prop :=
  ∀ a a', (a, b) ∈ s → (a', b) ∈ s → a = a'

omit [Fintype A] in
private theorem thinRight_of_not_thinLeft (s : Finset (A × B)) (h : NoCorner s)
    {a : A} {b : B} (hab : (a,b) ∈ s) (ha : ¬ ThinLeft s a) :
    ThinRight s b := by
  classical
  have hw : ∃ b', b ≠ b' ∧ (a,b') ∈ s := by
    by_contra hn
    have same (u : B) (hu : (a,u) ∈ s) : b = u := by
      by_contra hne
      exact hn ⟨u, hne, hu⟩
    exact ha (fun u v hu hv => (same u hu).symm.trans (same v hv))
  obtain ⟨b', hbb', hab'⟩ := hw
  intro u v hu hv
  have same (w : A) (hw : (w,b) ∈ s) : a = w := by
    by_contra hn
    exact h a w b b' hn hbb' hab hab' hw
  exact (same u hu).symm.trans (same v hv)

/-- An L-free support has at most `|A| + |B| - 2` pairs if both alphabets have size at least two. -/
theorem card_le_of_noCorner (s : Finset (A × B)) (h : NoCorner s)
    (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    s.card ≤ Fintype.card A + Fintype.card B - 2 := by
  classical
  by_cases hl : ∀ a, ThinLeft s a
  · have hs : s.card ≤ (Finset.univ : Finset A).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' e
      change a = a' at e
      subst a'
      exact Prod.ext rfl (hl a b b' hab hab')
    simp only [Finset.card_univ] at hs
    omega
  by_cases hr : ∀ b, ThinRight s b
  · have hs : s.card ≤ (Finset.univ : Finset B).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' e
      change b = b' at e
      subst b'
      exact Prod.ext (hr b a a' hab hab') rfl
    simp only [Finset.card_univ] at hs
    omega
  obtain ⟨a₀, ha₀⟩ := not_forall.mp hl
  obtain ⟨b₀, hb₀⟩ := not_forall.mp hr
  let p : A × B → Prop := fun ab => ThinLeft s ab.1
  have hleft : (s.filter p).card ≤ Fintype.card A - 1 := by
    have hs : (s.filter p).card ≤ ((Finset.univ : Finset A).erase a₀).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro x hx
        have ht : p x := (Finset.mem_filter.mp hx).2
        have hn : x.1 ≠ a₀ := fun he => ha₀ (he ▸ ht)
        exact Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
      · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' e
        change a = a' at e
        subst a'
        obtain ⟨he, ht⟩ := Finset.mem_filter.mp hab
        exact Prod.ext rfl (ht b b' he (Finset.mem_filter.mp hab').1)
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] using hs
  have hright : (s.filter fun e => ¬ p e).card ≤ Fintype.card B - 1 := by
    have hs : (s.filter fun e => ¬ p e).card ≤ ((Finset.univ : Finset B).erase b₀).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · rintro ⟨a,b⟩ hx
        obtain ⟨he, ht⟩ := Finset.mem_filter.mp hx
        have hb := thinRight_of_not_thinLeft s h he ht
        have hn : b ≠ b₀ := fun eq => hb₀ (eq ▸ hb)
        exact Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
      · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' e
        change b = b' at e
        subst b'
        obtain ⟨he, ht⟩ := Finset.mem_filter.mp hab
        have hb := thinRight_of_not_thinLeft s h he ht
        exact Prod.ext (hb a a' he (Finset.mem_filter.mp hab').1) rfl
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] using hs
  have hc := Finset.card_filter_add_card_filter_not (s := s) p
  omega

/-- A two-block decoder labels each pair of codewords by its two component words.
Any three distinct chosen pairs must have pairwise distinct entries in at least one block
before a ternary coordinate in that block can distinguish them. -/
def DistinguishesInABlock (s : Finset (A × B)) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, ∀ g ∈ s, e ≠ f → e ≠ g → f ≠ g →
    (e.1 ≠ f.1 ∧ e.1 ≠ g.1 ∧ f.1 ≠ g.1) ∨
    (e.2 ≠ f.2 ∧ e.2 ≠ g.2 ∧ f.2 ≠ g.2)

omit [Fintype A] [Fintype B] in
theorem noCorner_of_distinguishes (s : Finset (A × B))
    (h : DistinguishesInABlock s) : NoCorner s := by
  intro a a' b b' ha hb hab hab' ha'b
  rcases h (a,b) hab (a,b') hab' (a',b) ha'b
    (fun e => hb (congrArg Prod.snd e)) (fun e => ha (congrArg Prod.fst e))
    (fun e => ha (congrArg Prod.fst e)) with hl | hr
  · exact hl.1 rfl
  · exact hr.2.1 rfl

theorem card_le_of_distinguishes (s : Finset (A × B))
    (h : DistinguishesInABlock s) (hA : 2 ≤ Fintype.card A)
    (hB : 2 ≤ Fintype.card B) :
    s.card ≤ Fintype.card A + Fintype.card B - 2 :=
  card_le_of_noCorner s (noCorner_of_distinguishes s h) hA hB

#print axioms card_le_of_noCorner
#print axioms card_le_of_distinguishes


/-- A star about one endpoint on each side, with the edge between the centers omitted. -/
noncomputable def twoStars (a₀ : A) (b₀ : B) : Finset (A × B) := by
  classical
  exact ({a₀} : Finset A) ×ˢ (Finset.univ.erase b₀) ∪
    (Finset.univ.erase a₀) ×ˢ ({b₀} : Finset B)

private theorem mem_twoStars {a a₀ : A} {b b₀ : B} :
    (a,b) ∈ twoStars a₀ b₀ ↔
      (a = a₀ ∧ b ≠ b₀) ∨ (a ≠ a₀ ∧ b = b₀) := by
  classical
  by_cases ha : a = a₀ <;> by_cases hb : b = b₀ <;> simp [twoStars, ha, hb, eq_comm]

theorem twoStars_noCorner (a₀ : A) (b₀ : B) : NoCorner (twoStars a₀ b₀) := by
  intro a a' b b' ha hb hab hab' ha'b
  rw [mem_twoStars] at hab hab' ha'b
  rcases hab with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rcases ha'b with ⟨h3,_⟩ | ⟨_,h4⟩
    · exact ha (h1.trans h3.symm)
    · exact h2 h4
  · rcases hab' with ⟨h3,_⟩ | ⟨_,h4⟩
    · exact h1 h3
    · exact hb (h2.trans h4.symm)

theorem twoStars_card (a₀ : A) (b₀ : B)
    (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    (twoStars a₀ b₀).card = Fintype.card A + Fintype.card B - 2 := by
  classical
  have hd : Disjoint
      (({a₀} : Finset A) ×ˢ (Finset.univ.erase b₀))
      ((Finset.univ.erase a₀) ×ˢ ({b₀} : Finset B)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ h₁ h₂
    have e : a = a₀ := Finset.mem_singleton.mp (Finset.mem_product.mp h₁).1
    exact (Finset.mem_erase.mp (Finset.mem_product.mp h₂).1).1 e
  rw [twoStars, Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

#print axioms twoStars_noCorner
#print axioms twoStars_card


omit [Fintype A] [Fintype B] in
/-- If concatenated codewords separate a triple at a coordinate, the corresponding block
already has three distinct component words. The argument does not require an alphabet size. -/
theorem distinguishes_of_coordinate_separation {I J Γ : Type*}
    (s : Finset (A × B)) (left : A → I → Γ) (right : B → J → Γ)
    (h : ∀ e ∈ s, ∀ f ∈ s, ∀ g ∈ s, e ≠ f → e ≠ g → f ≠ g →
      ∃ k : I ⊕ J,
        Sum.elim (left e.1) (right e.2) k ≠ Sum.elim (left f.1) (right f.2) k ∧
        Sum.elim (left e.1) (right e.2) k ≠ Sum.elim (left g.1) (right g.2) k ∧
        Sum.elim (left f.1) (right f.2) k ≠ Sum.elim (left g.1) (right g.2) k) :
    DistinguishesInABlock s := by
  intro e he f hf g hg hef heg hfg
  obtain ⟨k, h₁, h₂, h₃⟩ := h e he f hf g hg hef heg hfg
  cases k with
  | inl i =>
    exact Or.inl ⟨fun q => h₁ (congrArg (fun a => left a i) q),
      fun q => h₂ (congrArg (fun a => left a i) q),
      fun q => h₃ (congrArg (fun a => left a i) q)⟩
  | inr j =>
    exact Or.inr ⟨fun q => h₁ (congrArg (fun b => right b j) q),
      fun q => h₂ (congrArg (fun b => right b j) q),
      fun q => h₃ (congrArg (fun b => right b j) q)⟩

#print axioms distinguishes_of_coordinate_separation


omit [Fintype A] [Fintype B] in
theorem distinguishes_of_noCorner (s : Finset (A × B)) (h : NoCorner s) :
    DistinguishesInABlock s := by
  classical
  have helper (u v w : A × B) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (same : u.1 = v.1) :
      u.2 ≠ v.2 ∧ u.2 ≠ w.2 ∧ v.2 ≠ w.2 := by
    have hdiff : u.2 ≠ v.2 := fun e => huv (Prod.ext same e)
    refine ⟨hdiff, ?_, ?_⟩
    · intro e
      exact h u.1 w.1 u.2 v.2 (fun q => huw (Prod.ext q e)) hdiff hu
        (by rw [same]; exact hv) (by rw [e]; exact hw)
    · intro e
      exact h v.1 w.1 v.2 u.2 (fun q => hvw (Prod.ext q e)) (Ne.symm hdiff) hv
        (by rw [← same]; exact hu) (by rw [e]; exact hw)
  intro e he f hf g hg hef heg hfg
  by_cases u : e.1 = f.1
  · exact Or.inr (helper e f g he hf hg hef heg hfg u)
  by_cases v : e.1 = g.1
  · obtain ⟨h₁, h₂, h₃⟩ := helper e g f he hg hf heg hef (Ne.symm hfg) v
    exact Or.inr ⟨h₂, h₁, Ne.symm h₃⟩
  by_cases w : f.1 = g.1
  · obtain ⟨h₁, h₂, h₃⟩ := helper f g e hf hg he hfg (Ne.symm hef) (Ne.symm heg) w
    exact Or.inr ⟨Ne.symm h₂, Ne.symm h₃, h₁⟩
  exact Or.inl ⟨u,v,w⟩

theorem exists_sharp_support (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    ∃ s : Finset (A × B), DistinguishesInABlock s ∧
      s.card = Fintype.card A + Fintype.card B - 2 := by
  classical
  have ha : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have hb : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hb
  exact ⟨twoStars a b, distinguishes_of_noCorner _ (twoStars_noCorner a b),
    twoStars_card a b hA hB⟩

#print axioms exists_sharp_support


/-- The smallest mixed-triple obstruction really is rejected. -/
example : ¬ NoCorner ({(0,0), (0,1), (1,0)} : Finset (Fin 2 × Fin 2)) := by
  intro h
  exact h 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

example : (twoStars (0 : Fin 3) (0 : Fin 3)).card = 4 := by
  have h := twoStars_card (0 : Fin 3) (0 : Fin 3) (by decide) (by decide)
  simpa using h

end Trifference.TwoBlock

