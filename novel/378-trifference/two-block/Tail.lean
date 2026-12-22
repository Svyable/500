import Density
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option

namespace Trifference.ThreeBlock.Tail
open Finset
open scoped Classical
variable {W A B C : Type} {s : Finset W} {a : W → A} {b : W → B} {c : W → C}

/-- Arbitrary finite labels with an injective map to the full product. -/
def spectrum (A B C : Type) : Set ℕ :=
  {n | ∃ (W : Type) (s : Finset W) (a : W → A) (b : W → B) (c : W → C),
    s.card = n ∧ Separates s a b c ∧ Faithful s a b c}

private theorem leaf [Fintype A] [Fintype C] (h : Separates s a b c)
    (f : Faithful s a b c) (big : Fintype.card A * Fintype.card C < s.card) :
    ∃ x ∈ s, ¬ Shared s b x := by
  by_contra! bad
  have sep : Separates s a c b := fun x hx y hy z hz i j k =>
    (h x hx y hy z hz i j k).imp_right Or.symm
  have faith : Faithful s a c b := fun x hx y hy i j k => f x hx y hy i k j
  have inj : Set.InjOn (fun x => (a x,c x)) ↑s := by
    intro x hx y hy e
    by_contra ne
    exact private_of_collision sep faith hx hy ne (Prod.mk.inj e).1 (Prod.mk.inj e).2 (bad x hx)
  have t := card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_prod] at t
  omega

private theorem clone {x : W} (hx : x ∈ s) (priv : ¬ Shared s b x)
    (h : Separates s a b c) (f : Faithful s a b c) :
    s.card + 1 ∈ spectrum A (Option B) C := by
  classical
  let t := insert (none : Option W) (s.image some)
  let p := fun y : Option W => y.getD x
  let g := fun y : Option W => y.map b
  have mem (y) (hy : y ∈ t) : p y ∈ s := by
    cases y with
    | none => exact hx
    | some y => simpa [t,p] using hy
  have collision {y z} (hy : y ∈ t) (hz : z ∈ t) (ne : y ≠ z)
      (eq : p y = p z) : g y ≠ g z ∧
      ∀ w ∈ t, y ≠ w → z ≠ w → g y ≠ g w ∧ g z ≠ g w := by
    have aux (w : W) (hw : some w ∈ t) (nw : x ≠ w) : b x ≠ b w :=
      fun e => priv ⟨w,mem _ hw,nw,e⟩
    cases y <;> cases z <;> simp only [p,Option.getD_some,Option.getD_none] at eq
    · exact (ne rfl).elim
    · subst_vars
      constructor
      · simp [g]
      rintro (_|w) hw i j
      · exact (i rfl).elim
      exact ⟨by simp [g],fun e => aux w hw (mt (congrArg some) j) (Option.some.inj e)⟩
    · subst_vars
      constructor
      · simp [g]
      rintro (_|w) hw i j
      · exact (j rfl).elim
      exact ⟨fun e => aux w hw (mt (congrArg some) i) (Option.some.inj e),by simp [g]⟩
    · exact (ne (congrArg some eq)).elim
  have lift {y z} (e : g y = g z) : b (p y) = b (p z) := by
    cases y <;> cases z <;> simp only [g,p,Option.map_none,Option.map_some,
      Option.getD_some,Option.some.injEq,reduceCtorEq] at e ⊢
    exact e
  refine ⟨Option W,t,a ∘ p,g,c ∘ p,?_,?_,?_⟩
  · unfold t
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ (show Function.Injective (@some W) from fun _ _ => Option.some.inj)]
  · intro y hy z hz w hw i j k
    by_cases e : p y = p z
    · have d := collision hy hz i e
      exact .inr (.inl ⟨d.1,d.2 w hw j k⟩)
    by_cases l : p y = p w
    · have d := collision hy hw j l
      have r := d.2 z hz i k.symm
      exact .inr (.inl ⟨r.1,d.1,r.2.symm⟩)
    by_cases m : p z = p w
    · have d := collision hz hw k m
      have r := d.2 y hy i.symm j.symm
      exact .inr (.inl ⟨r.1.symm,r.2.symm,d.1⟩)
    rcases h _ (mem y hy) _ (mem z hz) _ (mem w hw) e l m with r|r|r
    · exact .inl r
    · exact .inr (.inl ⟨mt lift r.1,mt lift r.2.1,mt lift r.2.2⟩)
    · exact .inr (.inr r)
  · intro y hy z hz i j k
    by_contra ne
    exact (collision hy hz ne (f _ (mem y hy) _ (mem z hz) i (lift j) k)).1 j

private theorem trim [Nonempty B] {b : W → Option B} {x : W} (hx : x ∈ s)
    (priv : ¬ Shared s b x) (h : Separates s a b c) (f : Faithful s a b c) :
    s.card - 1 ∈ spectrum A B C := by
  classical
  let e := Equiv.swap none (b x)
  let g := fun y => (e (b y)).getD (Classical.arbitrary B)
  have back (y) (hy : y ∈ s.erase x) : some (g y) = e (b y) := by
    have n : e (b y) ≠ none := by
      intro eq
      have ex : e (b x) = none := Equiv.swap_apply_right _ _
      exact priv ⟨y,(mem_erase.mp hy).2,Ne.symm (mem_erase.mp hy).1,e.injective (ex.trans eq.symm)⟩
    unfold g
    cases r : e (b y) with
    | none => exact (n r).elim
    | some => rfl
  have lift {y z} (hy : y ∈ s.erase x) (hz : z ∈ s.erase x) (eq : g y = g z) :
      b y = b z := by
    apply e.injective
    rw [← back y hy, ← back z hz,eq]
  refine ⟨W,s.erase x,a,g,c,card_erase_of_mem hx,?_,?_⟩
  · intro y hy z hz w hw i j k
    rcases h y (mem_erase.mp hy).2 z (mem_erase.mp hz).2 w (mem_erase.mp hw).2 i j k with r|r|r
    · exact .inl r
    · exact .inr (.inl ⟨mt (lift hy hz) r.1,mt (lift hy hw) r.2.1,mt (lift hz hw) r.2.2⟩)
    · exact .inr (.inr r)
  · exact fun y hy z hz i j k =>
      f y (mem_erase.mp hy).2 z (mem_erase.mp hz).2 i (lift hy hz j) k

variable [Fintype A] [Fintype C]

/-- Exact translation of all sufficiently large feasible sizes in both directions. -/
theorem shift (n : ℕ) (hn : Fintype.card A * Fintype.card C < n) [Nonempty B] :
    n+1 ∈ spectrum A (Option B) C ↔ n ∈ spectrum A B C := by
  constructor
  · rintro ⟨W,s,a,b,c,eq,h,f⟩
    obtain ⟨x,hx,hp⟩ := leaf h f (by omega)
    simpa only [eq,Nat.add_sub_cancel] using trim hx hp h f
  · rintro ⟨W,s,a,b,c,eq,h,f⟩
    obtain ⟨x,hx,hp⟩ := leaf h f (by omega)
    rw [← eq]
    exact clone hx hp h f

#print axioms shift

variable [Fintype B] [Nonempty A] [Nonempty C]

theorem attained (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    [Nonempty A] [Nonempty C] :
    ∃ n, IsGreatest (spectrum A B C) n ∧ Fintype.card B ≤ n := by
  classical
  let t := (range (Fintype.card (A × B × C) + 1)).filter (· ∈ spectrum A B C)
  have mem (n : ℕ) : n ∈ t ↔ n ∈ spectrum A B C := by
    refine ⟨fun h => (mem_filter.mp h).2, fun hn => mem_filter.mpr ⟨?_,hn⟩⟩
    obtain ⟨W,s,a,b,c,rfl,_,f⟩ := hn
    have inj : Set.InjOn (fun x => (a x,b x,c x)) ↑s := by
      intro x hx y hy e
      obtain ⟨r,m⟩ := Prod.mk.inj e
      exact f x hx y hy r (Prod.mk.inj m).1 (Prod.mk.inj m).2
    have bound := card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj
    rw [card_univ] at bound
    exact mem_range.mpr (by omega)
  have hb : Fintype.card B ∈ t := (mem _).mpr
    ⟨B,univ,fun _ => Classical.arbitrary A,id,fun _ => Classical.arbitrary C,card_univ,
      fun _ _ _ _ _ _ i j k => .inr (.inl ⟨i,j,k⟩),fun _ _ _ _ _ j _ => j⟩
  obtain ⟨n,hn,best⟩ := exists_max_image t id ⟨_,hb⟩
  exact ⟨n,⟨(mem _).mp hn,fun y hy => best y ((mem _).mpr hy)⟩,best _ hb⟩

/-- An unbounded dimension reduces exactly to a finite initial segment. -/
theorem maximum_step (wide : Fintype.card A * Fintype.card C < Fintype.card B) :
    ∃ n, IsGreatest (spectrum A B C) n ∧ IsGreatest (spectrum A (Option B) C) (n+1) := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨n,g,lo⟩ := attained A B C
  refine ⟨n,g,(shift n (by omega)).mpr g.1,?_⟩
  intro m hm
  by_contra bad
  have h' : m-1+1 ∈ spectrum A (Option B) C := by
    rw [show m-1+1 = m by omega]
    exact hm
  have := g.2 ((shift (m-1) (by omega)).mp h')
  omega

#print axioms maximum_step
end Trifference.ThreeBlock.Tail
