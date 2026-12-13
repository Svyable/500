import Select

/-! A family of actual triples closed under replacement at all three positions. -/
namespace ProofAtlas500.Trifference.Network
open Finset
variable {n : ℕ}

abbrev Family (n : ℕ) := Finset (Finset (Word n))
abbrev Block (n : ℕ) := Finset (Fin n)

def Joins (F : Family n) (x y : Word n) : Prop :=
  x ≠ y ∧ ∃ B ∈ F, x ∈ B ∧ y ∈ B

def Realizes (F : Family n) (x y z : Word n) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ B ∈ F, x ∈ B ∧ y ∈ B ∧ z ∈ B

open scoped Classical
noncomputable def partners (C : Finset (Word n)) (F : Family n) (x : Word n) :=
  C.filter (Joins F x)

noncomputable def labels (C : Finset (Word n)) (F : Family n) (x y : Word n) :=
  (C.filter (Realizes F x y)).image (rain x y)

noncomputable def fiber (C : Finset (Word n)) (F : Family n) (x y : Word n) (T : Block n) :=
  C.filter fun z => Realizes F x y z ∧ rain x y z = T

def Valid (C : Finset (Word n)) (S : Block n) (B : Finset (Word n)) : Prop :=
  B ⊆ C ∧ B.card = 3 ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → x ≠ z → y ≠ z →
    rain x y z ⊆ S ∧ scale n ≤ (extra S x y z).card

def Closed (C : Finset (Word n)) (S : Block n) (F : Family n) : Prop :=
  F.Nonempty ∧ (∀ B ∈ F, Valid C S B) ∧
  (∀ B ∈ F, ∀ x ∈ B, 2^(n/8) < (partners C F x).card) ∧
  (∀ x y, Joins F x y → 2^(n/900) < (labels C F x y).card) ∧
  ∀ x y z, Realizes F x y z → 2^(n/25) < (fiber C F x y (rain x y z)).card

structure Lists (n : ℕ) where
  Y : Word n → Finset (Word n)
  U : Word n → Word n → Finset (Block n)
  Z : Word n → Word n → Block n → Finset (Word n)
  smallY : ∀ x, (Y x).card ≤ 2^(n/8)
  smallU : ∀ x y, (U x y).card ≤ 2^(n/900)
  smallZ : ∀ x y T, (Z x y T).card ≤ 2^(n/25)

def Clear (L : Lists n) (B : Finset (Word n)) : Prop :=
  (∀ x ∈ B, ∀ y ∈ B, x ≠ y → y ∉ L.Y x) ∧
  ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x ≠ y → x ≠ z → y ≠ z →
    rain x y z ∉ L.U x y ∧ z ∉ L.Z x y (rain x y z)

def Robust (F : Family n) : Prop := ∀ L : Lists n, ∃ B ∈ F, Clear L B

private theorem other {B : Finset (Word n)} (hc : B.card = 3)
    {x y : Word n} (_hx : x ∈ B) (_hy : y ∈ B) :
    ∃ z ∈ B, x ≠ z ∧ y ≠ z := by
  obtain ⟨z,hz,h⟩ := exists_mem_notMem_of_card_lt_card
    ((card_le_two (a := x) (b := y)).trans_lt (show 2 < B.card by omega))
  exact ⟨z,hz,fun e => h (mem_insert.mpr (.inl e.symm)),
    fun e => h (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))⟩

/-- A minimal family resisting arbitrary local lists is closed. Restricting
to triples that avoid one incidence frees its entire list budget. -/
theorem minimal {C : Finset (Word n)} {S : Block n} {F : Family n}
    (hv : ∀ B ∈ F, Valid C S B) (hr : Robust F) :
    ∃ G : Family n, Closed C S G := by
  let D := F.powerset.filter Robust
  obtain ⟨G,hG,hm⟩ := exists_min_image D Finset.card
    ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hr⟩⟩
  obtain ⟨hs,hg⟩ := mem_filter.mp hG
  have val (B) (h : B ∈ G) := hv B (mem_powerset.mp hs h)
  have cut (P : Finset (Word n) → Prop) [DecidablePred P] {B} (h : B ∈ G) (hp : P B) :
      ¬Robust (G.filter fun A => ¬P A) := by
    intro hr'
    have sub : (G.filter fun A => ¬P A) ⊆ G := filter_subset ..
    have lt := card_lt_card (show (G.filter fun A => ¬P A) ⊂ G from
      ⟨sub,fun e => (mem_filter.mp (e h)).2 hp⟩)
    exact lt.not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr (sub.trans (mem_powerset.mp hs)),hr'⟩))
  have empty : Lists n := ⟨fun _ => ∅,fun _ _ => ∅,fun _ _ _ => ∅,
    by simp,by simp,by simp⟩
  obtain ⟨B,hB,_⟩ := hg empty
  refine ⟨G,⟨B,hB⟩,val,?_,?_,?_⟩
  · intro B hB x hx
    by_contra! h
    apply cut (fun A => x ∈ A) hB hx
    intro L
    let M : Lists n := { L with
      Y := fun a => if a = x then partners C G x else L.Y a
      smallY := fun a => by split; exact h; exact L.smallY a }
    obtain ⟨A,ha,hc⟩ := hg M
    have nx : x ∉ A := by
      intro he
      obtain ⟨y,hy,ne,_⟩ := other (val A ha).2.1 he he
      have hy' : y ∈ partners C G x :=
        mem_filter.mpr ⟨(val A ha).1 hy,ne,A,ha,he,hy⟩
      exact hc.1 x he y hy ne (by simpa [M] using hy')
    refine ⟨A,mem_filter.mpr ⟨ha,nx⟩,?_,hc.2⟩
    intro a ha' b hb ne
    simpa [M,show a ≠ x from fun e => nx (e ▸ ha')] using hc.1 a ha' b hb ne
  · rintro x y ⟨ne,B,hB,hx,hy⟩
    by_contra! h
    apply cut (fun A => x ∈ A ∧ y ∈ A) hB ⟨hx,hy⟩
    intro L
    let M : Lists n := { L with
      U := fun a b => if a = x ∧ b = y then labels C G x y else L.U a b
      smallU := fun a b => by split; exact h; exact L.smallU a b }
    obtain ⟨A,ha,hc⟩ := hg M
    have no : ¬(x ∈ A ∧ y ∈ A) := by
      rintro ⟨u,v⟩
      obtain ⟨z,hz,g,j⟩ := other (val A ha).2.1 u v
      have hl : rain x y z ∈ labels C G x y := mem_image.mpr
        ⟨z,mem_filter.mpr ⟨(val A ha).1 hz,ne,g,j,A,ha,u,v,hz⟩,rfl⟩
      exact (hc.2 x u y v z hz ne g j).1 (by simpa [M] using hl)
    refine ⟨A,mem_filter.mpr ⟨ha,no⟩,hc.1,?_⟩
    intro a u b v z w ab az bz
    have e : ¬(a = x ∧ b = y) := fun g => no ⟨g.1 ▸ u,g.2 ▸ v⟩
    simpa only [M,ite_eq_right e] using hc.2 a u b v z w ab az bz
  · rintro x y z ⟨ab,az,bz,B,hB,hx,hy,hz⟩
    by_contra! h
    let T := rain x y z
    let P := fun A : Finset (Word n) => x ∈ A ∧ y ∈ A ∧
      ∃ w ∈ A, x ≠ w ∧ y ≠ w ∧ rain x y w = T
    apply cut P hB ⟨hx,hy,z,hz,az,bz,rfl⟩
    intro L
    let M : Lists n := { L with
      Z := fun a b U => if a = x ∧ b = y ∧ U = T then fiber C G x y T else L.Z a b U
      smallZ := fun a b U => by split; exact h; exact L.smallZ a b U }
    obtain ⟨A,ha,hc⟩ := hg M
    have no : ¬P A := by
      rintro ⟨u,v,w,hw,xw,yw,e⟩
      have hf : w ∈ fiber C G x y T :=
        mem_filter.mpr ⟨(val A ha).1 hw,⟨ab,xw,yw,A,ha,u,v,hw⟩,e⟩
      exact (hc.2 x u y v w hw ab xw yw).2 (by simpa [M,e] using hf)
    refine ⟨A,mem_filter.mpr ⟨ha,no⟩,hc.1,?_⟩
    intro a u b v w hw ij ik jk
    have e : ¬(a = x ∧ b = y ∧ rain a b w = T) := by
      rintro ⟨rfl,rfl,k⟩
      exact no ⟨u,v,w,hw,ik,jk,k⟩
    simpa only [M,ite_eq_right e] using hc.2 a u b v w hw ij ik jk

#print axioms minimal
end ProofAtlas500.Trifference.Network
