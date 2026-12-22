import Binary
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
open Finset Trifference.Binary
namespace Trifference.Ternary
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
abbrev Cell := Fin 3 × Fin 3
abbrev R (a b c : Cell) :=
  (a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1) ∨
  (a.2 ≠ b.2 ∧ a.2 ≠ c.2 ∧ b.2 ≠ c.2)

private abbrev Fits (a b c d : Cell) := R a b d ∧ R a c d ∧ R b c d
private abbrev Both (a b c d x : Cell) := R a b x ∧ R c d x

set_option synthInstance.maxSize 5000
local instance cellAll (p : Cell → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ i j : Fin 3, p (i,j))
    ⟨fun h x => h x.1 x.2,fun h i j => h (i,j)⟩

private theorem triple :
    ∀ a b c : Cell, R a b c → ∀ d : Cell, Fits a b c d →
    ∀ e : Cell, Fits a b c e → d = e := by decide +kernel

private theorem colors :
    ∀ a b : Cell, a ≠ b → ∀ c : Cell, R a b c →
    ∀ d : Cell, R a b d → R c d a → R c d b →
    ∀ x : Cell, Both a b c d x → ∀ y : Cell, Both a b c d y →
    ∀ z : Cell, Both a b c d z → x = y ∨ x = z ∨ y = z := by decide +kernel

def Valid {k q : ℕ} (f : Fin k → Cell) (g : Fin k → Fin q) :=
  ∀ i j l, Apart i j l → g i = g j → R (f i) (f j) (f l)

private theorem extra {k : ℕ} (hk : 7 ≤ k) (a b c d e f : Fin k) :
    ∃ x, a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ d ≠ x ∧ e ≠ x ∧ f ≠ x := by
  let s : Finset (Fin k) := {a,b,c,d,e,f}
  have small : s.card ≤ 6 := by
    unfold s
    exact (card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))))))
  by_contra h
  have sub : univ ⊆ s := by
    intro x _
    by_contra bad
    simp [s] at bad
    exact h ⟨x,by grind⟩
  have := card_le_card sub
  simp at this
  omega

/-- Drop at most two words to make the last coordinate injective. -/
theorem repair {k q : ℕ} (hk : 7 ≤ k) {f : Fin k → Cell} {g : Fin k → Fin q}
    (h : Valid f g) :
    ∃ a b : Fin k, ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → g x = g y → x = y := by
  classical
  by_cases three : ∃ a b c, Apart a b c ∧ g a = g b ∧ g a = g c
  · obtain ⟨a,b,c,abc,ab,ac⟩ := three
    have u := triple _ _ _ (h a b c abc ab)
    unfold Apart at abc
    have fit (i) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) : Fits (f a) (f b) (f c) (f i) :=
      ⟨h a b i (by unfold Apart; grind) ab, h a c i (by unfold Apart; grind) ac,
        h b c i (by unfold Apart; grind) (ab.symm.trans ac)⟩
    have only (i) (ia : i ≠ a) (ib : i ≠ b) (e : g i = g c) : i = c := by
      by_contra ic
      obtain ⟨z,az,bz,cz,iz,_⟩ := extra hk a b c i i i
      have eq := u _ (fit i ia ib ic) _ (fit z az.symm bz.symm cz.symm)
      have r := h i c z ⟨ic,iz,cz⟩ e
      rw [eq] at r
      simp [R] at r
    refine ⟨a,b,?_⟩
    intro x y xa xb ya yb e
    by_cases t : g x = g c
    · exact (only x xa xb t).trans (only y ya yb (e.symm.trans t)).symm
    by_contra ne
    have xc : x ≠ c := by grind
    have yc : y ≠ c := by grind
    have eq := u _ (fit x xa xb xc) _ (fit y ya yb yc)
    have r := h x y c ⟨ne,xc,yc⟩ e
    rw [eq] at r
    simp [R] at r
  have uniq (a b : Fin k) (ne : a ≠ b) (eq : g a = g b) (i) (ia : i ≠ a)
      (e : g i = g b) : i = b := by
    by_contra ib
    exact three ⟨a,b,i,⟨ne,ia.symm,Ne.symm ib⟩,eq,eq.trans e.symm⟩
  by_cases pair : ∃ a b, a ≠ b ∧ g a = g b
  swap
  · exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,fun x y _ _ _ _ e => by
      by_contra ne; exact pair ⟨x,y,ne,e⟩⟩
  obtain ⟨a,b,ab,e⟩ := pair
  by_cases second : ∃ c d, c ≠ a ∧ d ≠ a ∧ c ≠ d ∧ g c = g d
  swap
  · exact ⟨a,a,fun x y xa _ ya _ eq => by
      by_contra ne; exact second ⟨x,y,xa,ya,ne,eq⟩⟩
  obtain ⟨c,d,ca,da,cd,t⟩ := second
  have cb : c ≠ b := by
    intro eq
    subst c
    exact cd (uniq a b ab e d da t.symm).symm
  have db : d ≠ b := by
    intro eq
    subst d
    exact cb (uniq a b ab e c ca t)
  refine ⟨a,c,?_⟩
  intro x y xa xc ya yc eq
  by_contra xy
  have xb : x ≠ b := fun u => xy ((uniq a b ab e x xa (congrArg g u)).trans
    (uniq a b ab e y ya (eq.symm.trans (congrArg g u))).symm)
  have yb : y ≠ b := fun u => xy ((uniq a b ab e x xa (eq.trans (congrArg g u))).trans u.symm)
  have xd : x ≠ d := fun u => xy (u.trans (uniq c d cd t y yc (eq.symm.trans (congrArg g u))).symm)
  have yd : y ≠ d := fun u => xy ((uniq c d cd t x xc (eq.trans (congrArg g u))).trans u.symm)
  obtain ⟨z,az,bz,cz,dz,xz,yz⟩ := extra hk a b c d x y
  have ac := h a b c ⟨ab,ca.symm,cb.symm⟩ e
  have ne : f a ≠ f b := by
    intro he
    rw [he] at ac
    simp [R] at ac
  have hit := colors _ _ ne _ ac _ (h a b d ⟨ab,da.symm,db.symm⟩ e)
    (h c d a ⟨cd,ca,da⟩ t) (h c d b ⟨cd,cb,db⟩ t)
    _ ⟨h a b x ⟨ab,xa.symm,xb.symm⟩ e,h c d x ⟨cd,xc.symm,xd.symm⟩ t⟩
    _ ⟨h a b y ⟨ab,ya.symm,yb.symm⟩ e,h c d y ⟨cd,yc.symm,yd.symm⟩ t⟩
    _ ⟨h a b z ⟨ab,az,bz⟩ e,h c d z ⟨cd,cz,dz⟩ t⟩
  have r := h x y z ⟨xy,xz,yz⟩ eq
  unfold R at r
  grind

/-- Standard trifference, with coordinates bundled into a cell and a layer. -/
def Code {k q : ℕ} (f : Fin k → Cell) (g : Fin k → Fin q) :=
  (∀ i j, f i = f j → g i = g j → i = j) ∧
  ∀ i j l, Apart i j l → R (f i) (f j) (f l) ∨ Apart (g i) (g j) (g l)

theorem valid_iff {k q : ℕ} (hk : 3 ≤ k) (f : Fin k → Cell) (g : Fin k → Fin q) :
    Valid f g ↔ Code f g := by
  constructor
  · intro h
    constructor
    · intro i j e d
      by_contra ne
      have other : ∃ l : Fin k, i ≠ l ∧ j ≠ l := by
        by_cases t : i.val ≠ 0 ∧ j.val ≠ 0
        · exact ⟨⟨0,by omega⟩,by simp [Fin.ext_iff]; omega⟩
        by_cases u : i.val ≠ 1 ∧ j.val ≠ 1
        · exact ⟨⟨1,by omega⟩,by simp [Fin.ext_iff]; omega⟩
        exact ⟨⟨2,by omega⟩,by simp [Fin.ext_iff]; omega⟩
      obtain ⟨l,u,v⟩ := other
      have r := h i j l ⟨ne,u,v⟩ d
      rw [e] at r
      simp [R] at r
    · intro i j l a
      have u := h i j l a
      have v := h i l j ⟨a.2.1,a.1,a.2.2.symm⟩
      have w := h j l i ⟨a.2.2,a.1.symm,a.2.1.symm⟩
      unfold Apart R at *
      grind
  · intro h i j l a e
    exact (h.2 i j l a).resolve_right (fun t => t.1 e)


/-- Delete two exceptional indices. The remaining words give exactly one
representative of each layer. All separation tests involve an exception. -/
def Shape {q : ℕ} (f : Fin (q+2) → Cell) (g : Fin (q+2) → Fin q) :=
  ∃ a b : Fin (q+2), a ≠ b ∧
    Function.Bijective (fun i : ↥((univ.erase a).erase b) => g i.val) ∧
    ∀ i j l, (i = a ∨ i = b) → Apart i j l → g i = g j → R (f i) (f j) (f l)

theorem classify {q : ℕ} (hq : 5 ≤ q) (f : Fin (q+2) → Cell) (g : Fin (q+2) → Fin q) :
    Code f g ↔ Shape f g := by
  rw [← valid_iff (by omega)]
  constructor
  · intro h
    obtain ⟨a,b,t⟩ := repair (by omega) h
    let s := (univ.erase a).erase b
    have hi : Function.Injective (fun i : ↥s => g i.val) := by
      intro i j e
      have u := mem_erase.mp i.property
      have v := mem_erase.mp j.property
      exact Subtype.ext (t _ _ (mem_erase.mp u.2).1 u.1 (mem_erase.mp v.2).1 v.1 e)
    have le := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_coe,Fintype.card_fin] at le
    have ab : a ≠ b := by
      intro eq
      subst b
      simp [s] at le
      <;> omega
    refine ⟨a,b,ab,?_,fun i j l _ => h i j l⟩
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨hi,?_⟩
    rw [Fintype.card_coe,Fintype.card_fin,card_erase_of_mem (by simp [Ne.symm ab])]
    simp
    <;> omega
  · rintro ⟨a,b,_,bij,test⟩ i j l u e
    by_cases d : i = a ∨ i = b
    · exact test i j l d u e
    by_cases v : j = a ∨ j = b
    · have r := test j i l v ⟨u.1.symm,u.2.2,u.2.1⟩ e.symm
      unfold R at *
      grind
    have ne : i = j := congrArg Subtype.val
      (@bij.1 ⟨i,by simp; grind⟩ ⟨j,by simp; grind⟩ e)
    exact False.elim (u.1 ne)

#print axioms classify

/-- All singleton layers outside a triple have exactly the same cell. -/
theorem forced {k q : ℕ} (hk : 3 ≤ k) {f : Fin k → Cell} {g : Fin k → Fin q}
    (h : Code f g) {a b c : Fin k} (u : Apart a b c) (ab : g a = g b) (ac : g a = g c)
    {x y : Fin k} (hx : g x ≠ g a) (hy : g y ≠ g a) : f x = f y := by
  have v := (valid_iff hk f g).mpr h
  have fit (i) (e : g i ≠ g a) : Fits (f a) (f b) (f c) (f i) := by
    unfold Apart at u
    exact ⟨v a b i (by unfold Apart; grind) ab,v a c i (by unfold Apart; grind) ac,
      v b c i (by unfold Apart; grind) (ab.symm.trans ac)⟩
  exact triple _ _ _ (v a b c u ab) _ (fit x hx) _ (fit y hy)

/-- Outside two doubled layers, at most two distinct cells occur. -/
theorem palette {k q : ℕ} (hk : 3 ≤ k) {f : Fin k → Cell} {g : Fin k → Fin q}
    (h : Code f g) {a b c d : Fin k} (ab : a ≠ b) (cd : c ≠ d)
    (e : g a = g b) (t : g c = g d) (diff : g a ≠ g c)
    {x y z : Fin k} (hx : g x ≠ g a ∧ g x ≠ g c)
    (hy : g y ≠ g a ∧ g y ≠ g c) (hz : g z ≠ g a ∧ g z ≠ g c) :
    f x = f y ∨ f x = f z ∨ f y = f z := by
  have v := (valid_iff hk f g).mpr h
  have ok (i) (u : g i ≠ g a ∧ g i ≠ g c) : Both (f a) (f b) (f c) (f d) (f i) :=
    ⟨v a b i (by unfold Apart; grind) e,v c d i (by unfold Apart; grind) t⟩
  have ne : f a ≠ f b := fun w => ab (h.1 _ _ w e)
  exact colors _ _ ne _ (v a b c (by unfold Apart; grind) e)
    _ (v a b d (by unfold Apart; grind) e) (v c d a (by unfold Apart; grind) t)
    (v c d b (by unfold Apart; grind) t) _ (ok x hx) _ (ok y hy) _ (ok z hz)

#print axioms forced
#print axioms palette

/-- A six-word code missing the fourth layer. This rules out extending
the base bijection to q = 4. -/
theorem sharp :
    ∃ (f : Fin 6 → Cell) (g : Fin 6 → Fin 4), Code f g ∧ ¬ Shape f g := by
  let f : Fin 6 → Cell := fun i =>
    if i = 0 then (0,0) else if i = 1 then (1,1) else if i = 2 then (0,2)
    else if i = 3 then (2,1) else if i = 4 then (1,2) else (2,0)
  let g : Fin 6 → Fin 4 := fun i => if i.val < 2 then 0 else if i.val < 4 then 1 else 2
  refine ⟨f,g,?_,?_⟩
  · apply (valid_iff (by decide) _ _).mp
    unfold Valid Apart f g
    decide +kernel
  · rintro ⟨a,b,_,bij,_⟩
    obtain ⟨x,h⟩ := bij.2 3
    have miss : ∀ i, g i ≠ 3 := by unfold g; decide +kernel
    exact miss x.val h

#print axioms sharp
end Trifference.Ternary
