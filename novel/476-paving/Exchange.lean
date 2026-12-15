import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Convert
import Mathlib.Data.Fintype.EquivFin

/-! A basis predicate with at most one forbidden removal per incoming
element. No condition is imposed on sets failing the predicate. -/
namespace Paving
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def Flex (G : Finset α → Prop) : Prop :=
  ∀ ⦃W : Finset α⦄, G W → ∀ ⦃x y z : α⦄, x ∈ W → y ∈ W → x ≠ y → z ∉ W →
    G (insert z (W.erase x)) ∨ G (insert z (W.erase y))

/-- Sets containing the reserved element are irrelevant at the next stage. -/
def reserve (G : Finset α → Prop) (a : α) (W : Finset α) := a ∈ W ∨ G (insert a W)

theorem Flex.reserve_at {G : Finset α → Prop} (h : Flex G) (a : α) :
    Flex (reserve G a) := by
  intro W hw x y z hx hy ne hz
  by_cases ha : a ∈ W
  · by_cases e : a = x
    · exact .inr (.inl (mem_insert_of_mem (mem_erase.mpr ⟨by grind,ha⟩)))
    exact .inl (.inl (mem_insert_of_mem (mem_erase.mpr ⟨e,ha⟩)))
  by_cases e : z = a
  · subst z; exact .inl (.inl (mem_insert_self _ _))
  have xa : x ≠ a := by grind
  have ya : y ≠ a := by grind
  have p := h (hw.resolve_left ha) (mem_insert_of_mem hx) (mem_insert_of_mem hy) ne
    (show z ∉ insert a W by simp [e,hz])
  rw [erase_insert_of_ne xa.symm, erase_insert_of_ne ya.symm, insert_comm z a,insert_comm z a] at p
  exact p.imp Or.inr Or.inr

/-- Two valid sets can trade one of any two designated elements for one
of any three on the other side. -/
theorem trade_from {G H : Finset α → Prop} (fg : Flex G) (fh : Flex H)
    {U V : Finset α} (hu : G U) (hv : H V) (dis : Disjoint U V)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y) {L : Finset α} (sub : L ⊆ V) (size : 3 ≤ L.card) :
    ∃ a ∈ ({x,y} : Finset α), ∃ b ∈ L,
      G (insert b (U.erase a)) ∧ H (insert a (V.erase b)) := by
  by_contra no
  have limited (a : α) (ha : a ∈ ({x,y} : Finset α)) (h : a ∈ U)
      (b c : α) (hb : b ∈ L) (hc : c ∈ L) (bc : b ≠ c)
      (gb : G (insert b (U.erase a))) (gc : G (insert c (U.erase a))) : False := by
    rcases fh hv (sub hb) (sub hc) bc (disjoint_left.mp dis h) with p|p
    · exact no ⟨a,ha,b,hb,gb,p⟩
    exact no ⟨a,ha,c,hc,gc,p⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (L.erase b).card by rw [card_erase_of_mem hb]; omega)
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < ((L.erase b).erase c).card by
    rw [card_erase_of_mem hc,card_erase_of_mem hb]; omega)
  obtain ⟨dc,hd'⟩ := mem_erase.mp hd
  obtain ⟨db,hd''⟩ := mem_erase.mp hd'
  obtain ⟨cb,hc'⟩ := mem_erase.mp hc
  have give (z : α) (hz : z ∈ L) := fg hu hx hy xy (disjoint_left.mp dis.symm (sub hz))
  have one := limited x (by simp) hx
  have two := limited y (by simp) hy
  have bx := give b hb
  have cx := give c hc'
  have dx := give d hd''
  have := one c b hc' hb cb
  have := one d b hd'' hb db
  have := one d c hd'' hc' dc
  have := two c b hc' hb cb
  have := two d b hd'' hb db
  have := two d c hd'' hc' dc
  tauto

theorem trade {G H : Finset α → Prop} (fg : Flex G) (fh : Flex H)
    {U V : Finset α} (hu : G U) (hv : H V) (dis : Disjoint U V)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y) (size : 3 ≤ V.card) :
    ∃ a ∈ ({x,y} : Finset α), ∃ b ∈ V,
      G (insert b (U.erase a)) ∧ H (insert a (V.erase b)) := by
  exact trade_from fg fh hu hv dis hx hy xy (Subset.refl V) size

structure Instance (S : Finset ι) (B : ι → Finset α) (G : ι → Finset α → Prop) : Prop where
  size : ∀ i ∈ S, (B i).card = S.card
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j)
  flex : ∀ i ∈ S, Flex (G i)
  good : ∀ i ∈ S, G i (B i)

/-- Rows first. A row injection into its original set of the same size
uses every element once. -/
def Solved (S : Finset ι) (B : ι → Finset α) (G : ι → Finset α → Prop) :=
  ∃ A : ι → ι → α,
    (∀ i ∈ S, ∀ j ∈ S, A i j ∈ B i) ∧
    (∀ i ∈ S, Set.InjOn (A i) S) ∧
    ∀ j ∈ S, G j (S.image fun i => A i j)

/-- Paving at rank n, expressed directly in terms of independence. -/
def SmallIndependent (M : Matroid α) (n : ℕ) :=
  ∀ X : Finset α, (↑X : Set α) ⊆ M.E → X.card < n → M.Indep ↑X

/-- Sets outside the ground play no role in a layout. This extension keeps
the exchange predicate total even if the ambient type contains other points. -/
def accepts (M : Matroid α) (W : Finset α) := (↑W : Set α) ⊆ M.E → M.IsBase ↑W

theorem paving_flex (M : Matroid α) (n : ℕ)
    (small : SmallIndependent M n) {B : Finset α} (base : M.IsBase ↑B) (sz : B.card = n) :
    Flex (accepts M) := by
  intro W valid x y z hx hy ne hz
  by_cases gx : (↑(insert z (W.erase x)) : Set α) ⊆ M.E
  case neg => exact .inl (fun h => (gx h).elim)
  by_cases gy : (↑(insert z (W.erase y)) : Set α) ⊆ M.E
  case neg => exact .inr (fun h => (gy h).elim)
  have ground : (↑W : Set α) ⊆ M.E := by
    intro u hu
    by_cases e : u = x
    · exact gy (mem_insert_of_mem (mem_erase.mpr ⟨by grind,hu⟩))
    exact gx (mem_insert_of_mem (mem_erase.mpr ⟨e,hu⟩))
  have hw := valid ground
  have size {U : Set α} (h : M.IsBase U) : U.ncard = n := by
    rw [h.ncard_eq_ncard_of_isBase base, Set.ncard_coe_finset, sz]
  have cw : W.card = n := by simpa using size hw
  have hy' : y ∈ W.erase x := mem_erase.mpr ⟨Ne.symm ne,hy⟩
  let T := insert z ((W.erase x).erase y)
  have zt : z ∉ (W.erase x).erase y := fun e => hz (mem_of_mem_erase (mem_of_mem_erase e))
  have n2 : 2 ≤ n := by
    have h := card_pos.mpr (show (W.erase x).Nonempty from ⟨y,hy'⟩)
    rw [card_erase_of_mem hx,cw] at h
    omega
  have ct : T.card + 1 = n := by
    unfold T
    rw [card_insert_of_notMem zt,card_erase_of_mem hy',card_erase_of_mem hx,cw]
    omega
  have ht := small T (by
    intro u hu
    rcases mem_insert.mp hu with rfl|he
    · exact gx (mem_insert_self _ _)
    exact ground (mem_of_mem_erase (mem_of_mem_erase he))) (by omega)
  obtain ⟨a,ha,hi⟩ := ht.exists_insert_of_not_isBase (fun eq => by
    have h := size eq
    rw [Set.ncard_coe_finset] at h
    omega) hw
  obtain ⟨U,hu,sub⟩ := hi.exists_isBase_superset
  have full : M.IsBase (insert a (↑T : Set α)) := by
    have eq := Set.eq_of_subset_of_ncard_le sub (by
      rw [size hu,Set.ncard_insert_of_notMem ha.2,Set.ncard_coe_finset,ct])
      (Set.finite_of_ncard_pos (by rw [size hu]; omega))
    rwa [eq]
  have cases : a = x ∨ a = y := by
    have aw : a ∈ W := ha.1
    by_contra h
    exact ha.2 (mem_insert_of_mem (mem_erase.mpr ⟨by tauto,
      mem_erase.mpr ⟨by tauto,aw⟩⟩))
  rcases cases with rfl|rfl
  · right
    intro _
    convert full using 1
    ext u
    simp [T]
    grind
  · left
    intro _
    convert full using 1
    ext u
    simp [T]
    grind

end Paving
