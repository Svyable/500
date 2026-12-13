import Normalize
import MaskTree
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

namespace Kleitman13
open Mask

def coords (word : Nat) : List Ground :=
  (List.finRange 13).filter (fun i => word.testBit i.val)

lemma coords_sorted (word : Nat) : (coords word).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  decide +kernel

def setOf (word : Nat) : Finset Ground := (coords word).toFinset

lemma mem_setOf {word : Nat} {i : Ground} : i ∈ setOf word ↔ word.testBit i.val = true := by
  simp [setOf, coords]

lemma setOf_zero : setOf 0 = ∅ := by
  ext i; simp [mem_setOf]

lemma setOf_inj {a b : Nat} (ha : a < 8192) (hb : b < 8192)
    (he : setOf a = setOf b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have h : a.testBit i = true ↔ b.testBit i = true := by
      change a.testBit (⟨i,hi⟩ : Ground).val = true ↔ b.testBit (⟨i,hi⟩ : Ground).val = true
      rw [← mem_setOf, ← mem_setOf, he]
    cases ht : a.testBit i <;> cases hu : b.testBit i <;> simp_all
  · have hn : 8192 ≤ 2^i := calc
      8192 = 2^13 := rfl
      _ ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hn), Nat.testBit_lt_two_pow (hb.trans_le hn)]

def quad (a b c d : Nat) (i : Fin 4) : Nat :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d

def legal (n : Nat) (code : Nat → Nat) (a b c d : Nat) : Bool :=
  let q := quad a b c d
  decide ((∀ i, q i < 4*n ∧ 0 < code (q i)) ∧
    (∀ i j : Fin 4, i ≠ j → code (q i) &&& code (q j) = 0))

def missing (n : Nat) (code : Nat → Nat) (F : Family) : Finset Nat :=
  (Finset.range (4*n)).filter (fun i => setOf (code i) ∉ F)

structure Tables (n : Nat) (code force : Nat → Nat) : Prop where
  bound : ∀ i < 4*n, code i < 8192
  inj : Set.InjOn code (↑(Finset.range (4*n)) : Set Nat)
  root : code 0 = 0
  transfer : ∀ a < 4*n, ∀ b ∈ bits n (force a), PrefixDom (coords (code a)) (coords (code b))

lemma clauses_meet {n : Nat} {code force : Nat → Nat} {F : Family}
    (hT : Tables n code force) (hF : ¬ HasFour F) (a b c d : Nat)
    (h : legal n code a b c d = true) :
    a ∈ missing n code F ∨ b ∈ missing n code F ∨
    c ∈ missing n code F ∨ d ∈ missing n code F := by
  let q := quad a b c d
  have hh := of_decide_eq_true h
  change (∀ i, q i < 4*n ∧ 0 < code (q i)) ∧
    (∀ i j : Fin 4, i ≠ j → code (q i) &&& code (q j) = 0) at hh
  let A : Fin 4 → Finset Ground := fun i => setOf (code (q i))
  have hdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hbit := congrArg (fun u : Nat => u.testBit x.val) (hh.2 i j hij)
    simp only [Nat.testBit_and, Nat.zero_testBit] at hbit
    rw [mem_setOf.mp hx,mem_setOf.mp hx'] at hbit
    contradiction
  have hn : ∀ i, (A i).Nonempty := by
    intro i
    by_contra! he
    have hx : (A i) = ∅ := he
    have hzero := setOf_inj (hT.bound _ (hh.1 i).1) (by decide : (0:Nat) < 8192)
      (hx.trans setOf_zero.symm)
    exact (ne_of_gt (hh.1 i).2) hzero
  have hinj : Function.Injective A := by
    intro i j he
    by_contra! hij
    obtain ⟨x,hx⟩ := hn i
    exact Finset.disjoint_left.mp (hdis hij) hx (he ▸ hx)
  have hm : ∃ i : Fin 4, A i ∉ F := by
    by_contra! hm
    exact hF ⟨A,hinj,hm,hdis⟩
  obtain ⟨i,hi⟩ := hm
  have hac : q i ∈ missing n code F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hh.1 i).1,hi⟩
  fin_cases i <;> simp [q,quad] at hac
  · exact Or.inl hac
  · exact Or.inr (Or.inl hac)
  · exact Or.inr (Or.inr (Or.inl hac))
  · exact Or.inr (Or.inr (Or.inr hac))

lemma missing_count {n : Nat} {code force : Nat → Nat} {F : Family}
    (hT : Tables n code force) :
    (missing n code F).card + F.card ≤ 8192 := by
  let D := missing n code F
  let all : Family := (Finset.univ : Finset Ground).powerset
  have hF : F ⊆ all := fun T _ => Finset.mem_powerset.mpr (Finset.subset_univ T)
  have hs : D.image (fun i => setOf (code i)) ⊆ all \ F := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (Finset.mem_filter.mp hi).2⟩
  have hinj : Set.InjOn (fun i => setOf (code i)) (↑D : Set Nat) := by
    intro a ha b hb he
    have hA := (Finset.mem_filter.mp ha).1
    have hB := (Finset.mem_filter.mp hb).1
    exact hT.inj hA hB (setOf_inj (hT.bound _ (Finset.mem_range.mp hA))
      (hT.bound _ (Finset.mem_range.mp hB)) he)
  have hh := Finset.card_le_card hs
  rw [Finset.card_image_of_injOn hinj] at hh
  have hb := Finset.card_sdiff_add_card_eq_card hF
  have hc : all.card = 8192 := by simp [all,Finset.card_powerset]
  change D.card + F.card ≤ 8192
  omega

theorem upper_of_tree {n : Nat} {code force : Nat → Nat} {tree : Tree}
    (hT : Tables n code force)
    (hTree : check n 255 (legal n code) force 1 tree = true)
    {F : Family} (hF : ¬ HasFour F) : F.card ≤ 7936 := by
  by_contra! hopen
  obtain ⟨G,hFG,hEmpty,hNoFour,hShift⟩ := normalize F hF
  let D := missing n code G
  have hc : D.card ≤ 255 := by
    have hh := missing_count (F := G) hT
    change D.card + G.card ≤ 8192 at hh
    omega
  have h1 : bits n 1 ⊆ D := by
    intro i hi
    obtain ⟨hr,hb⟩ := Finset.mem_filter.mp hi
    have hh := Nat.testBit_two_pow (n := 0) (m := i)
    change (1 : Nat).testBit i = decide (0=i) at hh
    have eq : i = 0 := (of_decide_eq_true (hh.symm.trans hb)).symm
    subst i
    exact Finset.mem_filter.mpr ⟨hr,by rw [hT.root,setOf_zero]; exact hEmpty⟩
  apply sound hTree hc h1 (clauses_meet hT hNoFour)
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨hb'.1,?_⟩
  exact forced_omission hShift (coords_sorted _) (coords_sorted _)
    (hT.transfer _ (Finset.mem_range.mp ha'.1) _ hb) ha'.2

#print axioms upper_of_tree

end Kleitman13
