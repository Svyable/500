import FiniteBridge

set_option autoImplicit false
set_option warningAsError true
namespace Kleitman13.Concrete
open Mask
def code (xs : Array Nat) (i : Nat) : Nat := xs[i]!
def force (fs : Array Nat) (i : Nat) : Nat := fs[i]!
def lookup (cs : Array (List Ground)) (i : Nat) : List Ground := cs[i]!
def domB : List Ground → List Ground → Bool
  | _, [] => true
  | [], _::_ => false
  | a::A, b::B => decide (a ≤ b) && domB A B
lemma domB_spec (a b : List Ground) : domB a b = true ↔ PrefixDom a b := by
  induction b generalizing a with
  | nil => simp [domB,PrefixDom]
  | cons b B ih =>
    cases a with
    | nil => simp [domB,PrefixDom]
    | cons a A => simp [domB,PrefixDom,ih]
def auditRow (fs : Array Nat) (cs : Array (List Ground)) (i : Nat) : Bool :=
  if force fs i=0 then true else
    (List.range 492).all fun j => if (force fs i).testBit j then domB (lookup cs i) (lookup cs j) else true
lemma bounded_strict (f : Nat → Nat) (hs : ∀ i < 491, f i < f (i+1)) :
    ∀ i j, i < j → j < 492 → f i < f j := by
  intro i j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hij hj
    rcases lt_or_eq_of_le (show i ≤ j by omega) with hi | rfl
    · exact (ih hi (by omega)).trans (hs j (by omega))
    · exact hs i (by omega)
theorem tables_of_audits {xs fs : Array Nat} {cs : Array (List Ground)}
    (hbound : ∀ i : Fin 492, code xs i.val < 8192)
    (hmono : ∀ i : Fin 491, code xs i.val < code xs (i.val+1))
    (hzero : code xs 0 = 0)
    (hlist : ∀ i : Fin 492, lookup cs i.val = coords (code xs i.val))
    (hrow : ∀ i : Fin 492, auditRow fs cs i.val = true) :
    Tables 123 (code xs) (force fs) where
  bound i hi := hbound ⟨i,hi⟩
  inj := by
    intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hst := bounded_strict (code xs) (fun i hi => hmono ⟨i,hi⟩)
    rcases lt_trichotomy a b with hab|hab|hab
    · exact False.elim ((ne_of_lt (hst _ _ hab hb')) he)
    · exact hab
    · exact False.elim ((ne_of_gt (hst _ _ hab ha')) he)
  root := hzero
  transfer a ha b hb := by
    obtain ⟨hr,hb'⟩ := Finset.mem_filter.mp hb
    have hrr := Finset.mem_range.mp hr
    have hne : force fs a ≠ 0 := by
      intro he
      simp [he] at hb'
    have hh := hrow ⟨a,ha⟩
    simp only [auditRow,if_neg hne] at hh
    have hc := List.all_eq_true.mp hh b (List.mem_range.mpr hrr)
    simp only [hb', if_true] at hc
    have hp := (domB_spec _ _).mp hc
    rw [hlist ⟨a,ha⟩,hlist ⟨b,hrr⟩] at hp
    exact hp
lemma checkSplit {n cap m a b c d : Nat} {s t u v : Tree}
    {isClause : Nat → Nat → Nat → Nat → Bool} {force : Nat → Nat}
    (h : isClause a b c d = true)
    (hs : check n cap isClause force (m ||| force a) s = true)
    (ht : check n cap isClause force (m ||| force b) t = true)
    (hu : check n cap isClause force (m ||| force c) u = true)
    (hv : check n cap isClause force (m ||| force d) v = true) :
  check n cap isClause force m (.split a b c d s t u v) = true := by
  simp [check,h,hs,ht,hu,hv]
#print axioms tables_of_audits
#print axioms checkSplit
end Kleitman13.Concrete
