import Lower
import Upper
namespace EK19
open Kleitman

def encode : Row → Nat
  | [] => 0
  | b::r => 2*encode r + b.toNat

theorem small (a : Row) : encode a < 2^a.length := by
  induction a with
  | nil => decide
  | cons b r ih =>
    rw [encode,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

theorem inject {a b : Row} (l : a.length = b.length) (h : encode a = encode b) : a=b := by
  induction a generalizing b with
  | nil => simpa using l.symm
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      simp only [encode] at h
      simp only [List.length_cons,Nat.succ.injEq] at l
      cases x <;> cases y <;> simp at h ⊢ <;> first | omega | exact ih l (by omega)

theorem bit0 (a : Row) : (encode a).testBit 0 = a.headD false := by
  cases a with
  | nil => decide
  | cons b r => cases b <;> simp [encode,Nat.testBit_zero] <;> omega

theorem rest (a : Row) : encode a.tail = encode a / 2 := by
  cases a with
  | nil => decide
  | cons b r => cases b <;> simp [encode] <;> omega

theorem pack (g : Family) (pw : g.Pairwise fun x y => Disj (encode x) (encode y)) (n : Nat) :
    Packing n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    constructor
    · induction g with
      | nil => simp
      | cons a g hg =>
        rw [List.pairwise_cons] at pw
        cases ha : a.headD false with
        | false => simpa only [List.filter_cons,ha,Bool.false_eq_true,ite_false] using hg pw.2
        | true =>
          have z : g.filter (fun x => x.headD false) = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro b hb
            obtain ⟨hb,hb'⟩ := List.mem_filter.mp hb
            apply not_both_of_disj (pw.1 b hb) 0
            rw [bit0,bit0]; exact ⟨ha,hb'⟩
          simp only [List.filter_cons,ha,ite_true,z]; exact Nat.le_refl _
    · apply ih
      rw [List.pairwise_map]
      apply pw.imp
      intro a b hab
      apply disj_of_not_both
      intro k
      rw [rest,rest,← Nat.testBit_succ,← Nat.testBit_succ]
      exact not_both_of_disj hab _

theorem liftList {f : Family} (l : List Nat) (sub : l ⊆ f.map encode) :
    ∃ g : Family, g ⊆ f ∧ g.map encode = l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons m l ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (sub (by simp : m ∈ m::l))
    obtain ⟨g,hg,rfl⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    exact ⟨x::g, List.cons_subset.mpr ⟨hx,hg⟩, rfl⟩

theorem liftFamily {n s v : Nat} (ach : Achievable n s v) : ∃ f : List Nat, f.Nodup ∧ (∀ x ∈ f, x < 2^n) ∧ Free s f ∧ f.length = v := by
  obtain ⟨f,nd,sz,av,len⟩ := ach
  refine ⟨f.map encode,?_,?_,?_,by simpa⟩
  · rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hx hy ne h => ne (inject ((sz _ hx).trans (sz _ hy).symm) h)) nd
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have h := small a
    rw [sz _ ha] at h
    exact h
  · intro l sub pw six
    obtain ⟨g,sg,rfl⟩ := liftList l sub
    rw [List.pairwise_map] at pw
    rw [List.length_map] at six
    exact av g sg (pw.imp (fun h he => h.2 (congrArg encode he))) six
      (pack g (pw.imp (fun h => h.1)) n)
end EK19

namespace EK19
def Admissible (f : List Nat) := f.Nodup ∧ (∀ x ∈ f, x < 2^19) ∧ No6 f
theorem e19 :
    (∀ f : List Nat, Admissible f → f.length ≤ 523672) ∧
    (∃ f : List Nat, Admissible f ∧ f.length = 523672) := by
  constructor
  · exact fun f h => upper19 f h.1 h.2.1 h.2.2
  · obtain ⟨f,a,b,c,d⟩ := liftFamily Kleitman.core19
    exact ⟨f,⟨a,b,c⟩,d⟩
#print axioms e19
end EK19
