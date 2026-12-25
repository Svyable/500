import TwentyThree
import TwentyThreeCycle

namespace Erdos600
namespace TwentyThreeMasks
open Seventeen TwentyThree TwentyThreeCycle
noncomputable section
open Classical
variable {V : Type}

def encodeBits : List Bool → Nat
  | [] => 0
  | a::l => (if a then 1 else 0)+2*encodeBits l

def boolNum (a : Bool) : Nat := if a then 1 else 0

theorem six_bit_values : ∀ a b c d e f : Bool, ∀ j : Fin 6,
    bit (encodeBits [a,b,c,d,e,f]) j.val=
      boolNum ([a,b,c,d,e,f].get ⟨j.val,j.isLt⟩) := by decide

theorem six_bit_pairs : ∀ a b c d e f : Bool,
    ([a,b,c,d,e,f].countP id=2) → encodeBits [a,b,c,d,e,f]∈rowPairs := by decide

private theorem length_six_shape (bs : List Bool) (len : bs.length=6) :
    ∃ a b c d e f : Bool, bs=[a,b,c,d,e,f] := by
  cases bs with
  | nil => simp at len
  | cons a bs =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      cases bs with
      | nil => simp at len
      | cons c bs =>
        cases bs with
        | nil => simp at len
        | cons d bs =>
          cases bs with
          | nil => simp at len
          | cons e bs =>
            cases bs with
            | nil => simp at len
            | cons f bs =>
              cases bs with
              | nil => exact ⟨a,b,c,d,e,f,rfl⟩
              | cons g bs =>
                simp only [List.length_cons] at len
                omega

theorem encode_six_get (bs : List Bool) (len : bs.length=6) (j : Nat) (hj : j<6) :
    bit (encodeBits bs) j=boolNum (bs.get ⟨j,by omega⟩) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := length_six_shape bs len
  subst bs
  exact six_bit_values a b c d e f ⟨j,hj⟩

theorem encode_six_pair (bs : List Bool) (len : bs.length=6) (count : bs.countP id=2) :
    encodeBits bs ∈ rowPairs := by
  obtain ⟨a,b,c,d,e,f,h⟩ := length_six_shape bs len
  subst bs
  exact six_bit_pairs a b c d e f count

def missingMask (G : V → V → Prop) (S : List V) (v : V) : Nat :=
  encodeBits (S.map (fun w => decide (¬ G v w)))

theorem missing_bit (G : V → V → Prop) (S : List V) (v : V)
    (len : S.length=6) (j : Nat) (hj : j<6) :
    bit (missingMask G S v) j=(if ¬G v (S.get ⟨j,by omega⟩) then 1 else 0) := by
  unfold missingMask
  have a := encode_six_get (S.map (fun w => decide (¬G v w))) (by simp [len]) j hj
  simpa [boolNum] using a

private theorem missing_count (G : V → V → Prop) (S : List V) (v : V) :
    (S.map (fun w => decide (¬G v w))).countP id=
      (part S (fun w => ¬G v w)).length := by
  induction S with
  | nil => rfl
  | cons w S ih =>
    by_cases h : G v w <;>
      simp [part,List.filter_cons,List.countP_cons,h] at ih ⊢ <;> omega

theorem missing_row_pair (G : V → V → Prop) (S : List V) (v : V)
    (len : S.length=6) (degree : deg G S v=4) :
    missingMask G S v ∈ rowPairs := by
  unfold missingMask
  apply encode_six_pair _ (by simp [len])
  rw [missing_count]
  have s := part_lengths S (G v)
  rw [filter_degree_length,degree,len] at s
  omega

private theorem sum_perm_nat {a b : List Nat} (p : List.Perm a b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap x y l => simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | trans p q ih1 ih2 => exact ih1.trans ih2

private theorem all_of_point {A : Type} (l : List A) (f : A → Bool)
    (h : ∀ x∈l, f x=true) : l.all f=true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨h a (by simp),ih (fun x hx => h x (by simp [hx]))⟩

private theorem all_member {A : Type} (l : List A) (f : A → Bool)
    (h : l.all f=true) {x : A} (hx : x ∈ l) : f x=true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with e|e
    · subst x
      exact h.1
    exact ih h.2 e

/-- Actual high-six neighbors produce a legal matrix, before choosing
the order of its high rows. No arbitrary row configuration is assumed. -/
theorem actual_legal_mask_matrix {G : V → V → Prop}
    (X S : List V) (nx : X.length=6) (ns : S.length=6)
    (sym : ∀ {x y}, G x y → G y x)
    (rx : ∀ x∈X, deg G S x=4) (cs : ∀ s∈S, deg G X s=4) :
    let rows := X.map (missingMask G S)
    rows.length=6 ∧ (∀ m∈rows, m∈rowPairs) ∧ legal rows=true := by
  let rows := X.map (missingMask G S)
  change rows.length=6 ∧ (∀ m∈rows, m∈rowPairs) ∧ legal rows=true
  refine ⟨by simp [rows,nx],?_,?_⟩
  · intro m hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    rw [←e]
    exact missing_row_pair G S x ns (rx x hx)
  · unfold legal
    apply all_of_point
    intro j hj
    have jt := List.mem_range.mp hj
    let s := S.get ⟨j,by omega⟩
    have hs : s∈S := List.get_mem S _
    have c : (rows.map fun r => bit r j).sum=2 := by
      change ((X.map (missingMask G S)).map (fun r => bit r j)).sum=2
      rw [List.map_map]
      change sumOn X (fun x => bit (missingMask G S x) j)=2
      calc
        _ = sumOn X (fun x => if ¬G s x then 1 else 0) := by
          apply sumOn_congr
          intro x _
          have b := missing_bit G S x ns j jt
          change bit (missingMask G S x) j=(if ¬G x s then 1 else 0) at b
          rw [b,show G x s ↔ G s x from ⟨sym,sym⟩]
        _ = (part X (fun x => ¬G s x)).length := by
          rw [filter_degree_length (fun (_ : V) z => ¬G s z) X s]
          rw [deg_sumOn]
          apply sumOn_congr
          intro x _
          by_cases h : G s x <;> simp [h]
        _ = 2 := by
          have q := part_lengths X (G s)
          rw [filter_degree_length,cs s hs,nx] at q
          omega
    simp [c]

/-- Sorting the actual high rows is a permissible relabeling. The same
column counts remain, and the verified finite table supplies a normal form. -/
theorem actual_normalized_mask_matrix {G : V → V → Prop}
    (X S : List V) (nx : X.length=6) (ns : S.length=6)
    (sym : ∀ {x y}, G x y → G y x)
    (rx : ∀ x∈X, deg G S x=4) (cs : ∀ s∈S, deg G X s=4) :
    hasCertificate ((X.map (missingMask G S)).mergeSort (fun a b => decide (a≤b)))=true := by
  let rows := X.map (missingMask G S)
  have r := actual_legal_mask_matrix (G := G) X S nx ns sym rx cs
  change rows.length=6 ∧ (∀ m∈rows, m∈rowPairs) ∧ legal rows=true at r
  let sorted := rows.mergeSort (fun a b => decide (a≤b))
  change hasCertificate sorted=true
  have plen : sorted.length=6 := by simpa [sorted] using r.1
  have pairwise : sorted.Pairwise (fun a b => a≤b) := by
    have p := List.sorted_mergeSort (le := fun a b : Nat => decide (a≤b))
      (by intro a b c h1 h2; simp at *; omega)
      (by intro a b; simp; omega) rows
    apply p.imp
    intro a b h
    simpa using h
  have each (m : Nat) (hm : m∈sorted) : m∈rowPairs := by
    exact r.2.1 m (by simpa [sorted] using hm)
  have cols : legal sorted=true := by
    unfold legal
    apply all_of_point
    intro j hj
    have o := all_member (List.range 6)
      (fun j => ((rows.map fun r => bit r j).sum==2)) r.2.2 hj
    have eq : (rows.map fun r => bit r j).sum=2 := by simpa using o
    have p := List.mergeSort_perm rows (fun a b => decide (a≤b))
    have q := sum_perm_nat (p.map (fun r => bit r j))
    change (sorted.map fun r => bit r j).sum=(rows.map fun r => bit r j).sum at q
    simp [q,eq]
  exact normalized_missing_matrix sorted plen pairwise each cols

/-- Actual neighborhood normalization gives both an actual low-column
permutation and a row permutation to a canonical missing-cycle pattern. -/
theorem actual_normalized_permutations {G : V → V → Prop}
    (X S : List V) (nx : X.length=6) (ns : S.length=6)
    (sym : ∀ {x y}, G x y → G y x)
    (rx : ∀ x∈X, deg G S x=4) (cs : ∀ s∈S, deg G X s=4) :
    ∃ (p : List Nat) (k : Fin 4),
      List.Perm p (List.range 6) ∧
      List.Perm ((X.map (missingMask G S)).map (fun m=>permuteMask m p))
        ((canonical[k.val]?).getD []) := by
  let rows := X.map (missingMask G S)
  let sorted := rows.mergeSort (fun a b=>decide (a≤b))
  have norm := actual_normalized_mask_matrix (G := G) X S nx ns sym rx cs
  change hasCertificate sorted=true at norm
  obtain ⟨p,k,pp,rp⟩ := certificate_permutations sorted norm
  have eq := List.mergeSort_perm rows (fun a b=>decide (a≤b))
  have mapped := eq.map (fun m=>permuteMask m p)
  change List.Perm (sorted.map (fun m=>permuteMask m p)) (rows.map (fun m=>permuteMask m p)) at mapped
  exact ⟨p,k,pp,mapped.symm.trans rp⟩

#print axioms actual_normalized_permutations
#print axioms six_bit_values
#print axioms six_bit_pairs
#print axioms missing_bit
#print axioms missing_row_pair
#print axioms actual_legal_mask_matrix
#print axioms actual_normalized_mask_matrix
end
end TwentyThreeMasks
end Erdos600
