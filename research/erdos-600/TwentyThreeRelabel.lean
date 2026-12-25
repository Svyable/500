import TwentyThreeMasks

namespace Erdos600
namespace TwentyThreeRelabel
open Seventeen TwentyThree TwentyThreeCycle TwentyThreeMasks
def columnIndex (j : Nat) : List Nat → Nat
  | [] => 0
  | a::l => if a==j then 0 else 1+columnIndex j l

def inverseColumns (p : List Nat) : List Nat :=
  (List.range 6).map (fun j=>columnIndex j p)

def allSixBits : List (List Bool) :=
  [false,true].flatMap fun a=>[false,true].flatMap fun b=>
  [false,true].flatMap fun c=>[false,true].flatMap fun d=>
  [false,true].flatMap fun e=>[false,true].map fun f=>[a,b,c,d,e,f]

def movedBits (p : List Nat) (bs : List Bool) : List Bool :=
  (inverseColumns p).map (fun j=>(bs[j]?).getD (bs.headD false))

def pureEncode : List Bool → Nat
  | [] => 0
  | a::l => (match a with | true=>1 | false=>0)+2*pureEncode l

private theorem pure_encode_eq (bs : List Bool) : pureEncode bs=encodeBits bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih => cases a <;> simp [pureEncode,encodeBits,ih]

def columnOK (p : List Nat) : Bool :=
  ((inverseColumns p).mergeSort (fun a b=>decide (a≤b))==List.range 6) &&
    allSixBits.all (fun bs=>pureEncode (movedBits p bs)==permuteMask (pureEncode bs) p)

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

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem inverse_column_table :
    certificates.all (fun c=>columnOK c.2.1)=true := by
  simp only [certificates,List.all_cons,Bool.and_eq_true,List.all_nil]
  exact ⟨by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide⟩

theorem all_six_mem : ∀ a b c d e f : Bool, [a,b,c,d,e,f]∈allSixBits := by decide

noncomputable section
open Classical

private theorem length_six_shape {V : Type} (l : List V) (len : l.length=6) :
    ∃ a b c d e f : V, l=[a,b,c,d,e,f] := by
  cases l with
  | nil => simp at len
  | cons a l =>
    cases l with
    | nil => simp at len
    | cons b l =>
      cases l with
      | nil => simp at len
      | cons c l =>
        cases l with
        | nil => simp at len
        | cons d l =>
          cases l with
          | nil => simp at len
          | cons e l =>
            cases l with
            | nil => simp at len
            | cons f l =>
              cases l with
              | nil => exact ⟨a,b,c,d,e,f,rfl⟩
              | cons g l =>
                simp only [List.length_cons] at len
                omega

/-- A checked column permutation can be applied to the actual vertex list,
not just to its encoded row numbers. -/
theorem actual_columns {V : Type} (G : V→V→Prop) (S : List V) (ns : S.length=6)
    (p : List Nat) (hp : ∃ c∈certificates,p=c.2.1) :
    ∃ S' : List V, List.Perm S' S ∧
      ∀ x, missingMask G S' x=permuteMask (missingMask G S x) p := by
  obtain ⟨c,hc,rfl⟩ := hp
  let p := c.2.1
  have table := all_member certificates (fun c=>columnOK c.2.1) inverse_column_table hc
  change columnOK p=true at table
  unfold columnOK at table
  simp only [Bool.and_eq_true] at table
  have eq : (inverseColumns p).mergeSort (fun a b=>decide (a≤b))=List.range 6 := by simpa using table.1
  have sortp := List.mergeSort_perm (inverseColumns p) (fun a b=>decide (a≤b))
  have ip : List.Perm (inverseColumns p) (List.range 6) := by rw [←eq]; exact sortp.symm
  obtain ⟨a,b,c',d,e,f,rfl⟩ := length_six_shape S ns
  let base := [a,b,c',d,e,f]
  let S' := (inverseColumns p).map (fun j=>(base[j]?).getD a)
  have mp := ip.map (fun j=>(base[j]?).getD a)
  have dst : (List.range 6).map (fun j=>(base[j]?).getD a)=base := rfl
  rw [dst] at mp
  refine ⟨S',mp,fun x=>?_⟩
  let g := fun w : V=>decide (¬G x w)
  let bs := base.map g
  have mem : bs∈allSixBits := all_six_mem (g a) (g b) (g c') (g d) (g e) (g f)
  have transport := all_member allSixBits (fun bs=>pureEncode (movedBits p bs)==permuteMask (pureEncode bs) p) table.2 mem
  have tr : encodeBits (movedBits p bs)=permuteMask (encodeBits bs) p := by
    simpa [pure_encode_eq] using transport
  have getEq (j : Nat) : g ((base[j]?).getD a)=((bs[j]?).getD (bs.headD false)) := by
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ j =>
              cases j with
              | zero => rfl
              | succ j => rfl
  have mEq : S'.map g=movedBits p bs := by
    unfold S' movedBits
    rw [List.map_map]
    exact congrArg (List.map · (inverseColumns p)) (funext getEq)
  change encodeBits (S'.map g)=permuteMask (encodeBits bs) p
  rw [mEq,tr]

/-- Lift a permutation of mapped values to a real permutation of their
preimages. This handles repeated row masks without choosing unique labels. -/
private theorem perm_map_lift {α β : Type} (f : α→β)
    {a b : List β} (p : List.Perm a b) (xs : List α) (eq : xs.map f=a) :
    ∃ ys : List α, List.Perm xs ys ∧ ys.map f=b := by
  induction p generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],List.Perm.nil,rfl⟩
    | cons z xs => simp at eq
  | cons z p ih =>
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at eq
      obtain ⟨ys,py,hy⟩ := ih xs eq.2
      refine ⟨x::ys,List.Perm.cons x py,?_⟩
      simp [eq.1,hy]
  | swap x y l =>
    cases xs with
    | nil => simp at eq
    | cons z xs =>
      cases xs with
      | nil => simp at eq
      | cons w xs =>
        simp only [List.map_cons,List.cons.injEq] at eq
        exact ⟨w::z::xs,List.Perm.swap w z xs,by simp [eq.1,eq.2.1,eq.2.2]⟩
  | trans p q ih1 ih2 =>
    obtain ⟨ys,py,hy⟩ := ih1 xs eq
    obtain ⟨zs,pz,hz⟩ := ih2 ys hy
    exact ⟨zs,py.trans pz,hz⟩

/-- Actual normalization now supplies relabeled vertex lists with the
exact canonical missing matrix, including repeated-row cycle classes. -/
theorem actual_normalized_lists {V : Type} {G : V→V→Prop}
    (X S : List V) (nx : X.length=6) (ns : S.length=6)
    (sym : ∀ {x y}, G x y → G y x)
    (rx : ∀ x∈X, deg G S x=4) (cs : ∀ s∈S, deg G X s=4) :
    ∃ (X' S' : List V) (k : Fin 4),
      List.Perm X X' ∧ List.Perm S' S ∧
      X'.map (missingMask G S')=((canonical[k.val]?).getD []) := by
  let rows := X.map (missingMask G S)
  let sorted := rows.mergeSort (fun a b=>decide (a≤b))
  have norm := actual_normalized_mask_matrix (G := G) X S nx ns sym rx cs
  change hasCertificate sorted=true at norm
  obtain ⟨p,k,pc,_,rp⟩ := certificate_witness_permutations sorted norm
  obtain ⟨S',ps,hm⟩ := actual_columns G S ns p pc
  have eq := List.mergeSort_perm rows (fun a b=>decide (a≤b))
  have mapped := eq.map (fun m=>permuteMask m p)
  change List.Perm (sorted.map (fun m=>permuteMask m p)) (rows.map (fun m=>permuteMask m p)) at mapped
  have rr := mapped.symm.trans rp
  have hEq : X.map (missingMask G S')=rows.map (fun m=>permuteMask m p) := by
    unfold rows
    rw [List.map_map]
    exact congrArg (fun f=>X.map f) (funext hm)
  rw [←hEq] at rr
  obtain ⟨X',px,hx⟩ := perm_map_lift (missingMask G S') rr X rfl
  exact ⟨X',S',k,px,ps,hx⟩

#print axioms inverse_column_table
#print axioms actual_columns
#print axioms actual_normalized_lists
end
end TwentyThreeRelabel
end Erdos600
