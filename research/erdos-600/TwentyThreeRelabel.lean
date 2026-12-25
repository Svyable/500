import TwentyThreeMasks

namespace Erdos600
namespace TwentyThreeRelabel
open Seventeen TwentyThree TwentyThreeCycle TwentyThreeMasks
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


private theorem sum_perm_nat {a b : List Nat} (p : List.Perm a b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap x y l => simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  | trans p q ih1 ih2 => exact ih1.trans ih2

/-- An encoded six-bit row weighted by its original-to-new column
permutation is exactly the weighted sum of zipped labels and vertices. -/
theorem weighted_column_transport {V : Type}
    (S : List V) (ns : S.length=6) (p : List Nat) (np : p.length=6)
    (g : V→Bool) :
    ((p.zip S).map (fun z=>boolNum (g z.2)*2^z.1)).sum =
      permuteMask (encodeBits (S.map g)) p := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := length_six_shape S ns
  obtain ⟨i,j,k,l,m,n,rfl⟩ := length_six_shape p np
  have h0 := six_bit_values (g a) (g b) (g c) (g d) (g e) (g f) ⟨0,by decide⟩
  change bit (encodeBits [g a,g b,g c,g d,g e,g f]) 0=boolNum (g a) at h0
  have h1 := six_bit_values (g a) (g b) (g c) (g d) (g e) (g f) ⟨1,by decide⟩
  change bit (encodeBits [g a,g b,g c,g d,g e,g f]) 1=boolNum (g b) at h1
  have h2 := six_bit_values (g a) (g b) (g c) (g d) (g e) (g f) ⟨2,by decide⟩
  change bit (encodeBits [g a,g b,g c,g d,g e,g f]) 2=boolNum (g c) at h2
  have h3 := six_bit_values (g a) (g b) (g c) (g d) (g e) (g f) ⟨3,by decide⟩
  change bit (encodeBits [g a,g b,g c,g d,g e,g f]) 3=boolNum (g d) at h3
  have h4 := six_bit_values (g a) (g b) (g c) (g d) (g e) (g f) ⟨4,by decide⟩
  change bit (encodeBits [g a,g b,g c,g d,g e,g f]) 4=boolNum (g e) at h4
  have h5 := six_bit_values (g a) (g b) (g c) (g d) (g e) (g f) ⟨5,by decide⟩
  change bit (encodeBits [g a,g b,g c,g d,g e,g f]) 5=boolNum (g f) at h5
  simp [permuteMask,permuteMaskAux,h0,h1,h2,h3,h4,h5]

private theorem encoded_zip_range {V : Type} (S : List V) (ns : S.length=6) (g : V→Bool) :
    (((List.range 6).zip S).map (fun z=>boolNum (g z.2)*2^z.1)).sum =
      encodeBits (S.map g) := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := length_six_shape S ns
  cases ha : g a <;> cases hb : g b <;> cases hc : g c <;> cases hd : g d <;>
    cases he : g e <;> cases hf : g f <;>
    simp [ha,hb,hc,hd,he,hf,boolNum,encodeBits,List.range_succ]

private theorem zip_maps {α β : Type} (l : List (α×β)) :
    (l.map Prod.fst).zip (l.map Prod.snd)=l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a; simp [ih]

/-- Actual column relabeling is a weighted-sum permutation, not another
table. Sorting zipped original labels by their destination indices
preserves every mask's weighted total. -/
theorem actual_columns_general {V : Type} (S : List V) (ns : S.length=6)
    (p : List Nat) (hp : List.Perm p (List.range 6)) :
    ∃ S' : List V, List.Perm S' S ∧
      ∀ g : V→Bool, encodeBits (S'.map g)=permuteMask (encodeBits (S.map g)) p := by
  have np : p.length=6 := by simpa using hp.length_eq
  let T := p.zip S
  let U := T.mergeSort (fun a b=>decide (a.1≤b.1))
  let S' := U.map Prod.snd
  have pt : T.map Prod.fst=p := List.map_fst_zip (by omega)
  have st : T.map Prod.snd=S := List.map_snd_zip (by omega)
  have pu : List.Perm U T := List.mergeSort_perm T (fun a b=>decide (a.1≤b.1))
  have su := pu.map Prod.snd
  change List.Perm S' (T.map Prod.snd) at su
  rw [st] at su
  have ulen : S'.length=6 := by simpa [ns] using su.length_eq
  have keyPerm := pu.map Prod.fst
  rw [pt] at keyPerm
  have keySorted : (U.map Prod.fst).Pairwise (fun a b=>a≤b) := by
    have a := List.sorted_mergeSort (le := fun (a b : Nat×V)=>decide (a.1≤b.1))
      (by intro a b c h1 h2; simp at *; omega)
      (by intro a b; simp; omega) T
    change U.Pairwise (fun a b=>decide (a.1≤b.1)=true) at a
    exact List.Pairwise.map Prod.fst (fun a b h=>by simpa using h) a
  have rangeSorted : (List.range 6).Pairwise (fun a b:Nat=>a≤b) := List.pairwise_le_range
  have keys : U.map Prod.fst=List.range 6 :=
    List.Perm.eq_of_sorted (by intro a b _ _ ab ba; omega) keySorted rangeSorted (keyPerm.trans hp)
  have zipEq := zip_maps U
  rw [keys] at zipEq
  change (List.range 6).zip S'=U at zipEq
  refine ⟨S',su,fun g=>?_⟩
  have permSum := sum_perm_nat (pu.map (fun z=>boolNum (g z.2)*2^z.1))
  change encodeBits (S'.map g)=permuteMask (encodeBits (S.map g)) p
  calc
    _ = (((List.range 6).zip S').map (fun z=>boolNum (g z.2)*2^z.1)).sum :=
      (encoded_zip_range S' ulen g).symm
    _ = (U.map (fun z=>boolNum (g z.2)*2^z.1)).sum := by rw [zipEq]
    _ = (T.map (fun z=>boolNum (g z.2)*2^z.1)).sum := permSum
    _ = _ := weighted_column_transport S ns p np g

theorem actual_columns {V : Type} (G : V→V→Prop) (S : List V) (ns : S.length=6)
    (p : List Nat) (hp : List.Perm p (List.range 6)) :
    ∃ S' : List V, List.Perm S' S ∧
      ∀ x, missingMask G S' x=permuteMask (missingMask G S x) p := by
  obtain ⟨S',ps,h⟩ := actual_columns_general S ns p hp
  exact ⟨S',ps,fun x=>h (fun w=>decide (¬G x w))⟩

/-- Lift a permutation of mapped values to a real permutation of their
preimages. This handles repeated row masks without choosing unique labels. -/
theorem perm_map_lift {α β : Type} (f : α→β)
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
  obtain ⟨p,k,pp,rp⟩ := certificate_permutations sorted norm
  obtain ⟨S',ps,hm⟩ := actual_columns G S ns p pp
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

/-- A unique marked coordinate has exactly one bit in a six-column mask. -/
theorem singleMarker {V : Type} (S : List V) (ns : S.length=6) (g : V→Bool)
    (one : (S.map g).countP id=1) :
    ∃ j : Fin 6, encodeBits (S.map g)=2^j.val := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := length_six_shape S ns
  cases ha : g a <;> cases hb : g b <;> cases hc : g c <;> cases hd : g d <;>
    cases he : g e <;> cases hf : g f <;> simp [ha,hb,hc,hd,he,hf] at one
  all_goals first
    | exact ⟨⟨0,by decide⟩,by simp [ha,hb,hc,hd,he,hf,encodeBits,boolNum]; done⟩
    | exact ⟨⟨1,by decide⟩,by simp [ha,hb,hc,hd,he,hf,encodeBits,boolNum]; done⟩
    | exact ⟨⟨2,by decide⟩,by simp [ha,hb,hc,hd,he,hf,encodeBits,boolNum]; done⟩
    | exact ⟨⟨3,by decide⟩,by simp [ha,hb,hc,hd,he,hf,encodeBits,boolNum]; done⟩
    | exact ⟨⟨4,by decide⟩,by simp [ha,hb,hc,hd,he,hf,encodeBits,boolNum]; done⟩
    | exact ⟨⟨5,by decide⟩,by simp [ha,hb,hc,hd,he,hf,encodeBits,boolNum]; done⟩

#print axioms weighted_column_transport
#print axioms actual_columns
#print axioms actual_normalized_lists
end
end TwentyThreeRelabel
end Erdos600
