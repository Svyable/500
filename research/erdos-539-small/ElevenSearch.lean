/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenSpine
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Eleven

def dkey : ℕ→ℕ→ℕ→ℕ
  | 0,_,_ => 0
  | d+1,a,b => 7*dkey d (a/7) (b/7)+(a%7-b%7)

def digits (h : List ℕ) : List ℕ :=
  (List.range h.length).flatMap (fun i=>List.replicate (h.getD i 0) i)

def keySet (d : ℕ) (R : List ℕ) : Finset ℕ :=
  (R.toFinset ×ˢ R.toFinset).image (fun xy=>dkey d xy.1 xy.2)

def plusKeys (d x : ℕ) (done : List ℕ) (K : Finset ℕ) : Finset ℕ :=
  done.foldl (fun acc y=>insert (dkey d x y) (insert (dkey d y x) acc)) (insert 0 K)

def digit (p x : ℕ) := (x / 7^p)%7

def budgetOK (K : Finset ℕ) : List ℕ→ℕ→Bool
  | [],_ => true
  | b::bs,p => decide ((K.filter fun x=>digit p x=0).card≤b) &&
    decide ((K.filter fun x=>digit p x≠0).card≤8-b) &&
    budgetOK K bs (p+1)

def lowerCount (n : ℕ) : ℕ :=
  if n≥9 then 8 else if n=8 then 7 else if n=7 then 6 else if n=6 then 5 else n

def fibreOK (K : Finset ℕ) (R : List ℕ) : Bool :=
  R.all (fun x=>decide (K.card+lowerCount (R.count x)≤9))

lemma lowerCount_mono : Monotone lowerCount := by
  intro a b h
  unfold lowerCount
  split_ifs <;> omega

lemma budgetOK_mono {K T : Finset ℕ} (h : K⊆T) (bs : List ℕ) (p : ℕ)
    (hT : budgetOK T bs p=true) : budgetOK K bs p=true := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [budgetOK,Bool.and_eq_true,decide_eq_true_eq] at hT ⊢
    refine ⟨⟨?_,?_⟩,ih (p+1) hT.2⟩
    · exact (card_le_card (filter_subset_filter _ h)).trans hT.1.1
    · exact (card_le_card (filter_subset_filter _ h)).trans hT.1.2

lemma fibreOK_mono {K T : Finset ℕ} (h : K⊆T) {R S : List ℕ}
    (hRS : List.Subperm R S) (hT : fibreOK T S=true) : fibreOK K R=true := by
  apply List.all_eq_true.mpr
  intro x hx
  have hcnt := (List.subperm_iff_count.mp hRS) x
  have hm : x∈S := hRS.subset hx
  have hh := of_decide_eq_true (List.all_eq_true.mp hT x hm)
  exact decide_eq_true ((Nat.add_le_add (card_le_card h) (lowerCount_mono hcnt)).trans hh)

def firstDup (R : List ℕ) : Option ℕ := R.find? (fun x=>R.count x>1)

def walkAux (d : ℕ) (bs : List ℕ) (target : ℕ) :
    List ℕ→List ℕ→List ℕ→Finset ℕ→List (List ℕ)
  | [],rem,done,K => if rem.isEmpty && decide (1<((done.filter fun x=>x/7=target).toFinset.card)) &&
      budgetOK K bs 0 then [done.reverse] else []
  | a::as,rem,done,K => rem.eraseDups.flatMap fun v =>
      let x:=7*a+v
      if decide (done.headD 0≤x) then
        let K':=plusKeys d x done K
        if K'.card≤8 ∧ budgetOK K' bs 0=true ∧ fibreOK K' (x::done)=true then walkAux d bs target as (rem.erase v) (x::done) K'
        else []
      else []

def walk (d : ℕ) (bs : List ℕ) (target : ℕ) (rem old done : List ℕ) (K : Finset ℕ) :=
  walkAux d bs target old rem done K

def children (state : List ℕ×List ℕ) : List (List ℕ×List ℕ) :=
  match firstDup state.1 with
  | none => []
  | some target => catalog.flatMap fun p=>
    (walk (state.2.length+1) (p.2::state.2) target (digits p.1) state.1 [] ∅).map
      (fun r=>(r,p.2::state.2))

def keyList (d : ℕ) (R : List ℕ) : List ℕ :=
  (R.flatMap fun x=>R.map fun y=>dkey d x y).eraseDups

def supportOK (d : ℕ) (R : List ℕ) : Bool :=
  (keyList d R).all fun z =>
    decide (3≤(R.filter fun x=>R.any fun y=>decide (dkey d x y=z)).length) &&
    decide (3≤(R.filter fun y=>R.any fun x=>decide (dkey d x y=z)).length)

def supportedChildren (state : List ℕ×List ℕ) : List (List ℕ×List ℕ) :=
  (children state).filter fun p=>supportOK p.2.length p.1

def initial : List ℕ×List ℕ := (List.replicate 11 0,[])
def layer : ℕ→List (List ℕ×List ℕ)
  | 0 => [initial]
  | n+1 => ((layer n).flatMap children).eraseDups



theorem dkey_self (d x : ℕ) : dkey d x x=0 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [dkey,ih]

lemma plusKeys_eq (d x : ℕ) (done : List ℕ) :
    plusKeys d x done (keySet d done)=keySet d (x::done) := by
  -- fold adds exactly the two directed differences with each existing row.
  have hfold : ∀ (l : List ℕ) (K : Finset ℕ) (z : ℕ),
      z∈l.foldl (fun acc y=>insert (dkey d x y) (insert (dkey d y x) acc)) K ↔
      z∈K ∨ ∃ y∈l,z=dkey d x y∨z=dkey d y x := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro K z
      rw [List.foldl_cons,ih]
      simp only [mem_insert,List.mem_cons]
      constructor
      · rintro ((h|h|h)|⟨v,hv,hz⟩)
        · exact Or.inr ⟨y,Or.inl rfl,Or.inl h⟩
        · exact Or.inr ⟨y,Or.inl rfl,Or.inr h⟩
        · exact Or.inl h
        · exact Or.inr ⟨v,Or.inr hv,hz⟩
      · rintro (h|⟨v,hv,hz⟩)
        · exact Or.inl (Or.inr (Or.inr h))
        · rcases hv with rfl|hv
          · rcases hz with hz|hz
            · exact Or.inl (Or.inl hz)
            · exact Or.inl (Or.inr (Or.inl hz))
          · exact Or.inr ⟨v,hv,hz⟩
  ext z
  rw [plusKeys,hfold]
  simp only [keySet, List.toFinset_cons,mem_insert,mem_image,mem_product]
  constructor
  · rintro (h|h)
    · rcases h with h0|⟨⟨u,v⟩,huv,rfl⟩
      · exact ⟨(x,x),⟨Or.inl rfl,Or.inl rfl⟩,by simp [dkey_self,h0]⟩
      · exact ⟨(u,v),⟨Or.inr huv.1,Or.inr huv.2⟩,rfl⟩
    · obtain ⟨y,hy,hz|hz⟩ := h
      · exact ⟨(x,y),⟨Or.inl rfl,Or.inr (List.mem_toFinset.mpr hy)⟩,hz.symm⟩
      · exact ⟨(y,x),⟨Or.inr (List.mem_toFinset.mpr hy),Or.inl rfl⟩,hz.symm⟩
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    change u=x ∨ u∈done.toFinset at hu
    change v=x ∨ v∈done.toFinset at hv
    rcases hu with rfl|hu <;> rcases hv with rfl|hv
    · exact Or.inl (Or.inl (dkey_self d _))
    · exact Or.inr ⟨v,List.mem_toFinset.mp hv,Or.inl rfl⟩
    · exact Or.inr ⟨u,List.mem_toFinset.mp hu,Or.inr rfl⟩
    · exact Or.inl (Or.inr ⟨(u,v),⟨hu,hv⟩,rfl⟩)

lemma keySet_subset {d : ℕ} {A B : List ℕ} (h : A⊆B) : keySet d A⊆keySet d B := by
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨List.mem_toFinset.mpr (h (List.mem_toFinset.mp hx)),
    List.mem_toFinset.mpr (h (List.mem_toFinset.mp hy))⟩,rfl⟩

lemma keySet_perm {d : ℕ} {A B : List ℕ} (h : A.Perm B) : keySet d A=keySet d B :=
  le_antisymm (keySet_subset (fun _ ha=>h.mem_iff.mp ha)) (keySet_subset (fun _ hb=>h.mem_iff.mpr hb))

/-- Completeness of the finite branching checker: every sorted extension with
the required multiplicities and at most seven differences survives pruning. -/
theorem walk_complete (d : ℕ) (bs : List ℕ) (target : ℕ)
    (old new done rem : List ℕ)
    (hproj : new.map (·/7)=old)
    (hperm : (new.map (·%7)).Perm rem)
    (hsorted : (done.reverse++new).SortedLE)
    (hgood : (keySet d (done.reverse++new)).card≤8)
    (hsplit : 1<(((done.reverse++new).filter fun x=>x/7=target).toFinset.card))
    (hbudget : budgetOK (keySet d (done.reverse++new)) bs 0=true)
    (hfibre : fibreOK (keySet d (done.reverse++new)) (done.reverse++new)=true) :
    done.reverse++new∈walk d bs target rem old done (keySet d done) := by
  induction new generalizing old done rem with
  | nil =>
    simp only [List.map_nil] at hproj hperm
    subst old
    have hr : rem=[] := List.perm_nil.mp hperm.symm
    subst rem
    have hk : keySet d done.reverse=keySet d done := keySet_perm (List.reverse_perm done)
    have hfil : (done.reverse.filter fun x=>x/7=target).toFinset =
        (done.filter fun x=>x/7=target).toFinset := by
      ext x
      simp
    simp only [List.append_nil] at hbudget hsplit ⊢
    rw [hk] at hbudget
    rw [hfil] at hsplit
    simpa [walk,walkAux,hbudget] using hsplit
  | cons x xs ih =>
    simp only [List.map_cons] at hproj hperm
    subst old
    have hx : x%7∈rem := hperm.mem_iff.mp (by simp)
    have hrem : (xs.map (·%7)).Perm (rem.erase (x%7)) := by
      have h := List.Perm.erase (x%7) hperm
      simpa using h
    have hmin : done.headD 0≤x := by
      cases done with
      | nil => simp
      | cons y ys =>
        simp only [List.headD_cons]
        rw [List.reverse_cons,List.append_assoc] at hsorted
        have h := hsorted.pairwise
        have h' := List.pairwise_append.mp h
        have h'' := List.pairwise_cons.mp h'.2.1
        exact h''.1 x (by simp)
    have he : 7*(x/7)+x%7=x := by omega
    have hsubKeys : plusKeys d x done (keySet d done)⊆keySet d (done.reverse++x::xs) := by
      rw [plusKeys_eq]
      apply keySet_subset
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl|hy
      · simp
      · simp [hy]
    have hK : (plusKeys d x done (keySet d done)).card≤8 :=
      (card_le_card hsubKeys).trans hgood
    have hbudget' := budgetOK_mono hsubKeys bs 0 hbudget
    have hfibre' : fibreOK (plusKeys d x done (keySet d done)) (x::done)=true := by
      apply fibreOK_mono hsubKeys _ hfibre
      have hp : (x::done).Perm (done.reverse++[x]) := by simpa using (List.reverse_perm (x::done)).symm
      have hs := List.sublist_append_left (done.reverse++[x]) xs
      rw [List.append_assoc] at hs
      exact List.Subperm.trans (List.Perm.subperm hp) hs.subperm
    have hlist : (x::done).reverse++xs=done.reverse++x::xs := by simp
    rw [walk,walkAux]
    apply List.mem_flatMap.mpr
    refine ⟨x%7,by simpa using hx,?_⟩
    rw [he,ite_eq_left (by simpa using hmin),ite_eq_left (And.intro hK (And.intro hbudget' hfibre')),plusKeys_eq]
    rw [← hlist]
    change _ ∈ walk d bs target (rem.erase (x%7)) (xs.map (·/7)) (x::done) (keySet d (x::done))
    exact ih (xs.map (·/7)) (x::done) (rem.erase (x%7)) rfl hrem
      (by simpa only [hlist] using hsorted) (by simpa only [hlist] using hgood)
      (by simpa only [hlist] using hsplit) (by simpa only [hlist] using hbudget) (by simpa only [hlist] using hfibre)

end Erdos539Eleven
