import Trifference

/-! Every forty rows have a large three-coordinate shortening.
No upper bound or classification in shorter lengths is used. -/
namespace Atlas.Tri
open Rect
variable {A : Table} {R I : IDs} {i j k : Nat}

def LargePair (A : Table) (R I : IDs) :=
  ∃ j ∈ I, ∃ k ∈ I.erase j, ∃ b c, 19 ≤ (dropAt A (dropAt A R j b) k c).length

theorem local_of_pairs (len : I.length = 10) (h : ¬ LargePair A R I) :
    LocalNine A R I := by
  have lower (i : Nat) (hi : i ∈ I) (a : Fin 3) (j : Nat) (hj : j ∈ I.erase i)
      (b : Fin 3) : (dropAt A R i a).length ≤ 18 + col A (dropAt A R i a) j b := by
    have no : ¬ 19 ≤ (dropAt A (dropAt A R i a) j b).length :=
      fun bad => h ⟨i,hi,j,hj,a,b,bad⟩
    have := size_drop A (dropAt A R i a) j b
    omega
  constructor
  · intro i hi a
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos
      (show 0 < (I.erase i).length by rw [List.length_erase_of_mem hi,len]; decide)
    have f := lower i hi a j hj
    have := col_sum A (dropAt A R i a) j
    have := f 0
    have := f 1
    have := f 2
    omega
  · intro i hi a sz j hj b
    have f := lower i hi a j hj
    have := col_sum A (dropAt A R i a) j
    have := f 0
    have := f 1
    have := f 2
    have e : b=0 ∨ b=1 ∨ b=2 := by omega
    rcases e with rfl|rfl|rfl <;> omega

/-- The four rows where the two specified symbols both occur. -/
def both (A : Table) (R : IDs) (j k : Nat) (b c : Fin 3) :=
  R.filter fun r => A r j == b && A r k == c

theorem both_split (A : Table) (R : IDs) (j k : Nat) (b c : Fin 3) :
    (both A R j k b c).length + col A (dropAt A R j b) k c = col A R k c := by
  induction R with
  | nil => rfl
  | cons r l ih =>
    by_cases x : A r j = b <;> by_cases y : A r k = c <;>
      simp [both,col,dropAt,x,y] at ih ⊢ <;> omega

theorem exchange (A : Table) (R : IDs) (i j k : Nat) (a b c : Fin 3) :
    both A (dropAt A R i a) j k b c = dropAt A (both A R j k b c) i a := by
  simp only [both, dropAt, List.filter_filter, Bool.and_comm]

theorem hit_erase (B : Mask) (L : IDs) (r : Nat) (hi : i ∈ L) (v : B r i = true) :
    hits B L r = hits B (L.erase i) r + 1 := by
  induction L with
  | nil => contradiction
  | cons x l ih =>
    by_cases e : x=i
    · subst x; simp [hits,v]
    · have q := ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
      simp [hits,List.countP_cons,e] at q ⊢
      omega

theorem incidences (A : Table) (P L : IDs) (m : Nat → Fin 3) :
    total L (fun i => col A P i (m i)) = total P (hits (marks A m) L) := by
  have count (l : IDs) (p : Nat → Bool) :
      total l (fun i => if p i then 1 else 0) = l.countP p := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [total, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      omega
  have e := swap P L (fun i r => if marks A m r i then 1 else 0)
  simp only [count] at e
  exact e

theorem sparse (L : IDs) (f : Nat → Nat) :
    2 * L.length ≤ total L f + 2 * (L.filter fun i => decide (f i ≤ 1)).length := by
  induction L with
  | nil => simp [total]
  | cons x l ih =>
    by_cases hv : f x ≤ 1 <;> simp [total,hv] at ih ⊢ <;> omega

theorem two_hits (P : IDs) (f : Nat → Nat) (h : ∀ r ∈ P, f r ≤ 2) :
    total P f ≤ 2 * P.length := by
  induction P with
  | nil => simp [total]
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun r hr => h r (List.mem_cons_of_mem x hr))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at h2 ⊢
    omega

def outside (I : IDs) (j k : Nat) := (I.erase j).erase k

def thinCols (A : Table) (R I : IDs) (j k : Nat) : IDs :=
  let m := heavy A R
  let P := both A R j k (m j) (m k)
  (outside I j k).filter fun i => decide (col A P i (m i) ≤ 1)

/-- For each pair at least four other columns have heavy triple multiplicity ≤1. -/
theorem four (H : LocalNine A R I) (nd : I.Nodup) (len : I.length = 10)
    (sz : R.length = 40) (hj : j ∈ I) (hk : k ∈ I.erase j) :
    (both A R j k (heavy A R j) (heavy A R k)).length = 4 ∧
    4 ≤ (thinCols A R I j k).length := by
  let m := heavy A R
  let P := both A R j k (m j) (m k)
  let L := outside I j k
  have pk : P.length = 4 := by
    have eq := both_split A R j k (m j) (m k)
    rw [H.after_heavy nd sz hj hk, H.profile sz (nd.mem_erase_iff.mp hk).2] at eq
    simp only [m,↓reduceIte] at eq
    exact Nat.add_right_cancel (show P.length + 10 = 4 + 10 from eq)
  refine ⟨pk,?_⟩
  have small := two_hits P (hits (marks A m) L) (by
    intro r hr
    have mem : r ∈ R ∧ (A r j = m j ∧ A r k = m k) := by
      simpa [P,both] using hr
    have w := H.weight40 nd len sz m (fun _ _ => rfl) r mem.1
    rw [hit_erase (marks A m) _ r hj (beq_iff_eq.mpr mem.2.1),
        hit_erase (marks A m) _ r hk (beq_iff_eq.mpr mem.2.2)] at w
    unfold L outside
    omega)
  rw [← incidences, pk] at small
  have t := sparse L (fun i => col A P i (m i))
  have ll : L.length = 8 := by
    unfold L outside
    rw [List.length_erase_of_mem hk,List.length_erase_of_mem hj,len]
  change 4 ≤ (L.filter fun i => decide (col A P i (m i) ≤ 1)).length
  omega

theorem light_twice (P : IDs) (a : Fin 3) (n : P.length = 4) (h : col A P i a ≤ 1) :
    ∃ b, b ≠ a ∧ 2 ≤ col A P i b := by
  apply Classical.byContradiction
  intro no
  have cap (b : Fin 3) : col A P i b ≤ 1 := by
    by_cases e : b=a
    · rwa [e]
    have : ¬ 2 ≤ col A P i b := fun u => no ⟨b,e,u⟩
    omega
  have := cap 0
  have := cap 1
  have := cap 2
  have := col_sum A P i
  omega

theorem light_rare (S : IDs) (c : Fin 3) (n : S.length = 18) (h : 7 ≤ col A S k c) :
    ∃ b, b ≠ c ∧ 13 ≤ (dropAt A S k b).length := by
  apply Classical.byContradiction
  intro no
  have floor (b : Fin 3) : 6 ≤ col A S k b := by
    by_cases e : b=c
    · rw [e]; omega
    have : ¬ 13 ≤ (dropAt A S k b).length := fun u => no ⟨b,e,u⟩
    have := size_drop A S k b
    omega
  have := floor 0
  have := floor 1
  have := floor 2
  have := col_sum A S k
  have e : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases e with rfl|rfl|rfl <;> omega

def cut (A : Table) (R : IDs) (i j k : Nat) (a b c : Fin 3) :=
  dropAt A (dropAt A (dropAt A R i a) j b) k c

/-- With j,k fixed, a thin i permits light, heavy, light deletions.
The middle deletion is prescribed and either order of j,k works. -/
theorem light_heavy_light (H : LocalNine A R I) (nd : I.Nodup)
    (len : I.length = 10) (sz : R.length = 40) (hj : j ∈ I) (hk : k ∈ I.erase j)
    (hi : i ∈ thinCols A R I j k) :
    ∃ a c, a ≠ heavy A R i ∧ c ≠ heavy A R k ∧
      13 ≤ (cut A R i j k a (heavy A R j) c).length := by
  let m := heavy A R
  let P := both A R j k (m j) (m k)
  have low : i ∈ outside I j k ∧ col A P i (m i) ≤ 1 := by
    simpa only [thinCols,List.mem_filter,decide_eq_true_eq] using hi
  obtain ⟨ik,ij'⟩ := (nd.erase j).mem_erase_iff.mp low.1
  obtain ⟨ij,hi'⟩ := nd.mem_erase_iff.mp ij'
  obtain ⟨a,ha,twice⟩ := light_twice P (m i) (four H nd len sz hj hk).1 low.2
  let S := dropAt A R i a
  let T := dropAt A S j (m j)
  have s27 : S.length = 27 := by
    have v := H.profile sz hi' a
    change a ≠ heavy A R i at ha
    simp [ha] at v
    have := size_drop A R i a
    unfold S
    omega
  have freq := H.flat i hi' a s27
  have cj : col A S j (m j) = 9 := freq j (nd.mem_erase_iff.mpr ⟨Ne.symm ij,hj⟩) _
  have ck : col A S k (m k) = 9 :=
    freq k (nd.mem_erase_iff.mpr ⟨Ne.symm ik,(nd.mem_erase_iff.mp hk).2⟩) _
  have t18 : T.length = 18 := by
    have := size_drop A S j (m j)
    unfold T
    omega
  have tk : 7 ≤ col A T k (m k) := by
    have e := both_split A S j k (m j) (m k)
    rw [ck, show both A S j k (m j) (m k) = dropAt A P i a from
      exchange A R i j k a (m j) (m k)] at e
    have := size_drop A P i a
    have pk : P.length = 4 := (four H nd len sz hj hk).1
    unfold T
    omega
  obtain ⟨c,hc,large⟩ := light_rare T (m k) t18 tk
  exact ⟨a,c,ha,hc,large⟩

/-- An unconditional split. All 45 pairs in the second case have at least
four distinct choices of the third coordinate. -/
theorem split40 (nd : I.Nodup) (len : I.length = 10) (sz : R.length = 40) :
    LargePair A R I ∨ ∀ j ∈ I, ∀ k ∈ I.erase j,
      ∃ L : IDs, L.Nodup ∧ L.length ≥ 4 ∧ ∀ i ∈ L, i ∈ outside I j k ∧
        ∃ a c, a ≠ heavy A R i ∧ c ≠ heavy A R k ∧
          13 ≤ (cut A R i j k a (heavy A R j) c).length := by
  by_cases big : LargePair A R I
  · exact .inl big
  right
  have H := local_of_pairs len big
  intro j hj k hk
  refine ⟨thinCols A R I j k, ((nd.erase j).erase k).sublist List.filter_sublist,
    (four H nd len sz hj hk).2, ?_⟩
  intro i hi
  exact ⟨(List.mem_filter.mp hi).1,light_heavy_light H nd len sz hj hk hi⟩

theorem third (S : IDs) (i : Nat) (sz : 19 ≤ S.length) :
    ∃ a, 13 ≤ (dropAt A S i a).length := by
  apply Classical.byContradiction
  intro no
  have h (a : Fin 3) : S.length ≤ 12 + col A S i a := by
    have : ¬ 13 ≤ (dropAt A S i a).length := fun u => no ⟨a,u⟩
    have := size_drop A S i a
    omega
  have := h 0
  have := h 1
  have := h 2
  have := col_sum A S i
  omega

/-- The three shortenings are on actual rows of the original code.
In particular they preserve separation, with seven surviving columns. -/
theorem seed13 (C : Code A R I) (len : I.length = 10) (sz : R.length = 40) :
    ∃ j ∈ I, ∃ k ∈ I.erase j, ∃ i ∈ outside I j k, ∃ a b c,
      13 ≤ (cut A R j k i b c a).length ∧ ((outside I j k).erase i).length = 7 ∧
      Code A (cut A R j k i b c a) ((outside I j k).erase i) := by
  have out (j : Nat) (hj : j ∈ I) (k : Nat) (hk : k ∈ I.erase j) :
      (outside I j k).length = 8 := by
    unfold outside
    rw [List.length_erase_of_mem hk,List.length_erase_of_mem hj,len]
  have ex : ∃ j ∈ I, ∃ k ∈ I.erase j, ∃ i ∈ outside I j k, ∃ a b c,
      13 ≤ (cut A R j k i b c a).length := by
    rcases split40 (A:=A) C.cols len sz with ⟨j,hj,k,hk,b,c,big⟩|many
    · obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos
        (show 0 < (outside I j k).length by rw [out j hj k hk]; decide)
      obtain ⟨a,ha⟩ := third _ i (A:=A) big
      exact ⟨j,hj,k,hk,i,hi,a,b,c,ha⟩
    · obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (show 0 < I.length by omega)
      obtain ⟨k,hk⟩ := List.exists_mem_of_length_pos
        (show 0 < (I.erase j).length by rw [List.length_erase_of_mem hj,len]; decide)
      obtain ⟨L,_,size,good⟩ := many j hj k hk
      obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
      obtain ⟨outer,a,c,_,_,large⟩ := good i hi
      refine ⟨j,hj,k,hk,i,outer,a,heavy A R j,c,?_⟩
      unfold cut at large ⊢
      rw [commute A R i j, commute A (dropAt A R j _) i k] at large
      exact large
  obtain ⟨j,hj,k,hk,i,hi,a,b,c,h⟩ := ex
  refine ⟨j,hj,k,hk,i,hi,a,b,c,h,?_,?_⟩
  · rw [List.length_erase_of_mem hi,out j hj k hk]
  · exact shorten (i:=i) (shorten (i:=k) (shorten (i:=j) C b) c) a

#print axioms four
#print axioms light_heavy_light
#print axioms split40
#print axioms seed13
end Atlas.Tri
