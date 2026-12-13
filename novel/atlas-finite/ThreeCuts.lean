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
    · subst x; simp [hits,List.countP_cons,v]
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
    rw [hit_erase _ _ _ hj (beq_iff_eq.mpr mem.2.1),
        hit_erase _ _ _ hk (beq_iff_eq.mpr mem.2.2)] at w
    unfold L outside
    omega)
  rw [← incidences, pk] at small
  have t := sparse L (fun i => col A P i (m i))
  have ll : L.length = 8 := by
    unfold L outside
    rw [List.length_erase_of_mem hk,List.length_erase_of_mem hj,len]
  change 4 ≤ (L.filter fun i => decide (col A P i (m i) ≤ 1)).length
  omega

#print axioms four
end Atlas.Tri
