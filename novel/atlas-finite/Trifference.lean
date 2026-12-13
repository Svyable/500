import Shortening

namespace Atlas.Tri
open Rect
variable {A : Table} {R I : IDs} {i j : Nat}

theorem miss_row (A : Table) (m : Nat → Fin 3) (I : IDs) (r : Nat)
    (h : A r i ≠ m i) :
    hits (marks A m) I r = hits (marks A m) (I.erase i) r := by
  induction I with
  | nil => rfl
  | cons x l ih =>
    by_cases e : x = i
    · subst x; simp [hits, marks, h]
    · simp [hits, e, List.countP_cons] at ih ⊢; omega

theorem miss_total (A : Table) (R I : IDs) (m : Nat → Fin 3) (i : Nat) :
    total (miss (marks A m) R i) (hits (marks A m) I) =
    total (dropAt A R i (m i)) (hits (marks A m) (I.erase i)) := by
  change total (dropAt A R i (m i)) _ = _
  apply same
  intro r hr
  exact miss_row A m I r (bne_iff_ne.mp (List.mem_filter.mp hr).2)

theorem LocalNine.weight40 (K : LocalNine A R I) (nd : I.Nodup) (len : I.length = 10) (sz : R.length = 40)
    (m : Nat → Fin 3) (hm : ∀ i ∈ I, m i = heavy A R i) :
    ∀ r ∈ R, hits (marks A m) I r = 3 ∨ hits (marks A m) I r = 4 := by
  have first := sum_hits (marks A m) R I 14 (by
    intro i hi
    change col A R i (m i) = _
    rw [K.profile sz hi, hm i hi]; simp)
  have second := sum_sq (marks A m) R I 90 (by
    intro i hi
    rw [miss_total]
    have h := sum_hits (marks A m) (dropAt A R i (m i)) (I.erase i) 10 (by
      intro j hj
      change col A (dropAt A R i (m i)) j (m j) = _
      rw [hm i hi, K.after_heavy nd sz hi hj, hm j (nd.mem_erase_iff.mp hj).2]; simp)
    rw [List.length_erase_of_mem hi,len] at h
    exact h)
  apply rigid
  rw [len] at first second
  omega

theorem weight40 (K : Nine) (C : Code A R I) (len : I.length = 10) (sz : R.length = 40)
    (m : Nat → Fin 3) (hm : ∀ i ∈ I, m i = heavy A R i) :
    ∀ r ∈ R, hits (marks A m) I r = 3 ∨ hits (marks A m) I r = 4 := by
  exact (K.localize C len).weight40 C.cols len sz m hm

theorem uniform60 (K : Nine) (C : Code A R I) (len : I.length = 11) (sz : R.length = 60)
    (hi : i ∈ I) (a : Fin 3) : col A R i a = 20 := by
  have f := floor_col (next K.bound) C len hi
  have s := col_sum A R i
  have h0 := f 0
  have h1 := f 1
  have h2 := f 2
  have e : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases e with rfl|rfl|rfl <;> omega

theorem forty (K : Nine) (C : Code A R I) (len : I.length = 11) (sz : R.length = 60)
    (hi : i ∈ I) (a : Fin 3) : (dropAt A R i a).length = 40 := by
  have := uniform60 K C len sz hi a
  have := size_drop A R i a
  omega

/-- Partner relation is symmetric by counting the twice-shortened rows. -/
theorem partner (K : Nine) (C : Code A R I) (len : I.length = 11) (sz : R.length = 60)
    (hi : i ∈ I) (hj : j ∈ I) (ne : j ≠ i) (a b : Fin 3)
    (hb : b = heavy A (dropAt A R i a) j) :
    a = heavy A (dropAt A R j b) i := by
  have p := profile K (shorten (i:=i) C a) (by rw [List.length_erase_of_mem hi,len])
    (forty K C len sz hi a) (C.cols.mem_erase_iff.mpr ⟨ne,hj⟩) b
  have q := profile K (shorten (i:=j) C b) (by rw [List.length_erase_of_mem hj,len])
    (forty K C len sz hj b) (C.cols.mem_erase_iff.mpr ⟨Ne.symm ne,hi⟩) a
  rw [hb] at p
  simp only [↓reduceIte] at p
  have u := size_drop A (dropAt A R i a) j b
  have v := size_drop A (dropAt A R j b) i a
  rw [commute] at u
  have s := forty K C len sz hi a
  have t := forty K C len sz hj b
  rw [← hb] at p
  split at q <;> omega

/-- The unique frequency ten after both deletions synchronizes all marks. -/
theorem synchronize (K : Nine) (C : Code A R I) (len : I.length = 11) (sz : R.length = 60) :
    ∃ m : Nat → Fin 3, ∀ i ∈ I, ∀ j ∈ I.erase i, m j = heavy A (dropAt A R i (m i)) j := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (show 0 < I.length by omega)
  let m : Nat → Fin 3 := fun j => if j = t then 0 else heavy A (dropAt A R t 0) j
  have mt : m t = 0 := by simp [m]
  have other (k : Nat) (h : k ≠ t) : m k = heavy A (dropAt A R t 0) k := by simp [m,h]
  refine ⟨m, ?_⟩
  intro i hi j hj
  obtain ⟨ji,hj'⟩ := C.cols.mem_erase_iff.mp hj
  by_cases it : i = t
  · subst i; rw [mt]; exact other j ji
  have sym := partner K C len sz ht hi it 0 (m i) (other i it)
  by_cases jt : j = t
  · subst j; rw [mt]; exact sym
  have tij := C.cols.mem_erase_iff.mpr ⟨it,hi⟩
  have ijt := C.cols.mem_erase_iff.mpr ⟨Ne.symm it,ht⟩
  have h1 := after_heavy K (shorten (i:=t) C 0) (by rw [List.length_erase_of_mem ht,len])
    (forty K C len sz ht 0) tij ((C.cols.erase t).mem_erase_iff.mpr ⟨ji,
      C.cols.mem_erase_iff.mpr ⟨jt,hj'⟩⟩) (m j)
  have h2 := after_heavy K (shorten (i:=i) C (m i)) (by rw [List.length_erase_of_mem hi,len])
    (forty K C len sz hi (m i)) ijt ((C.cols.erase i).mem_erase_iff.mpr ⟨jt,hj⟩) (m j)
  rw [← other i it, ← other j jt, commute] at h1
  rw [← sym] at h2
  simp only [↓reduceIte] at h1
  split at h2 <;> omega

theorem upper11 (K : Nine) : Upper 11 59 := by
  intro A R I C len
  have ub : R.length ≤ 60 := next (next K.bound) C len
  by_cases sz : R.length = 60
  · obtain ⟨m,sync⟩ := synchronize K C len sz
    have first := sum_hits (marks A m) R I 20 (fun i hi => uniform60 K C len sz hi (m i))
    have second := sum_sq (marks A m) R I 140 (by
      intro i hi
      rw [miss_total]
      have h := sum_hits (marks A m) (dropAt A R i (m i)) (I.erase i) 14 (by
        intro j hj
        change col A (dropAt A R i (m i)) j (m j) = _
        rw [profile K (shorten C (m i)) (by rw [List.length_erase_of_mem hi,len])
          (forty K C len sz hi (m i)) hj, sync i hi j hj]; simp)
      rw [List.length_erase_of_mem hi,len] at h
      exact h)
    have residue := mod56 R (hits (marks A m) I) (by
      intro r hr
      by_cases all : ∀ i ∈ I, A r i = m i
      · right; right; rw [← len]; exact List.countP_eq_length.mpr fun i hi => beq_iff_eq.mpr (all i hi)
      have ex : ∃ i ∈ I, A r i ≠ m i := by
        apply Classical.byContradiction
        intro no
        exact all fun i hi => Classical.byContradiction fun ne => no ⟨i,hi,ne⟩
      obtain ⟨i,hi,ne⟩ := ex
      have w := weight40 K (shorten (i:=i) C (m i)) (by rw [List.length_erase_of_mem hi,len])
        (forty K C len sz hi (m i)) m (sync i hi) r (List.mem_filter.mpr ⟨hr,bne_iff_ne.mpr ne⟩)
      rw [miss_row A m I r ne]
      exact w.imp_right Or.inl)
    rw [len] at first second
    omega
  omega

theorem upper12 (K : Nine) : Upper 12 88 := next (upper11 K)

#print axioms weight40
#print axioms synchronize
#print axioms upper11
#print axioms upper12
end Atlas.Tri
