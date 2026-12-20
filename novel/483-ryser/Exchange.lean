import Ryser

namespace Ryser.Exchange
variable {n : Nat}
abbrev Order (n : Nat) := Fin n → Fin n
def cols (p : Order n) := (List.finRange n).map p
def Valid (p : Order n) := (cols p).Perm (List.finRange n)
def diag (L : Square n) (p : Order n) := (List.finRange n).map fun i => L i (p i)
def holes (L : Square n) (p : Order n) :=
  (List.finRange n).filter fun s => !(diag L p).contains s

def swap (p : Order n) (i j k : Fin n) :=
  if k = i then p j else if k = j then p i else p k

theorem inj {f : Order n} (h : Valid f) {i j : Fin n}
    (e : f i = f j) : i = j := by
  have nd := h.symm.nodup (List.nodup_finRange n)
  unfold cols at nd
  exact Fin.ext (nd.eq_of_getElem_eq (i := i.val) (j := j.val)
    (by simp) (by simp) (by simpa using e))

theorem diag_perm {L : Square n} {p : Order n} :
    Transversal L (cols p) ↔ Valid p ∧ (diag L p).Perm (List.finRange n) := by
  unfold Transversal Valid diag cols
  rw [List.zipWith_map_right, List.zipWith_self]

theorem mem_holes {L : Square n} {p : Order n} {s : Fin n} :
    s ∈ holes L p ↔ s ∉ diag L p := by simp [holes]

theorem clear {L : Square n} {p : Order n} (h : Transversal L (cols p)) :
    (holes L p).length = 0 := by
  have hd := (diag_perm.mp h).2
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hs
  exact mem_holes.mp hs (hd.symm.subset (List.mem_finRange s))

/-- A last swap must fill exactly two holes. The crossed cells can
    contain neither of the two diagonal symbols in their rectangle. -/
theorem last_swap {L : Square n} (lat : Latin L) {p : Order n} (v : Valid p)
    {i j : Fin n} (ne : i ≠ j) (t : Transversal L (cols (swap p i j))) :
    (holes L p).Perm [L i (p j), L j (p i)] := by
  have hd := (diag_perm.mp t).2
  have hi : Valid (fun k => L k (swap p i j k)) := hd
  have a : swap p i j i = p j := by simp [swap]
  have b : swap p i j j = p i := by simp [swap, ne.symm]
  have diff : L i (p j) ≠ L j (p i) := by
    rw [← a, ← b]
    exact fun e => ne (inj hi e)
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
    (by simp [diff])).mpr
  intro s
  change s ∈ holes L p ↔ _
  rw [mem_holes]
  constructor
  · intro miss
    obtain ⟨k, hk, e⟩ := List.mem_map.mp (hd.symm.subset (List.mem_finRange s))
    by_cases ki : k = i
    · subst k; simp [← e, a]
    by_cases kj : k = j
    · subst k; simp [← e, b]
    exact False.elim (miss (List.mem_map.mpr ⟨k, hk, by simpa [swap, ki, kj] using e⟩))
  · intro hs old
    obtain ⟨k, _, e⟩ := List.mem_map.mp old
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · by_cases ki : k = i
      · subst k; exact ne (inj v (inj (lat.1 i) e))
      by_cases kj : k = j
      · subst k; exact ne (inj (lat.2 (p j)) e.symm)
      exact ki (inj hi (by simpa [swap, ki, kj] using e))
    · by_cases ki : k = i
      · subst k; exact ne (inj (lat.2 (p i)) e)
      by_cases kj : k = j
      · subst k; exact ne (inj v (inj (lat.1 j) e.symm))
      exact kj (inj hi (by simpa [swap, ki, kj, ne.symm] using e))

/-- Nonincreasing hole count. The missing symbols themselves may change. -/
inductive Walk (L : Square n) (p : Order n) : Order n → Prop
  | start : Walk L p p
  | step {q : Order n} (prev : Walk L p q) (v : Valid q) (i j : Fin n) (ne : i ≠ j)
      (ok : (holes L (swap q i j)).length ≤ (holes L q).length) :
      Walk L p (swap q i j)

theorem trapped {L : Square n} (lat : Latin L) {p q : Order n}
    (one : (holes L p).length = 1) (w : Walk L p q) :
    (holes L q).length ≤ 1 ∧ ¬ Transversal L (cols q) := by
  induction w with
  | start => exact ⟨by omega, fun t => by have := clear t; omega⟩
  | step _ v i j ne ok ih =>
    refine ⟨Nat.le_trans ok ih.1, fun t => ?_⟩
    have two := (last_swap lat v ne t).length_eq
    simp only [List.length_cons, List.length_nil] at two
    omega

def five : Square 5 := fun i j =>
  let rows : Vector (Vector (Fin 5) 5) 5 := #v[
    #v[0,1,2,3,4], #v[1,0,3,4,2], #v[2,3,4,0,1],
    #v[3,4,1,2,0], #v[4,2,0,1,3]]
  (rows.get i).get j

theorem five_trap :
    Latin five ∧ Valid (id : Order 5) ∧ holes five id = [1] ∧
    ∀ q, Walk five id q → ¬ Transversal five (cols q) := by
  have lat : Latin five := by unfold Latin; decide +kernel
  have h : holes five id = [1] := by decide +kernel
  exact ⟨lat, by unfold Valid; decide, h, fun _ w => (trapped lat (by rw [h]; rfl) w).2⟩

/-- The optimal peak deficit is two. The missing symbol first changes,
    then the walk deliberately gives up one more symbol. -/
theorem escape :
    let p : Order 5 := swap id 0 1
    let q := swap p 0 2
    holes five p = [0] ∧ holes five q = [0,4] ∧
    Transversal five (cols (swap q 0 4)) := by
  dsimp only
  unfold Transversal
  decide +kernel

theorem reordered {L : Square n} (lat : Latin L) {p : Order n} (v : Valid p) :
    Latin (fun i j => L i (p j)) := by
  refine ⟨fun i => ?_, fun j => lat.2 (p j)⟩
  unfold Valid cols at v
  simpa [List.map_map, Function.comp_def] using (v.map (L i)).trans (lat.1 i)

private theorem three_check :
    ∀ a b c : Fin 3, [a,b,c].Perm [0,1,2] →
    ∀ d e f : Fin 3, [d,e,f].Perm [0,1,2] →
    ∀ g h k : Fin 3, [g,h,k].Perm [0,1,2] →
    [a,d,g].Perm [0,1,2] → [b,e,h].Perm [0,1,2] → [c,f,k].Perm [0,1,2] →
    [a,e,k].Perm [0,1,2] ∨ [b,d,k].Perm [0,1,2] := by decide +kernel

/-- Every smaller odd instance needs at most one exchange, even with
    the original support required to survive. -/
theorem smaller {L : Square n} (odd : n % 2 = 1) (small : n < 5) (lat : Latin L)
    {p : Order n} (v : Valid p) :
    ∃ q, Walk L p q ∧ Transversal L (cols q) := by
  have h := reordered lat v
  have hn : n = 1 ∨ n = 3 := by omega
  rcases hn with rfl | rfl
  · refine ⟨p, .start, diag_perm.mpr ⟨v, ?_⟩⟩
    exact h.1 0
  · have t := three_check (L 0 (p 0)) (L 0 (p 1)) (L 0 (p 2)) (h.1 0)
      (L 1 (p 0)) (L 1 (p 1)) (L 1 (p 2)) (h.1 1)
      (L 2 (p 0)) (L 2 (p 1)) (L 2 (p 2)) (h.1 2) (h.2 0) (h.2 1) (h.2 2)
    rcases t with a | b
    · exact ⟨p, .start, diag_perm.mpr ⟨v, a⟩⟩
    · have tr : Transversal L (cols (swap p 0 1)) :=
        diag_perm.mpr ⟨(List.Perm.swap (p 0) (p 1) [p 2]).trans v, b⟩
      exact ⟨_, .step .start v 0 1 (by decide) (by rw [clear tr]; omega), tr⟩

def moved (p : Order n) := (List.finRange n).countP fun i => p i != i

private def order5 (a b c d e : Fin 5) (i : Fin 5) : Fin 5 :=
  (#v[a,b,c,d,e] : Vector (Fin 5) 5).get i

set_option maxHeartbeats 6000000 in
private theorem four_check :
    ∀ a b c d e : Fin 5, [a,b,c,d,e].Perm [0,1,2,3,4] →
      let q := order5 a b c d e
      moved q ≤ 3 → (∀ s : Fin 5, s ∈ diag five id → s ∈ diag five q) →
      ∀ i : Fin 5, q i = i := by decide +kernel

theorem four_required (q : Order 5) (v : Valid q) (few : moved q ≤ 3)
    (keep : diag five id ⊆ diag five q) : q = id := by
  have eq : order5 (q 0) (q 1) (q 2) (q 3) (q 4) = q := by
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  have h := four_check (q 0) (q 1) (q 2) (q 3) (q 4) v
  dsimp only at h
  rw [eq] at h
  exact funext (h few (fun _ hmem => keep hmem))

theorem four_suffice :
    ∃ q : Order 5, moved q = 4 ∧ Transversal five (cols q) := by
  refine ⟨order5 4 0 1 3 2, ?_⟩
  unfold Transversal
  decide +kernel

def hard : Square 7 := fun i j =>
  let rows : Vector (Vector (Fin 7) 7) 7 := #v[
    #v[0,1,2,3,4,5,6], #v[1,4,6,5,3,2,0], #v[2,3,1,4,0,6,5],
    #v[4,0,5,2,6,3,1], #v[3,5,4,6,1,0,2], #v[5,6,0,1,2,4,3],
    #v[6,2,3,0,5,1,4]]
  (rows.get i).get j

def Triangle (A : Square 7) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ A i j = A j k ∧ A j k = A k i

private def atCols (cs : List (Fin 7)) : Square 7 :=
  fun i j => hard i (cs[j.val]?.getD 0)

set_option maxHeartbeats 8000000 in
private theorem triangle_check :
    ∀ cs ∈ search hard (List.finRange 7), Triangle (atCols cs) := by
  unfold Triangle
  decide +kernel

theorem unavoidable {p : Order 7} (t : Transversal hard (cols p)) :
    Triangle (fun i j => hard i (p j)) := by
  have h := triangle_check _ ((exhaustive hard _).mpr t)
  have eq : atCols (cols p) = (fun i j => hard i (p j)) := by
    funext i j
    simp [atCols, cols]
  rw [eq] at h
  exact h

theorem no_bipartite_order :
    Latin hard ∧ (∃ cs, Transversal hard cs) ∧
    ∀ p : Order 7, Valid p → ¬ BipartiteSymbols (fun i j => hard i (p j)) := by
  have lat : Latin hard := by unfold Latin; decide +kernel
  refine ⟨lat, ⟨[0,4,3,2,6,1,5], by unfold Transversal; decide +kernel⟩, ?_⟩
  intro p v hb
  obtain ⟨i,j,k,ij,jk,ki,e,f⟩ := unavoidable (odd_reordered hard (by decide) lat p v hb)
  obtain ⟨c,h⟩ := hb (hard j (p k))
  have a := h i j e ij
  have b := h j k rfl jk
  have d := h k i f.symm ki
  cases x : c i <;> simp_all

end Ryser.Exchange

namespace Ryser.Exchange

def other : Order 5 := swap id 0 1

private theorem exits :
    (∀ i j : Fin 5, i ≠ j → (holes five (swap id i j)).length ≤ 1 →
      ∀ k, swap id i j k = other k) ∧
    (∀ i j : Fin 5, i ≠ j → (holes five (swap other i j)).length ≤ 1 →
      ∀ k, swap other i j k = k) := by decide +kernel

theorem two_states (q : Order 5) : Walk five id q ↔ q = id ∨ q = other := by
  constructor
  · intro w
    induction w with
    | start => exact .inl rfl
    | step _ _ i j ne ok ih =>
      rcases ih with rfl | rfl
      · exact .inr (funext (exits.1 i j ne (Nat.le_trans ok (by decide +kernel))))
      · exact .inl (funext (exits.2 i j ne (Nat.le_trans ok (by decide +kernel))))
  · rintro (rfl | rfl)
    · exact .start
    · exact .step .start five_trap.2.1 0 1 (by decide) (by decide +kernel)

/-- Includes zero and one swap by allowing a pair of equal indices. -/
theorem two_insufficient : ∀ a b c d : Fin 5,
    ¬ Transversal five (cols (swap (swap id a b) c d)) := by
  unfold Transversal
  decide +kernel

end Ryser.Exchange
