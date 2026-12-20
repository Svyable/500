import Std

namespace Ryser

abbrev Square (n : Nat) := Fin n → Fin n → Fin n
variable {n : Nat} (L : Square n)

def Latin : Prop :=
  (∀ i, ((List.finRange n).map (L i)).Perm (List.finRange n)) ∧
  (∀ j, ((List.finRange n).map (fun i => L i j)).Perm (List.finRange n))

/-- Columns in increasing row order. -/
def Transversal (cs : List (Fin n)) : Prop :=
  cs.Perm (List.finRange n) ∧
  (List.zipWith L (List.finRange n) cs).Perm (List.finRange n)

private theorem full {xs ys : List (Fin n)} (h : xs.Nodup) (sub : xs ⊆ ys)
    (len : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => simp [List.eq_nil_of_length_eq_zero len.symm]
  | cons x xs ih =>
    obtain ⟨hne, hd⟩ := List.nodup_cons.mp h
    have hx : x ∈ ys := sub (by simp)
    apply List.Perm.trans _ (List.perm_cons_erase hx).symm
    apply List.Perm.cons
    apply ih hd
    · intro y hy
      exact (List.mem_erase_of_ne (by rintro rfl; contradiction)).mpr
        (sub (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem hx, ← len]
      simp

private theorem complement (c : Fin n → Bool) (xs : List (Fin n)) :
    xs.countP c + xs.countP (fun i => !c i) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : c x <;> simp [h] <;> omega

/-- Each symbol can have a different two-colouring. Only off-diagonal
    occurrences have to connect opposite colours. -/
def BipartiteSymbols : Prop :=
  ∀ s, ∃ c : Fin n → Bool, ∀ i j, L i j = s → i ≠ j → c j = !c i

theorem odd_diagonal (odd : n % 2 = 1) (lat : Latin L) (hb : BipartiteSymbols L) :
    Transversal L (List.finRange n) := by
  refine ⟨.refl _, ?_⟩
  rw [List.zipWith_self]
  apply List.Perm.symm
  apply full (List.nodup_finRange n) _ (by simp)
  intro s _
  obtain ⟨c, hc⟩ := hb s
  have row (i : Fin n) : ∃ j, L i j = s := by
    obtain ⟨j, _, hj⟩ := List.mem_map.mp ((lat.1 i).symm.subset (List.mem_finRange s))
    exact ⟨j, hj⟩
  let p := fun i => (row i).choose
  have hp (i) : L i (p i) = s := (row i).choose_spec
  have perm : (List.finRange n).Perm ((List.finRange n).map p) := by
    apply full (List.nodup_finRange n) _ (by simp)
    intro j _
    obtain ⟨i, hi, hij⟩ := List.mem_map.mp ((lat.2 j).symm.subset (List.mem_finRange s))
    refine List.mem_map.mpr ⟨i, hi, ?_⟩
    have nd := (lat.1 i).symm.nodup (List.nodup_finRange n)
    exact Fin.ext (nd.eq_of_getElem_eq (i := (p i).val) (j := j.val)
      (by simp) (by simp) (by simp [hp, hij]))
  apply Classical.byContradiction
  intro miss
  have flip : c ∘ p = fun i => !c i := by
    funext i
    apply hc i _ (hp i)
    intro e
    exact miss (List.mem_map.mpr ⟨i, List.mem_finRange i, (congrArg (L i) e).trans (hp i)⟩)
  have eq := perm.countP_eq c
  rw [List.countP_map, flip] at eq
  have tot := complement c (List.finRange n)
  rw [List.length_finRange] at tot
  omega

/-- Grow a partial transversal by prepending one row. -/
def search : List (Fin n) → List (List (Fin n))
  | [] => [[]]
  | i :: rows => (search rows).flatMap fun cs =>
      ((List.finRange n).filter fun j =>
        !(cs.contains j) && !((List.zipWith L rows cs).contains (L i j))).map
          fun j => j :: cs

theorem partial_iff (rs cs : List (Fin n)) :
    cs ∈ search L rs ↔ cs.length = rs.length ∧ cs.Nodup ∧
      (List.zipWith L rs cs).Nodup := by
  induction rs generalizing cs with
  | nil => cases cs <;> simp [search]
  | cons i rs ih =>
    cases cs with
    | nil => simp [search]
    | cons j cs =>
      simp [search, ih, List.nodup_cons]
      grind

theorem exhaustive (cs : List (Fin n)) :
    cs ∈ search L (List.finRange n) ↔ Transversal L cs := by
  rw [partial_iff]
  constructor
  · rintro ⟨len, hc, hs⟩
    exact ⟨full hc (fun _ _ => List.mem_finRange _) len,
      full hs (fun _ _ => List.mem_finRange _) (by rw [List.length_zipWith, len, Nat.min_self])⟩
  · rintro ⟨hc, hs⟩
    exact ⟨hc.length_eq, hc.symm.nodup (List.nodup_finRange n),
      hs.symm.nodup (List.nodup_finRange n)⟩

def HasCount (k : Nat) : Prop :=
  ∃ ts : List (List (Fin n)), ts.Nodup ∧ ts.length = k ∧
    ∀ cs, cs ∈ ts ↔ Transversal L cs

def seven : Square 7 := fun i j =>
  let rows : Vector (Vector (Fin 7) 7) 7 := #v[
    #v[0,1,2,3,4,5,6], #v[4,3,0,5,2,6,1], #v[3,0,4,1,6,2,5],
    #v[5,4,6,0,3,1,2], #v[1,6,5,2,0,4,3], #v[2,5,3,6,1,0,4],
    #v[6,2,1,4,5,3,0]]
  (rows.get i).get j

set_option maxHeartbeats 4000000 in
theorem exact_seven : Latin seven ∧ HasCount seven 28 := by
  constructor
  · unfold Latin
    decide +kernel
  · refine ⟨search seven (List.finRange 7), ?_, ?_, exhaustive seven⟩ <;> decide +kernel

def ParityConjecture : Prop :=
  ∀ (m : Nat) (A : Square m) (k : Nat), Latin A → HasCount A k → k % 2 = m % 2

theorem parity_false : ¬ ParityConjecture := by
  intro h
  have := h 7 seven 28 exact_seven.1 exact_seven.2
  contradiction

end Ryser

namespace Ryser

/-- Transport the diagonal proof back along an arbitrary column ordering. -/
theorem odd_reordered {n : Nat} (L : Square n) (odd : n % 2 = 1) (lat : Latin L)
    (p : Fin n → Fin n) (perm : ((List.finRange n).map p).Perm (List.finRange n))
    (hb : BipartiteSymbols (fun i j => L i (p j))) :
    Transversal L ((List.finRange n).map p) := by
  have hl : Latin (fun i j => L i (p j)) := by
    refine ⟨fun i => ?_, fun j => lat.2 (p j)⟩
    simpa [List.map_map, Function.comp_def] using (perm.map (L i)).trans (lat.1 i)
  refine ⟨perm, ?_⟩
  rw [List.zipWith_map_right]
  exact (odd_diagonal _ odd hl hb).2

def order7 (i : Fin 7) : Fin 7 := (#v[0,3,2,6,1,4,5] : Vector (Fin 7) 7).get i

private def colour (s i : Fin 7) : Bool :=
  let masks : Vector Nat 7 := #v[44,28,52,14,50,88,104]
  (masks.get s).testBit i.val

/-- The same square passes the positive test, even though the parity test fails. -/
theorem seven_witness : Transversal seven ((List.finRange 7).map order7) := by
  apply odd_reordered seven (by decide) exact_seven.1 order7 (by decide +kernel)
  have h : ∀ s i j, seven i (order7 j) = s → i ≠ j → colour s j = !colour s i := by
    decide +kernel
  exact fun s => ⟨colour s, h s⟩

end Ryser
