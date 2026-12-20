import Borrow
namespace Ryser.Exchange
variable {n : Nat} {L : Square n} {p t : Order n} {s i j k : Fin n}

/-- At least one of the two old symbols has another copy, possibly
    at the other endpoint. -/
def Spare (L : Square n) (p : Order n) (i j : Fin n) :=
  ∃ x y, (x = i ∨ x = j) ∧ y ≠ x ∧ sym L p x = sym L p y

private theorem survives {x : Fin n} (xi : x ≠ i) (xj : x ≠ j) :
    sym L p x ∈ diag L (swap p i j) := by
  simpa [sym,swap,xi,xj] using present L (swap p i j) x

/-- A direct installation touching a repeated symbol costs no net hole,
    including when both swapped rows carry the same symbol. -/
theorem spare_install (f : Fix L p t s i j) (sp : Spare L p i j) :
    (holes L (swap p i j)).length ≤ (holes L p).length := by
  obtain ⟨x,y,hx,hy,e⟩ := sp
  let z := if x = i then j else i
  have sides : (x = i ∧ z = j) ∨ (x = j ∧ z = i) := by
    unfold z
    have := f.ne
    split <;> grind
  have sub : holes L (swap p i j) ⊆ sym L p z :: (holes L p).erase s := by
    intro a ha
    rcases f.loss ha with m | h
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne m.2).mpr m.1)
    apply List.mem_cons.mpr
    left
    by_cases yz : y = z
    · grind
    have yi : y ≠ i := by grind
    have yj : y ≠ j := by grind
    have miss := mem_holes.mp ha
    have keep : sym L p y ∈ diag L (swap p i j) := survives yi yj
    grind
  have b := (hdnd L _).length_le_of_subset sub
  have m := (List.perm_cons_erase f.miss).length_eq
  simp only [List.length_cons] at b m
  omega

theorem spare_seven (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) (near : (diff p t).length ≤ 7)
    (f : Fix L p t s i j) (sp : Spare L p i j) : Repair L p 6 := by
  have cap := spare_install f sp
  have dec := less f.left f.right f.src
  refine .step v (by omega) i j f.ne ?_
  by_cases z : (holes L (swap p i j)).length = 0
  · exact .done (all_hit (swap_valid v i j) z)
  exact radius_six (swap_valid v i j) tr (by omega) (by omega)

/-- Any direct installation that fails at two holes must use two
    singleton rows. Read the implication at either endpoint. -/
theorem singleton_barrier (f : Fix L p t s i j) (cap : (holes L p).length ≤ 2)
    (blocked : ¬ (holes L (swap p i j)).length ≤ 2) :
    ∀ x y, (x = i ∨ x = j) → sym L p x = sym L p y → y = x := by
  intro x y side e
  apply Classical.byContradiction
  intro ne
  exact blocked (Nat.le_trans (spare_install f ⟨x,y,side,ne,e⟩) cap)

def Neighbor (p t : Order n) (i j k : Fin n) :=
  k ≠ i ∧ k ≠ j ∧ (p k = t j ∨ p i = t k)

/-- After the first installation the remaining endpoint is j. The next
    swap either supplies j from k or uses j to supply k. -/
private theorem next_drop (v : Valid p) (vt : Valid t) (f : Fix L p t s i j)
    (edge : Neighbor p t i j k) :
    (diff (swap (swap p i j) j k) t).length < (diff (swap p i j) t).length := by
  obtain ⟨ki,kj,e⟩ := edge
  have src : swap p i j j = p i := by simp [swap, f.ne.symm]
  have sk : swap p i j k = p k := by simp [swap,ki,kj]
  have a : j ∈ diff (swap p i j) t := by
    rw [in_diff,src]
    intro eq
    rcases e with h|h
    · exact ki (inj v (h.trans eq.symm))
    · exact kj (inj vt (h.symm.trans eq))
  have b : k ∈ diff (swap p i j) t := by
    rw [in_diff,sk]
    intro eq
    rcases e with h|h
    · exact kj (inj vt (eq.symm.trans h))
    · exact ki (inj v (eq.trans h.symm))
  rcases e with h|h
  · exact less a b (sk.trans h)
  have rev : swap (swap p i j) j k = swap (swap p i j) k j := by
    funext x
    unfold swap
    split <;> split <;> grind
  rw [rev]
  exact less b a (src.trans h)

def LooseTriple (L : Square n) (p : Order n) (i j k : Fin n) :=
  ∃ x y, x ∈ [i,j,k] ∧ y ≠ x ∧ sym L p x = sym L p y

private theorem triple_bound (f : Fix L p t s i j) (one : holes L p = [s])
    (edge : Neighbor p t i j k) (loose : LooseTriple L p i j k) :
    (holes L (swap (swap p i j) j k)).length ≤ 2 := by
  let q := swap (swap p i j) j k
  have keep (r : Fin n) (out : r ∉ [i,j,k]) : sym L p r ∈ diag L q := by
    simp at out
    simpa [sym,q,swap,out] using present L q r
  have got : s ∈ diag L q := by
    rw [← f.label]
    simpa [sym,q,swap,f.ne,Ne.symm edge.1,f.src] using present L q i
  obtain ⟨x,y,hx,ne,eq⟩ := loose
  have sub : holes L q ⊆ ([i,j,k].erase x).map (sym L p) := by
    intro a ha
    have miss := mem_holes.mp ha
    have old : a ∈ diag L p := by
      apply Classical.byContradiction
      intro absent
      have := mem_holes.mpr absent
      rw [one,List.mem_singleton] at this
      exact miss (this.symm ▸ got)
    obtain ⟨r,_,hr⟩ := List.mem_map.mp old
    have lift (w : Fin n) (e : sym L p w = a) (wx : w ≠ x) :
        a ∈ ([i,j,k].erase x).map (sym L p) := by
      refine List.mem_map.mpr ⟨w,(List.mem_erase_of_ne wx).mpr ?_,e⟩
      apply Classical.byContradiction
      intro out
      exact miss (e ▸ keep w out)
    by_cases rx : r = x
    · subst r
      exact lift y (eq.symm.trans hr) ne
    exact lift r hr rx
  have b := (hdnd L q).length_le_of_subset sub
  simpa only [List.length_map,List.length_erase_of_mem hx,List.length_cons,List.length_nil] using b

theorem triple_seven (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) (near : (diff p t).length ≤ 7)
    (f : Fix L p t s i j) (edge : Neighbor p t i j k) (loose : LooseTriple L p i j k) :
    Repair L p 6 := by
  have hs : holes L p = [s] := by
    obtain ⟨a,h⟩ := List.length_eq_one_iff.mp one
    have m := f.miss
    rw [h,List.mem_singleton] at m
    rwa [m]
  have d := less f.left f.right f.src
  have d' := next_drop v (diag_perm.mp tr).1 f edge
  have v' := swap_valid v i j
  exact .step v (by omega) i j f.ne (.step v' (f.first hs) j k (Ne.symm edge.2.1)
    (radius_five (swap_valid v' j k) tr (triple_bound f hs edge loose) (by omega) (by decide)))

/-- Descent toward this particular transversal, with no choice of tie-break. -/
def Blocked (L : Square n) (p t : Order n) :=
  ∀ i j, (holes L (swap p i j)).length ≤ 2 →
    (diff p t).length ≤ (diff (swap p i j) t).length

theorem minimum_distance (v : Valid p) (tr : Transversal L (cols t))
    (cap : (holes L p).length ≤ 2) (nz : (holes L p).length ≠ 0)
    (b : Blocked L p t) : (holes L p).length = 2 ∧ 6 ≤ (diff p t).length := by
  have no : ¬ ((diff p t).length ≤ 5 ∨ (holes L p).length = 1) := by
    intro h
    obtain ⟨a,c,_,safe,dec⟩ := advance v tr cap nz h
    exact Nat.not_le_of_gt dec (b a c safe)
  omega

def stall (i : Fin 7) := (#v[2,0,5,1,4,3,6] : Vector (Fin 7) 7).get i
def goal7 (i : Fin 7) := (#v[4,0,6,3,5,1,2] : Vector (Fin 7) 7).get i

theorem sharp_block :
    Latin hard ∧ Valid stall ∧ Transversal hard (cols goal7) ∧
    (holes hard stall).length = 2 ∧ (diff stall goal7).length = 6 ∧
    Blocked hard stall goal7 ∧
    (∀ a b, (holes hard (swap stall a b)).length ≠ 0) := by
  unfold Latin Valid Transversal Blocked
  decide +kernel

/-- Reach the obstruction by a strict improvement from one hole, then
    escape at equal distance and reach the same target in four swaps. -/
theorem plateau :
    let p := swap stall 1 5
    let a := swap stall 4 6
    let b := swap a 0 6
    let c := swap b 2 4
    Valid p ∧ (holes hard p).length = 1 ∧ (diff p goal7).length = 7 ∧
    (∀ x, swap p 1 5 x = stall x) ∧
    (holes hard a).length = 2 ∧ (diff a goal7).length = 6 ∧
    (holes hard b).length = 1 ∧ (diff b goal7).length = 4 ∧
    (holes hard c).length = 2 ∧ (diff c goal7).length = 2 ∧
    (∀ x, swap c 3 5 x = goal7 x) := by
  dsimp only
  unfold Valid
  decide +kernel

theorem stall_repair : Repair hard stall 4 := by
  have v := sharp_block.2.1
  refine .step v (by decide +kernel) 4 6 (by decide) ?_
  refine .step (swap_valid v _ _) (by decide +kernel) 0 6 (by decide) ?_
  refine .step (swap_valid (swap_valid v _ _) _ _) (by decide +kernel) 2 4 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) (by decide +kernel)
    3 5 (by decide) (.done ?_)
  unfold Transversal
  decide +kernel
end Ryser.Exchange
