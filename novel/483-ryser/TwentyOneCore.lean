import Parity

namespace Ryser.Exchange

def long21 : Square 21 := fun i j =>
  let rows : Vector (Vector (Fin 21) 21) 21 := #v[
    #v[0,2,19,11,14,20,9,3,5,16,12,4,1,15,18,6,13,7,8,17,10],
    #v[2,1,0,6,18,8,4,20,13,11,9,5,7,17,12,14,19,10,15,16,3],
    #v[1,0,2,5,20,12,14,18,17,10,7,15,11,4,9,19,3,8,16,6,13],
    #v[7,13,17,3,19,6,0,4,16,14,5,18,15,10,1,8,20,12,11,2,9],
    #v[14,12,20,17,4,13,16,8,10,0,1,9,5,2,19,11,7,15,3,18,6],
    #v[13,4,11,15,7,5,19,16,0,17,6,12,8,14,3,2,9,1,10,20,18],
    #v[8,15,13,16,5,9,6,1,7,2,3,0,20,18,4,17,10,14,19,12,11],
    #v[3,20,4,1,12,10,11,7,18,15,2,17,6,5,13,16,8,19,0,9,14],
    #v[10,14,7,18,17,0,5,9,8,12,13,19,3,20,15,1,6,4,2,11,16],
    #v[5,7,8,10,15,2,12,14,4,9,16,6,19,11,17,3,0,18,13,1,20],
    #v[6,8,5,19,3,17,7,2,12,20,10,14,18,16,11,0,1,13,9,4,15],
    #v[12,17,9,8,16,15,18,5,3,6,19,11,14,1,20,13,2,0,7,10,4],
    #v[4,19,1,13,9,3,17,6,11,8,18,2,12,7,16,10,14,5,20,15,0],
    #v[11,3,16,7,2,14,8,19,6,5,20,1,17,13,10,18,15,9,4,0,12],
    #v[17,6,10,4,11,7,15,12,19,3,0,20,16,8,14,9,18,2,1,13,5],
    #v[20,5,12,14,13,18,10,0,9,1,11,8,2,19,7,15,4,16,6,3,17],
    #v[9,11,14,20,0,19,1,13,15,18,17,10,4,6,8,12,16,3,5,7,2],
    #v[18,9,3,0,6,16,20,11,1,19,15,13,10,12,2,4,5,17,14,8,7],
    #v[19,16,15,12,1,11,2,10,14,7,4,3,13,9,0,20,17,6,18,5,8],
    #v[16,10,18,2,8,4,3,15,20,13,14,7,9,0,6,5,12,11,17,19,1],
    #v[15,18,6,9,10,1,13,17,2,4,8,16,0,3,5,7,11,20,12,14,19]]
  (rows.get i).get j

def goal21 (i : Fin 21) :=
  (#v[1,2,0,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] : Vector (Fin 21) 21).get i

/-- The cut uses only three of the 21 assignments. -/
private def color (p : Order 21) : Bool :=
  ((p 0 == 1 || p 1 == 2 || p 2 == 0) &&
    !(p 0 == 1 && p 1 == 7 && p 2 == 2) &&
    !(p 0 == 15 && p 1 == 2 && p 2 == 6)) ||
    (p 0 == 7 && p 1 == 3 && p 2 == 2)

def rowTest (p : Order 21) (f : Order 21 → Bool) (i : Fin 21) : Bool :=
  (List.finRange 21).all fun j =>
    !(decide (i < j) || (i == 0 && j == 0)) ||
      decide (2 < (holes long21 (swap p i j)).length) || f (swap p i j)

private theorem rowTest_ok {p : Order 21} {f : Order 21 → Bool}
    (h : ∀ i, rowTest p f i = true) (i j : Fin 21)
    (cap : (holes long21 (swap p i j)).length ≤ 2) : f (swap p i j) = true := by
  have go (x y : Fin 21) (ord : x < y ∨ x = 0 ∧ y = 0) (eq : swap p i j = swap p x y) :
      f (swap p i j) = true := by
    have z := List.all_eq_true.mp (h x) y (List.mem_finRange _)
    rw [eq] at cap ⊢
    have t : (decide (x < y) || (x == 0 && y == 0)) = true := by
      simpa only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.and_eq_true] using ord
    rw [t] at z
    simpa [Nat.not_lt_of_le cap] using z
  by_cases e : i = j
  · have same (r : Fin 21) : swap p r r = p := by
      funext k
      by_cases a : k = r <;> simp [swap,a]
    subst j
    exact go 0 0 (Or.inr ⟨rfl,rfl⟩) ((same i).trans (same 0).symm)
  by_cases lt : i < j
  · exact go i j (.inl lt) rfl
  exact go j i (Or.inl (by omega)) (by funext k; unfold swap; split <;> split <;> grind)

def guardLast (b : Bool) (q : Order 21) : Bool :=
  color q == b && [0,1,2].all fun k => (List.finRange 21).all fun l =>
    let w := swap q k l
    color w == b || decide (2 < (holes long21 w).length)

def guardTwo (b : Bool) (p : Order 21) : Bool :=
  (List.finRange 21).all (rowTest p (guardLast b))

private theorem boundary {p : Order 21} {b : Bool} (h : ∀ i, rowTest p (guardTwo b) i = true)
    (u v i j k l : Fin 21) (c : (holes long21 (swap p u v)).length ≤ 2)
    (cap : (holes long21 (swap (swap p u v) i j)).length ≤ 2)
    (ok : (holes long21 (swap (swap (swap p u v) i j) k l)).length ≤ 2) :
    color (swap (swap (swap p u v) i j) k l) = b := by
  let q := swap (swap p u v) i j
  have hnext : ∀ a, rowTest (swap p u v) (guardLast b) a = true :=
    fun a => List.all_eq_true.mp (rowTest_ok h u v c) a (List.mem_finRange _)
  have a := rowTest_ok hnext i j cap
  unfold guardLast at a
  simp only [Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨col,test⟩ := a
  have good (x y : Fin 21) (m : x ∈ [0,1,2]) (small : (holes long21 (swap q x y)).length ≤ 2) :
      color (swap q x y) = b := by
    have u := List.all_eq_true.mp (List.all_eq_true.mp test x m) y (List.mem_finRange _)
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at u
    exact u.resolve_right (Nat.not_lt_of_le small)
  by_cases hk : k ∈ [0,1,2]
  · exact good k l hk ok
  by_cases hl : l ∈ [0,1,2]
  · have eq : swap q k l = swap q l k := by funext x; unfold swap; split <;> split <;> grind
    change color (swap q k l) = b
    rw [eq]
    exact good l k hl (by rw [← eq]; exact ok)
  simp at hk hl
  change color (swap q k l) = b
  change color q = b at col
  simpa [color,swap,Ne.symm hk.1,Ne.symm hk.2.1,Ne.symm hk.2.2,
    Ne.symm hl.1,Ne.symm hl.2.1,Ne.symm hl.2.2] using col

private theorem peel {p t : Order 21} {m : Nat} (h : Route long21 t p (m+1)) :
    (holes long21 p).length ≤ 2 ∧ ∃ i j, Route long21 t (swap p i j) m := by
  cases h with
  | stop v cap =>
    have eq : swap p 0 0 = p := by funext i; by_cases e : i = 0 <;> simp [swap,e]
    exact ⟨cap,0,0,by rw [eq]; exact .stop v cap⟩
  | step _ cap i j _ tail => exact ⟨cap,i,j,tail⟩

private theorem undo (p : Order 21) (i j : Fin 21) : swap (swap p i j) i j = p := by
  funext r
  by_cases h : i = j
  · subst j; by_cases e : r = i <;> simp [swap,e]
  by_cases e : r = i
  · simp [swap,e,Ne.symm h]
  by_cases f : r = j <;> simp [swap,e,f,Ne.symm h]


private theorem apart {p t : Order 21} (fa : ∀ i, rowTest p (guardTwo false) i = true)
    (ga : ∀ i, rowTest t (guardTwo true) i = true) : ¬ Route long21 t p 6 := by
  intro path
  obtain ⟨_,i,j,h⟩ := peel path
  obtain ⟨c1,k,l,h⟩ := peel h
  obtain ⟨c2,r,s,h⟩ := peel h
  obtain ⟨c3,u,v,h⟩ := peel h
  obtain ⟨c4,w,z,h⟩ := peel h
  obtain ⟨c5,x,y,h⟩ := peel h
  have zero {q : Order 21} (e : Route long21 t q 0) : q = t := by
    cases e; rfl
  have eq := zero h
  have left := boundary fa i j k l r s c1 c2 c3
  have a : swap t x y = swap (swap (swap (swap (swap p i j) k l) r s) u v) w z := by
    rw [← eq,undo]
  have d : swap (swap t x y) w z = swap (swap (swap (swap p i j) k l) r s) u v := by
    rw [a,undo]
  have e : swap (swap (swap t x y) w z) u v = swap (swap (swap p i j) k l) r s := by
    rw [d,undo]
  have right := boundary ga x y w z u v (by rw [a]; exact c5) (by rw [d]; exact c4)
    (by rw [e]; exact c3)
  rw [e,left] at right
  contradiction

private theorem eight : Route long21 goal21 id 8 := by
  have v : Valid (id : Order 21) := by unfold Valid; decide +kernel
  have t : Valid goal21 := by unfold Valid; decide +kernel
  refine .step v (by decide +kernel) 3 16 (by decide) ?_
  refine .step (swap_valid v _ _) (by decide +kernel) 16 20 (by decide) ?_
  refine .step (swap_valid (swap_valid v _ _) _ _) (by decide +kernel) 0 9 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) (by decide +kernel) 1 2 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) _ _) (by decide +kernel) 2 9 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) _ _) _ _) (by decide +kernel) 0 9 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) _ _) _ _) _ _) (by decide +kernel) 16 20 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) _ _) _ _) _ _) _ _) (by decide +kernel) 3 16 (by decide) ?_
  have eq : (swap (swap (swap (swap (swap (swap (swap (swap (id : Order 21) 3 16) 16 20) 0 9) 1 2) 2 9) 0 9) 16 20) 3 16) = goal21 := funext (by decide +kernel)
  rw [eq]
  exact .stop t (by decide +kernel)

theorem exact_eight21_of_cut
    (fAll : ∀ i, rowTest id (guardTwo false) i = true)
    (gAll : ∀ i, rowTest goal21 (guardTwo true) i = true) :
    Latin long21 ∧ Valid (id : Order 21) ∧ Valid goal21 ∧ Cycle3 id goal21 0 1 2 ∧
    holes long21 id = [20] ∧ holes long21 goal21 = [20] ∧
    Route long21 goal21 id 8 ∧ ¬ Route long21 goal21 id 7 := by
  refine ⟨by unfold Latin; decide +kernel,by unfold Valid; decide +kernel,
    by unfold Valid; decide +kernel,by constructor <;> decide +kernel,
    by decide +kernel,by decide +kernel,eight,?_⟩
  intro path
  exact apart fAll gAll (path.trim (by decide +kernel))

#print axioms exact_eight21_of_cut

end Ryser.Exchange
