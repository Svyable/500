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

private def rowTest (p : Order 21) (f : Order 21 → Bool) (i : Fin 21) : Bool :=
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
  · exact go 0 0 (Or.inr ⟨rfl,rfl⟩) (by subst j; funext k; by_cases a : k = i <;> by_cases b : k = 0 <;> simp [swap,a,b])
  by_cases lt : i < j
  · exact go i j (.inl lt) rfl
  exact go j i (Or.inl (by omega)) (by funext k; unfold swap; split <;> split <;> grind)

private def guardLast (b : Bool) (q : Order 21) : Bool :=
  color q == b && [0,1,2].all fun k => (List.finRange 21).all fun l =>
    let w := swap q k l
    color w == b || decide (2 < (holes long21 w).length)

private def guardTwo (b : Bool) (p : Order 21) : Bool :=
  (List.finRange 21).all (rowTest p (guardLast b))

private theorem boundary {p : Order 21} {b : Bool} (h : ∀ i, rowTest p (guardTwo b) i = true)
    (u v i j k l : Fin 21) (c : (holes long21 (swap p u v)).length ≤ 2)
    (cap : (holes long21 (swap (swap p u v) i j)).length ≤ 2)
    (ok : (holes long21 (swap (swap (swap p u v) i j) k l)).length ≤ 2) :
    color (swap (swap (swap p u v) i j) k l) = b := by
  let q := swap (swap p u v) i j
  have next : ∀ a, rowTest (swap p u v) (guardLast b) a = true :=
    fun a => List.all_eq_true.mp (rowTest_ok h u v c) a (List.mem_finRange _)
  have a := rowTest_ok next i j cap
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

section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem f0 : rowTest id (guardTwo false) 0 = true := by decide +kernel
private theorem f1 : rowTest id (guardTwo false) 1 = true := by decide +kernel
private theorem f2 : rowTest id (guardTwo false) 2 = true := by decide +kernel
private theorem f3 : rowTest id (guardTwo false) 3 = true := by decide +kernel
private theorem f4 : rowTest id (guardTwo false) 4 = true := by decide +kernel
private theorem f5 : rowTest id (guardTwo false) 5 = true := by decide +kernel
private theorem f6 : rowTest id (guardTwo false) 6 = true := by decide +kernel
private theorem f7 : rowTest id (guardTwo false) 7 = true := by decide +kernel
private theorem f8 : rowTest id (guardTwo false) 8 = true := by decide +kernel
private theorem f9 : rowTest id (guardTwo false) 9 = true := by decide +kernel
private theorem f10 : rowTest id (guardTwo false) 10 = true := by decide +kernel
private theorem f11 : rowTest id (guardTwo false) 11 = true := by decide +kernel
private theorem f12 : rowTest id (guardTwo false) 12 = true := by decide +kernel
private theorem f13 : rowTest id (guardTwo false) 13 = true := by decide +kernel
private theorem f14 : rowTest id (guardTwo false) 14 = true := by decide +kernel
private theorem f15 : rowTest id (guardTwo false) 15 = true := by decide +kernel
private theorem f16 : rowTest id (guardTwo false) 16 = true := by decide +kernel
private theorem f17 : rowTest id (guardTwo false) 17 = true := by decide +kernel
private theorem f18 : rowTest id (guardTwo false) 18 = true := by decide +kernel
private theorem f19 : rowTest id (guardTwo false) 19 = true := by decide +kernel
private theorem f20 : rowTest id (guardTwo false) 20 = true := by decide +kernel
private theorem fAll : ∀ i, rowTest id (guardTwo false) i = true := by
  intro i
  have cases21 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases cases21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8
  · exact f9
  · exact f10
  · exact f11
  · exact f12
  · exact f13
  · exact f14
  · exact f15
  · exact f16
  · exact f17
  · exact f18
  · exact f19
  · exact f20

private theorem g0 : rowTest goal21 (guardTwo true) 0 = true := by decide +kernel
private theorem g1 : rowTest goal21 (guardTwo true) 1 = true := by decide +kernel
private theorem g2 : rowTest goal21 (guardTwo true) 2 = true := by decide +kernel
private theorem g3 : rowTest goal21 (guardTwo true) 3 = true := by decide +kernel
private theorem g4 : rowTest goal21 (guardTwo true) 4 = true := by decide +kernel
private theorem g5 : rowTest goal21 (guardTwo true) 5 = true := by decide +kernel
private theorem g6 : rowTest goal21 (guardTwo true) 6 = true := by decide +kernel
private theorem g7 : rowTest goal21 (guardTwo true) 7 = true := by decide +kernel
private theorem g8 : rowTest goal21 (guardTwo true) 8 = true := by decide +kernel
private theorem g9 : rowTest goal21 (guardTwo true) 9 = true := by decide +kernel
private theorem g10 : rowTest goal21 (guardTwo true) 10 = true := by decide +kernel
private theorem g11 : rowTest goal21 (guardTwo true) 11 = true := by decide +kernel
private theorem g12 : rowTest goal21 (guardTwo true) 12 = true := by decide +kernel
private theorem g13 : rowTest goal21 (guardTwo true) 13 = true := by decide +kernel
private theorem g14 : rowTest goal21 (guardTwo true) 14 = true := by decide +kernel
private theorem g15 : rowTest goal21 (guardTwo true) 15 = true := by decide +kernel
private theorem g16 : rowTest goal21 (guardTwo true) 16 = true := by decide +kernel
private theorem g17 : rowTest goal21 (guardTwo true) 17 = true := by decide +kernel
private theorem g18 : rowTest goal21 (guardTwo true) 18 = true := by decide +kernel
private theorem g19 : rowTest goal21 (guardTwo true) 19 = true := by decide +kernel
private theorem g20 : rowTest goal21 (guardTwo true) 20 = true := by decide +kernel
private theorem gAll : ∀ i, rowTest goal21 (guardTwo true) i = true := by
  intro i
  have cases21 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases cases21 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g0
  · exact g1
  · exact g2
  · exact g3
  · exact g4
  · exact g5
  · exact g6
  · exact g7
  · exact g8
  · exact g9
  · exact g10
  · exact g11
  · exact g12
  · exact g13
  · exact g14
  · exact g15
  · exact g16
  · exact g17
  · exact g18
  · exact g19
  · exact g20

end

theorem exact_eight21 :
    Latin long21 ∧ Valid (id : Order 21) ∧ Valid goal21 ∧ Cycle3 id goal21 0 1 2 ∧
    holes long21 id = [20] ∧ holes long21 goal21 = [20] ∧
    Route long21 goal21 id 8 ∧ ¬ Route long21 goal21 id 7 := by
  refine ⟨by unfold Latin; decide +kernel,by unfold Valid; decide +kernel,
    by unfold Valid; decide +kernel,by constructor <;> decide +kernel,
    by decide +kernel,by decide +kernel,eight,?_⟩
  intro path
  exact apart fAll gAll (path.trim (by decide +kernel))

#print axioms exact_eight21

end Ryser.Exchange
