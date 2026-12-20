import Parity

namespace Ryser.Exchange

def distant : Square 17 := fun i j =>
  let rows : Vector (Vector (Fin 17) 17) 17 := #v[
    #v[0,2,3,5,13,1,12,16,4,6,9,7,15,8,10,14,11],
    #v[3,1,0,13,16,10,2,8,6,4,11,15,5,12,9,7,14],
    #v[1,3,2,11,7,8,14,4,12,5,0,10,13,16,6,9,15],
    #v[5,9,10,3,6,2,4,0,1,16,15,14,7,11,12,8,13],
    #v[10,8,11,14,3,4,0,1,2,15,6,9,16,7,13,12,5],
    #v[15,13,14,7,12,5,9,6,11,3,16,0,10,2,4,1,8],
    #v[9,15,5,10,8,16,6,14,7,1,13,2,3,4,11,0,12],
    #v[13,6,8,16,15,3,10,7,14,12,2,1,0,9,5,11,4],
    #v[16,10,13,6,9,11,1,12,8,2,14,3,4,15,0,5,7],
    #v[14,11,12,2,4,13,7,15,3,9,1,5,8,0,16,10,6],
    #v[11,12,15,4,0,6,13,5,16,7,10,8,1,14,3,2,9],
    #v[4,16,7,1,2,12,15,9,0,14,5,11,6,3,8,13,10],
    #v[7,4,9,0,1,14,8,10,5,11,3,13,12,6,15,16,2],
    #v[12,5,4,15,14,9,3,11,10,8,7,16,2,13,1,6,0],
    #v[2,7,6,9,5,0,16,13,15,10,8,12,11,1,14,4,3],
    #v[8,0,16,12,10,7,11,3,9,13,4,6,14,5,2,15,1],
    #v[6,14,1,8,11,15,5,2,13,0,12,4,9,10,7,3,16]]
  (rows.get i).get j

def goal17 (i : Fin 17) :=
  (#v[1,2,0,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : Vector (Fin 17) 17).get i

private def color (p : Order 17) : Bool := p 0 == 1 || p 1 == 2 || p 2 == 0

private def side (p : Order 17) (b : Bool) (i : Fin 17) : Bool :=
  (List.finRange 17).all fun j =>
    let q := swap p i j
    decide (2 < (holes distant q).length) ||
      (color q == b && [0,1,2].all fun k => (List.finRange 17).all fun l =>
        let w := swap q k l
        color w == b || decide (2 < (holes distant w).length))

private theorem f0 : side id false 0 = true := by decide +kernel
private theorem g0 : side goal17 true 0 = true := by decide +kernel
private theorem f1 : side id false 1 = true := by decide +kernel
private theorem f2 : side id false 2 = true := by decide +kernel
private theorem f3 : side id false 3 = true := by decide +kernel
private theorem f4 : side id false 4 = true := by decide +kernel
private theorem f5 : side id false 5 = true := by decide +kernel
private theorem f6 : side id false 6 = true := by decide +kernel
private theorem f7 : side id false 7 = true := by decide +kernel
private theorem f8 : side id false 8 = true := by decide +kernel
private theorem f9 : side id false 9 = true := by decide +kernel
private theorem f10 : side id false 10 = true := by decide +kernel
private theorem f11 : side id false 11 = true := by decide +kernel
private theorem f12 : side id false 12 = true := by decide +kernel
private theorem f13 : side id false 13 = true := by decide +kernel
private theorem f14 : side id false 14 = true := by decide +kernel
private theorem f15 : side id false 15 = true := by decide +kernel
private theorem f16 : side id false 16 = true := by decide +kernel
private theorem fAll : ∀ i, side id false i = true := by
  intro i
  have cases17 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
private theorem g1 : side goal17 true 1 = true := by decide +kernel
private theorem g2 : side goal17 true 2 = true := by decide +kernel
private theorem g3 : side goal17 true 3 = true := by decide +kernel
private theorem g4 : side goal17 true 4 = true := by decide +kernel
private theorem g5 : side goal17 true 5 = true := by decide +kernel
private theorem g6 : side goal17 true 6 = true := by decide +kernel
private theorem g7 : side goal17 true 7 = true := by decide +kernel
private theorem g8 : side goal17 true 8 = true := by decide +kernel
private theorem g9 : side goal17 true 9 = true := by decide +kernel
private theorem g10 : side goal17 true 10 = true := by decide +kernel
private theorem g11 : side goal17 true 11 = true := by decide +kernel
private theorem g12 : side goal17 true 12 = true := by decide +kernel
private theorem g13 : side goal17 true 13 = true := by decide +kernel
private theorem g14 : side goal17 true 14 = true := by decide +kernel
private theorem g15 : side goal17 true 15 = true := by decide +kernel
private theorem g16 : side goal17 true 16 = true := by decide +kernel
private theorem gAll : ∀ i, side goal17 true i = true := by
  intro i
  have cases17 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem boundary {p : Order 17} {b : Bool} (h : ∀ i, side p b i = true)
    (i j k l : Fin 17) (cap : (holes distant (swap p i j)).length ≤ 2)
    (ok : (holes distant (swap (swap p i j) k l)).length ≤ 2) :
    color (swap (swap p i j) k l) = b := by
  let q := swap p i j
  have hi := h i
  unfold side at hi
  have a := List.all_eq_true.mp hi j (List.mem_finRange _)
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨col,test⟩ := a.resolve_left (Nat.not_lt_of_le cap)
  have good (x y : Fin 17) (m : x ∈ [0,1,2]) (small : (holes distant (swap q x y)).length ≤ 2) :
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

private theorem peel {p t : Order 17} {m : Nat} (h : Route distant t p (m+1)) :
    (holes distant p).length ≤ 2 ∧ ∃ i j, Route distant t (swap p i j) m := by
  cases h with
  | stop v cap =>
    have eq : swap p 0 0 = p := by funext i; by_cases e : i = 0 <;> simp [swap,e]
    exact ⟨cap,0,0,by rw [eq]; exact .stop v cap⟩
  | step _ cap i j _ tail => exact ⟨cap,i,j,tail⟩

private theorem undo (p : Order 17) (i j : Fin 17) : swap (swap p i j) i j = p := by
  funext r
  by_cases h : i = j
  · subst j; by_cases e : r = i <;> simp [swap,e]
  by_cases e : r = i
  · simp [swap,e,Ne.symm h]
  by_cases f : r = j <;> simp [swap,e,f,Ne.symm h]

private theorem apart {p t : Order 17} (fa : ∀ i, side p false i = true) (ga : ∀ i, side t true i = true) :
    ¬ Route distant t p 4 := by
  intro path
  obtain ⟨_,i,j,h⟩ := peel path
  obtain ⟨cap,k,l,h⟩ := peel h
  obtain ⟨ok,u,v,h⟩ := peel h
  obtain ⟨last,x,y,h⟩ := peel h
  have zero {q : Order 17} (r : Route distant t q 0) : q = t := by
    cases r; rfl
  have eq := zero h
  have left := boundary fa i j k l cap ok
  have end1 : swap t x y = swap (swap (swap p i j) k l) u v := by
    rw [← eq,undo]
  have end2 : swap (swap t x y) u v = swap (swap p i j) k l := by
    rw [end1,undo]
  have right := boundary ga x y u v (by rw [end1]; exact last) (by rw [end2]; exact ok)
  rw [end2,left] at right
  contradiction

private theorem six : Route distant goal17 id 6 := by
  have v : Valid (id : Order 17) := by unfold Valid; decide +kernel
  have t : Valid goal17 := by unfold Valid; decide +kernel
  refine .step v (by decide +kernel) 4 9 (by decide) ?_
  refine .step (swap_valid v _ _) (by decide +kernel) 2 15 (by decide) ?_
  refine .step (swap_valid (swap_valid v _ _) _ _) (by decide +kernel) 0 1 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) (by decide +kernel) 1 15 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) _ _) (by decide +kernel) 2 15 (by decide) ?_
  refine .step (swap_valid (swap_valid (swap_valid (swap_valid (swap_valid v _ _) _ _) _ _) _ _) _ _)
    (by decide +kernel) 4 9 (by decide) ?_
  have eq : swap (swap (swap (swap (swap (swap (id : Order 17) 4 9) 2 15) 0 1) 1 15) 2 15) 4 9 = goal17 :=
    funext (by decide +kernel)
  rw [eq]
  exact .stop t (by decide +kernel)

theorem exact_six17 :
    Latin distant ∧ Valid (id : Order 17) ∧ Valid goal17 ∧ Cycle3 id goal17 0 1 2 ∧
    holes distant id = [4] ∧ holes distant goal17 = [4] ∧
    Route distant goal17 id 6 ∧ ¬ Route distant goal17 id 5 := by
  refine ⟨by unfold Latin; decide +kernel,by unfold Valid; decide +kernel,
    by unfold Valid; decide +kernel,by constructor <;> decide +kernel,
    by decide +kernel,by decide +kernel,six,?_⟩
  intro path
  exact apart fAll gAll (path.trim (by decide +kernel))

end Ryser.Exchange
