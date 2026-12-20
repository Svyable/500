import Bridge

namespace Ryser.Exchange
variable {n : Nat}

theorem small_descent {L : Square n} {t p : Order n} (lat : Latin L)
    (tr : Transversal L (cols t)) (odd : n % 2 = 1) (small : n < 9)
    (v : Valid p) (cap : (holes L p).length ≤ 2) : Descent L t p := by
  refine (basin_criterion L t).mpr ?_ p v cap
  intro q lock
  have h := (lock.size tr).2
  have ub : (diff q t).length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hn : n = 7 := by omega
  subst n
  exact unlocked_seven lat tr lock

def nine : Square 9 := fun i j =>
  let rows : Vector (Vector (Fin 9) 9) 9 := #v[
    #v[6,7,3,2,5,4,1,8,0], #v[7,6,4,5,2,3,8,0,1], #v[4,5,2,7,0,8,3,1,6],
    #v[8,2,0,3,6,1,7,4,5], #v[2,8,6,1,4,0,5,3,7], #v[3,4,1,8,7,5,0,6,2],
    #v[1,3,5,0,8,7,6,2,4], #v[5,0,8,4,1,6,2,7,3], #v[0,1,7,6,3,2,4,5,8]]
  (rows.get i).get j

def goal9 (i : Fin 9) := (#v[2,3,4,5,0,1,6,7,8] : Vector (Fin 9) 9).get i
def alt9 : Order 9 := swap id 0 1
def pocket (p : Order 9) := p = id ∨ p = alt9

private theorem exits9 :
    ∀ i j : Fin 9,
      ((holes nine (swap id i j)).length ≤ 2 →
        (diff (swap id i j) goal9).length ≤ 6 → i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
      ((holes nine (swap alt9 i j)).length ≤ 2 →
        (diff (swap alt9 i j) goal9).length ≤ 6 → i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  decide +kernel

theorem pocket_basin : Basin nine goal9 pocket := by
  have facts (q) (hq : pocket q) : Valid q ∧ (holes nine q).length = 2 ∧
      (diff q goal9).length = 6 := by
    rcases hq with rfl | rfl <;> unfold Valid <;> decide +kernel
  have closed (q) (hq : pocket q) (i j : Fin 9) (ok : (holes nine (swap q i j)).length ≤ 2)
      (le : (diff (swap q i j) goal9).length ≤ 6) : pocket (swap q i j) := by
    have e : i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      rcases hq with rfl | rfl
      · exact (exits9 i j).1 ok le
      · exact (exits9 i j).2 ok le
    rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h : swap q i i = q := by funext a; by_cases ai : a = i <;> simp [swap,ai]
      rwa [h]
    all_goals
      rcases hq with rfl | rfl
      · right; apply funext; decide +kernel
      · left; apply funext; decide +kernel
  refine ⟨fun q h => (facts q h).1,fun q h => by rw [(facts q h).2.1]; decide,
    fun q h => by rw [(facts q h).2.1]; decide,?_,?_⟩
  · intro q h i j ok
    rw [(facts q h).2.2]
    apply Nat.le_of_not_lt
    intro lt
    have := (facts _ (closed q h i j ok (Nat.le_of_lt lt))).2.2
    omega
  · intro q h i j ok le
    rw [(facts q h).2.2] at le
    exact closed q h i j ok le

theorem nine_obstruction :
    Latin nine ∧ Transversal nine (cols goal9) ∧ Valid (id : Order 9) ∧
    (holes nine id).length = 2 ∧ (diff id goal9).length = 6 ∧
    ¬ Descent nine goal9 id := by
  have lock : Locked nine id goal9 := ⟨pocket,pocket_basin,.inl rfl⟩
  exact ⟨by unfold Latin; decide +kernel,by unfold Transversal; decide +kernel,
    by unfold Valid; decide +kernel,by decide +kernel,by decide +kernel,lock.no_descent⟩

theorem nine_escape :
    let a : Order 9 := swap id 0 6
    let b := swap a 0 2
    (holes nine a).length = 1 ∧ (diff a goal9).length = 7 ∧
    (∀ i, swap a 0 6 i = i) ∧ (holes nine b).length = 2 ∧
    Transversal nine (cols (swap b 0 3)) := by
  dsimp only
  unfold Transversal
  decide +kernel

theorem nine_repair : Repair nine id 3 := by
  have v := nine_obstruction.2.2.1
  exact .step v (by decide +kernel) 0 6 (by decide)
    (.step (swap_valid v _ _) (by decide +kernel) 0 2 (by decide)
      (.step (swap_valid (swap_valid v _ _) _ _) (by decide +kernel) 0 3 (by decide)
        (.done nine_escape.2.2.2.2)))

end Ryser.Exchange

namespace Ryser.Exchange

theorem exact_three : Repair nine id 3 ∧ ¬ Repair nine id 2 := by
  have check : ∀ a b : Fin 9, (holes nine (swap id a b)).length ≤ 2 → ∀ c d : Fin 9,
      ¬ Transversal nine (cols (swap (swap id a b) c d)) := by
    unfold Transversal
    decide +kernel
  refine ⟨nine_repair,?_⟩
  intro h
  obtain ⟨moves,len,tr,ok⟩ := h.path
  have same (q : Order 9) : swap q 0 0 = q := by
    funext x; by_cases hx : x = 0 <;> simp [swap,hx]
  match moves with
  | [] => exact check 0 0 (by decide +kernel) 0 0 (by rw [same,same]; exact tr)
  | [(a,b)] => exact check a b (ok 1).2 0 0 (by rw [same]; exact tr)
  | [(a,b),(c,d)] => exact check a b (ok 1).2 c d tr
  | _ :: _ :: _ :: _ => simp at len

end Ryser.Exchange
