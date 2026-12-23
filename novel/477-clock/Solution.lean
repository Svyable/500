import Target
namespace Clock
def cost (e : E) := if e.1 = 0 then 0 else e.2
def zeroFee (m a : Nat) := if a = 0 then 2*m else 0

theorem same {α : Type} (f : α → Nat) {xs ys : List α} (p : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem cap (m : Nat) (xs : List Nat) (h : ∀ i ∈ xs, i ≤ m) : xs.sum ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := ih (fun i hi => h i (by simp [hi]))
    have := h x (by simp)
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]; omega

theorem ledger {q m es} (h : Tail q m es) :
    2*(es.map wt).sum = m*(m+1) ∧ 2*(es.map cost).sum ≤ m*(m+1) + q*q ∧
    ∀ e ∈ es, e.2 ≤ m := by
  induction h with
  | @start es len bd w =>
    have b := cap q (es.map cost) (by
      intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      have := bd e he
      unfold cost; split <;> omega)
    rw [List.length_map,len] at b
    rw [Nat.mul_succ] at w ⊢
    exact ⟨w,by omega,bd⟩
  | @step n es rest a b _ p _ hb hw ih =>
    have u := same wt p
    have v := same cost p
    have w : wt (0,n+1) = n+1 := by simp [wt]
    have z : cost (0,n+1) = 0 := rfl
    have t : cost b ≤ n+1 := by unfold cost; split <;> omega
    simp only [List.map_cons,List.sum_cons,w,z] at u v ⊢
    have alg : (n+1)*(n+1+1) = n*(n+1)+2*(n+1) := by
      rw [Nat.mul_succ (n+1), Nat.succ_mul n (n+1)]; omega
    refine ⟨by omega, by omega, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact hb
    have g := p.mem_iff.mpr (List.mem_cons_of_mem a h)
    rcases List.mem_cons.mp g with rfl | r
    · exact Nat.le_refl _
    exact Nat.le.step (ih.2.2 _ r)

theorem walk (m x : Nat) (xs : List Nat) (bd : ∀ i ∈ x::xs, i ≤ m) :
    zeroFee m x + 2*(x::xs).sum + ((chain (x::xs)).map wt).sum ≤
      2*((chain (x::xs)).map cost).sum + x + m + 2*((x::xs).map (zeroFee m)).sum := by
  induction xs generalizing x with
  | nil => have := bd x (by simp); simp [chain]; omega
  | cons y ys ih =>
    have h := ih y (fun i hi => bd i (by simp [hi]))
    have hx := bd x (by simp)
    have hy := bd y (by simp)
    have l : x+y+wt (edge x y) ≤ 2*cost (edge x y)+zeroFee m x+zeroFee m y := by
      simp only [wt,cost,edge,zeroFee]; by_cases a : x = 0 <;> by_cases b : y = 0 <;> by_cases c : min x y = 0 <;> simp [a,b,c] <;> omega
    simp only [List.sum_cons,List.map_cons] at h
    rw [chain]
    simp only [List.sum_cons,List.map_cons]
    omega

theorem ranges (m : Nat) :
    2*(List.range (m+1)).sum = m*(m+1) ∧
    ((List.range (m+1)).map (zeroFee m)).sum = 2*m := by
  suffices ∀ n, 2*(List.range (n+1)).sum = n*(n+1) ∧
      ((List.range (n+1)).map (zeroFee m)).sum = 2*m from this m
  intro n
  induction n with
  | zero => simp [List.range_succ,zeroFee]
  | succ n ih =>
    rw [List.range_succ,List.sum_append,List.map_append,List.sum_append,
        Nat.mul_succ (n+1), Nat.succ_mul n (n+1)]
    have : zeroFee m (n+1) = 0 := by simp [zeroFee]
    simp only [List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,this]
    omega

theorem obstruction : Bound := by
  intro t m es path leaves root g p q
  obtain ⟨w,c,b⟩ := ledger g
  have s := same id p
  have z := same (zeroFee m) p
  have v := same wt q
  have u := same cost q
  have r := ranges m
  simp only [List.map_id,List.map_append,List.sum_append] at s z v u
  have bd (i) (h : i ∈ path ++ leaves) : i ≤ m :=
    Nat.le_of_lt_succ (List.mem_range.mp (p.mem_iff.mp h))
  have a := cap m leaves (fun i hi => bd i (by simp [hi]))
  have d := cap m ((leaves.map (edge root)).map wt) (by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact Nat.le_trans (Nat.sub_le _ _) (b e (q.mem_iff.mpr (by simp [he]))))
  simp only [List.length_map] at d
  have j : 2*path.sum + ((chain path).map wt).sum ≤
      2*((chain path).map cost).sum + 6*m := by
    cases path with
    | nil => simp [chain]
    | cons x xs =>
      have l := walk m x xs (fun i hi => bd i (List.mem_append_left _ hi))
      have := bd x (by simp)
      omega
  rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_assoc 2 t t]
  omega

#print axioms obstruction
end Clock
