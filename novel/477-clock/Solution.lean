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
    exact ⟨w,by omega,fun e he => (bd e he).2⟩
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

namespace Clock
def hi (r x : Nat) := if r < x then 1 else 0
def long (r : Nat) (e : E) := hi r (wt e)
def hits (r : Nat) (e : E) := hi r e.1 + hi r e.2
def fee (r : Nat) (e : E) := if e.1 = 0 ∧ r < e.2 then 1 else 0
def score (r : Nat) (e : E) := hits r e + long r e - 2*fee r e

theorem window {q n es} (g : Tail q n es) (r : Nat) (qr : q ≤ r) (nr : n ≤ 2*r+1) :
    ((es.map (long r)).sum ≥ n-r) ∧ (es.map (score r)).sum ≤ 2*(n-r) ∧
    ∀ e ∈ es, e.2 ≤ n := by
  induction g with
  | @start es len bd w =>
    have z : (es.map (score r)).sum = 0 := by
      clear len w
      induction es with
      | nil => rfl
      | cons e es ih =>
        have a := bd e (by simp)
        have b := ih (fun i hi => bd i (by simp [hi]))
        rw [List.map_cons,List.sum_cons,b]
        simp [score,hits,long,wt,hi,show ¬ r < e.1 by omega,show ¬ r < e.2 by omega,show ¬ r < e.2-e.1 by omega]
    exact ⟨by omega,by omega,fun e he => (bd e he).2⟩
  | @step n es rest a b _ p ab bn hw ih =>
    obtain ⟨u,v,bd⟩ := ih (by omega)
    have l := same (long r) p
    have s := same (score r) p
    have h : long r a = long r b := by unfold long; rw [hw]
    have j : long r (0,n+1) = hi r (n+1) := by simp [long,wt]
    have z : score r (0,n+1) = 0 := by
      unfold score; rw [j]; simp [hits,hi,fee]; split <;> omega
    have bnd : score r b ≤ 2*hi r (n+1) := by
      unfold score hits long wt hi
      repeat' first | split | omega
    simp only [List.map_cons,List.sum_cons,j,z,h] at l s ⊢
    unfold hi at l bnd
    refine ⟨by split at l <;> omega,by split at bnd <;> omega,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h'
    · exact bn
    have g := p.mem_iff.mpr (List.mem_cons_of_mem a h')
    rcases List.mem_cons.mp g with rfl | t
    · exact Nat.le_refl _
    exact Nat.le.step (bd _ t)

theorem walkHi (r x : Nat) (xs : List Nat) :
    zeroFee 1 x + 2*((x::xs).map (hi r)).sum + ((chain (x::xs)).map (long r)).sum ≤
      ((chain (x::xs)).map (score r)).sum + hi r x + 1 +
      2*((x::xs).map (zeroFee 1)).sum := by
  induction xs generalizing x with
  | nil => simp [chain,hi]; split <;> omega
  | cons y ys ih =>
    have h := ih y
    have a : hits r (edge x y) = hi r x + hi r y := by
      unfold hits edge
      rcases Nat.le_total x y with t|t
      · simp [Nat.min_eq_left t,Nat.max_eq_right t]
      · simp [Nat.min_eq_right t,Nat.max_eq_left t,Nat.add_comm]
    have b : 2*fee r (edge x y) ≤ zeroFee 1 x + zeroFee 1 y := by
      have small : fee r (edge x y) ≤ 1 := by unfold fee; split <;> omega
      by_cases hx : x = 0
      · have : zeroFee 1 x = 2 := by simp [zeroFee,hx]
        omega
      by_cases hy : y = 0
      · have : zeroFee 1 y = 2 := by simp [zeroFee,hy]
        omega
      have : fee r (edge x y) = 0 := by
        unfold fee; split
        · rename_i h; simp only [edge] at h; omega
        · rfl
      omega
    have l : hi r x + hi r y + long r (edge x y) ≤
        score r (edge x y) + zeroFee 1 x + zeroFee 1 y := by
      unfold score; omega
    rw [chain]
    simp only [List.map_cons,List.sum_cons] at h ⊢
    omega

theorem late : Late := by
  intro q r m es path leaves root qr rm mr g p t
  obtain ⟨l,s,last⟩ := window g r qr mr
  have a := same (hi r) p
  have b := same (zeroFee 1) p
  have c := same (long r) t
  have d := same (score r) t
  simp only [List.map_append,List.sum_append] at a b c d
  have x : ((List.range (m+1)).map (hi r)).sum = m-r := by
    clear last a b c d l s g p t qr rm mr
    induction m with
    | zero => simp [List.range_succ,hi]
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp [hi]; split <;> omega
  have y : ((List.range (m+1)).map (zeroFee 1)).sum = 2 := by
    clear last a b c d l s g p t qr rm mr x
    induction m with
    | zero => simp [List.range_succ,zeroFee]
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih]
      simp [zeroFee]
  have one {α : Type} (xs : List α) (f : α → Nat) :
      (xs.map (fun i => hi r (f i))).sum ≤ xs.length := by
    have h := cap 1 (xs.map (fun i => hi r (f i))) (by
      intro i hi'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi'
      unfold hi; split <;> omega)
    simpa using h
  have e : (leaves.map (hi r)).sum ≤ leaves.length := one leaves id
  have f : ((leaves.map (edge root)).map (long r)).sum ≤ leaves.length := by
    have k := one (leaves.map (edge root)) wt
    rw [List.length_map] at k
    exact k
  have h : 2*(path.map (hi r)).sum + ((chain path).map (long r)).sum ≤
      ((chain path).map (score r)).sum + 6 := by
    cases path with
    | nil => simp [chain]
    | cons u us =>
      have := walkHi r u us
      have hu : hi r u ≤ 1 := by unfold hi; split <;> omega
      omega
  omega

#print axioms late
end Clock
