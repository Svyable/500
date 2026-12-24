import Bridge
namespace Clock
open List
def rent (M K i : Nat) := (if i = 0 then M else 0) + (K-i)
def bill (M : Nat) (f : Nat → Nat) := ((range (M+1)).map f).sum
def pay (K : Nat) (f : Nat → Nat) (e : E) := wt e + K - (f e.1 + f e.2)
def rev (n i : Nat) := if i ≤ n then n-i else i

theorem conserve {α : Type} (f : α → Nat) {xs ys : List α} (p : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [map_cons,sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem rentBound (M K : Nat) : 2*bill M (rent M K) ≤ 2*M+K*(K+1) := by
  have aux (n : Nat) :
      2*((range (n+1)).map (rent M K)).sum + (K-n)*(K-n-1) = 2*M+K*(K+1) := by
    induction n with
    | zero =>
      simp [range_succ,rent]
      cases K with
      | zero => simp
      | succ k =>
        rw [Nat.mul_succ,Nat.mul_succ];simp only [Nat.succ_sub_one]; omega
    | succ n ih =>
      rw [range_succ,map_append,sum_append]
      have h : rent M K (n+1) = K-n-1 := by simp [rent];omega
      simp only [map_cons,map_nil,sum_cons,sum_nil,h]
      rw [← ih,show K-(n+1)=K-n-1 by omega]
      generalize K-n = t
      cases t with
      | zero => simp
      | succ t =>
        simp only [Nat.succ_sub_one]
        cases t with
        | zero => simp
        | succ u =>
          simp only [Nat.succ_sub_one]
          rw [Nat.succ_mul (u+1),Nat.mul_succ (u+1)];omega
  unfold bill
  have := aux M
  omega

theorem reverseBill (f : Nat → Nat) {n M : Nat} (h : n ≤ M) :
    bill M (fun i => f (rev n i)) = bill M f := by
  unfold bill
  induction h with
  | refl =>
    have t := conserve f (mirrorRange n)
    rw [map_map] at t
    rw [← t]
    congr 1
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [rev,show i ≤ n by omega]
  | @step m h ih =>
    change n ≤ m at h
    rw [range_succ,map_append,map_append,sum_append,sum_append,ih]
    simp [rev,show ¬ m+1 ≤ n by omega]

theorem sumPlus (f g : Nat → Nat) (xs : List Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [map_cons,sum_cons,ih];omega

theorem accounts {c m es} (g : History c m es) (M K : Nat) (hm : m ≤ M) :
    ∃ f, (∀ i, rent M K i ≤ f i) ∧ 2*bill M f ≤ (c+1)*(2*M+K*(K+1)) ∧
    2*(es.map (pay K f)).sum ≤ m*(m+1) := by
  induction g with
  | start => exact ⟨rent M K,fun _ => Nat.le_refl _,by simpa using rentBound M K,by simp⟩
  | @step c n es rest out a b hist p u v w z ih =>
    obtain ⟨f,r,t,h⟩ := ih (by omega)
    refine ⟨f,r,t,?_⟩
    have x := conserve (pay K f) p
    have y := conserve (pay K f) z
    have zero : pay K f (0,n+1) = 0 := by
      have := r 0
      simp [rent] at this
      simp [pay,wt];omega
    have one : pay K f b ≤ n+1 := by
      have := r b.1
      unfold rent at this
      unfold pay wt;omega
    simp only [map_cons,sum_cons,zero] at x y
    rw [Nat.mul_succ (n+1),Nat.succ_mul n (n+1)]
    omega
  | @reflect c n es hist ih =>
    obtain ⟨f,r,t,h⟩ := ih hm
    let F := fun i => rent M K i + f (rev n i)
    refine ⟨F,fun i => Nat.le_add_right _ _,?_,?_⟩
    · have a : bill M F = bill M (rent M K) + bill M f := by
        unfold bill F
        rw [sumPlus]
        exact congrArg (_ + ·) (reverseBill f hm)
      rw [a,Nat.succ_mul (c+1)]
      have := rentBound M K
      omega
    · have bd := (good hist).2.1
      suffices ((es.map (flip n)).map (pay K F)).sum ≤ (es.map (pay K f)).sum by omega
      clear h hist ih
      induction es with
      | nil => simp
      | cons a es ih =>
        have := bd a (by simp)
        have sub := ih (fun i hi => bd i (mem_cons_of_mem _ hi))
        have eq (i) (hi : i ≤ n) : rev n (n-i) = i := by
          unfold rev;split <;> omega
        simp only [map_cons,sum_cons]
        apply Nat.add_le_add _ sub
        simp only [pay,wt,flip,F,eq _ this.2,eq _ (Nat.le_trans this.1 this.2)]
        omega

theorem line (K : Nat) (f : Nat → Nat) (x : Nat) (xs : List Nat) :
    f x + ((chain (x::xs)).map wt).sum + (chain (x::xs)).length*K ≤
      ((chain (x::xs)).map (pay K f)).sum + 2*((x::xs).map f).sum := by
  induction xs generalizing x with
  | nil => simp [chain];omega
  | cons y ys ih =>
    have h := ih y
    have l : wt (edge x y) + K ≤ pay K f (edge x y) + f x + f y := by
      rcases Nat.le_total x y with u|u
      · simp [pay,edge,Nat.min_eq_left u,Nat.max_eq_right u];omega
      · simp [pay,edge,Nat.min_eq_right u,Nat.max_eq_left u];omega
    rw [chain,length_cons,Nat.succ_mul]
    simp only [map_cons,sum_cons] at h ⊢
    omega

theorem squeeze (m r : Nat) (hr : 0 < r)
    (h : m*(4*r) ≤ r*(2*m+4*r*(4*r+1))) : m ≤ r*(8*r+2) := by
  rw [Nat.mul_comm m,Nat.mul_assoc 4, Nat.mul_add, Nat.mul_left_comm r 2,
    Nat.mul_left_comm r (4*r),Nat.mul_assoc 4 r (r*(4*r+1))] at h
  have a : r*m ≤ r*(r*(8*r+2)) := by
    rw [Nat.mul_add r (4*r) 1,Nat.mul_one,Nat.mul_add r (8*r) 2,
        Nat.mul_left_comm r 4,Nat.mul_left_comm r 8,Nat.mul_two] at *
    simp only [Nat.mul_add,Nat.mul_left_comm r 4,Nat.mul_left_comm r 8] at *
    omega
  exact Nat.le_of_mul_le_mul_left a hr

theorem quadratic : Quadratic := by
  intro c m p es g hp he
  let K := 4*(c+1)
  obtain ⟨f,_,t,h⟩ := accounts g m K (Nat.le_refl _)
  obtain ⟨l,_,w⟩ := good g
  have a := conserve wt he
  have b := conserve (pay K f) he
  have d := conserve f hp
  change (p.map f).sum = bill m f at d
  have e := he.length_eq
  apply squeeze m (c+1) (by omega)
  change m*K ≤ _
  cases p with
  | nil => have := hp.length_eq; simp at this
  | cons x xs =>
    have y := line K f x xs
    rw [← e,l,← a,← b,d] at y
    unfold K at *
    omega
end Clock

namespace Clock
open List
theorem expand (f : Nat → Nat) (xs : List Nat) (m : Nat) (h : ∀ x ∈ xs, x ≤ m) :
    (xs.map f).sum = ((range (m+1)).map (fun i => xs.count i * f i)).sum := by
  induction xs with
  | nil =>
    suffices ∀ l : List Nat, (l.map (fun i => ([] : List Nat).count i * f i)).sum = 0 from (this _).symm
    intro l
    induction l <;> simp_all
  | cons x xs ih =>
    have a := h x (by simp)
    have one : ∀ n, ((range n).map (fun i => if x = i then f i else 0)).sum =
        if x < n then f x else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n b =>
        rw [range_succ,map_append,sum_append,b]
        simp only [map_cons,map_nil,sum_cons,sum_nil]
        by_cases e : x = n
        · simp [e]
        · simp [e,show x < n+1 ↔ x < n by omega]
    rw [map_cons,sum_cons,ih (fun i hi => h i (mem_cons_of_mem _ hi)),Nat.add_comm]
    have ident : (fun i => (x::xs).count i * f i) =
        fun i => xs.count i * f i + (if x = i then f i else 0) := by
      funext i
      rw [count_cons,Nat.add_mul]
      by_cases e : x = i <;> simp [e]
    rw [ident,sumPlus,one,ite_eq_left (show x < m+1 by omega)]

theorem general : General := by
  intro c m es D K g cap
  obtain ⟨f,_,t,h⟩ := accounts g m K (Nat.le_refl _)
  obtain ⟨l,bd,w⟩ := good g
  have v : (es.map wt).sum + es.length*K ≤ (es.map (pay K f)).sum +
      (((es.map Prod.fst).map f).sum + ((es.map Prod.snd).map f).sum) := by
    clear g cap l bd w h
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [map_cons,sum_cons,length_cons,Nat.succ_mul]
      unfold pay at *
      omega
  rw [l,expand f _ m (by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_map.mp hi
    have := bd e he
    omega), expand f (es.map Prod.snd) m (by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_map.mp hi
    exact (bd e he).2),← sumPlus] at v
  have b (xs : List Nat) :
      (xs.map (fun i => (es.map Prod.fst).count i * f i +
        (es.map Prod.snd).count i * f i)).sum ≤ D * (xs.map f).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [map_cons,sum_cons,Nat.mul_add]
      exact Nat.add_le_add (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (cap i)) ih
  have a := b (range (m+1))
  have y := Nat.mul_le_mul_left D t
  unfold bill at y
  rw [Nat.mul_left_comm D 2] at y
  omega
end Clock
namespace Clock
theorem degreeLimit : DegreeLimit := by
  intro c m es D g pos cap
  let a := D*(c+1)
  have ha : 0 < a := Nat.mul_pos pos (by omega)
  have h := general c m es D (2*a) g cap
  rw [← Nat.mul_assoc D] at h
  change 2*(m*(2*a)) ≤ a*(2*m+2*a*(2*a+1)) at h
  rw [Nat.mul_comm m,Nat.mul_assoc 2 a,Nat.mul_add a,
      Nat.mul_left_comm a 2 m, Nat.mul_assoc 2 a, Nat.mul_left_comm a 2] at h
  apply Nat.le_of_mul_le_mul_left _ ha
  change a*m ≤ a*(a*(2*a+1))
  omega
end Clock
