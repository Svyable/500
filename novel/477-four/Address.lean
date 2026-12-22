import Energy
namespace Four


/-- A leading one records the length. Low bit records the first edge. -/
def code (u : Seq) : Nat → Seq
  | 0 => fun _ => 1
  | j+1 => fun i => 2 * code u j (w u i) + if i < u i then 1 else 0

def reserve (n : Nat) (u : Seq) : Nat → Price
  | 0 => fun _ => 0
  | j+1 => fun i => (err n u i + reserve n u j (w u i) + 1) / 2

theorem codeSize (u : Seq) (j i : Nat) : 2^j ≤ code u j i ∧ code u j i < 2^(j+1) := by
  induction j generalizing i with
  | zero => simp [code]
  | succ j ih =>
    have := ih (w u i)
    rw [code,Nat.pow_succ 2 (j+1),Nat.pow_succ 2 j]
    rw [Nat.pow_succ] at this
    dsimp only
    split <;> omega

theorem length_eq {u : Seq} {j k x y : Nat} (e : code u j x = code u k y) : j=k := by
  have := codeSize u j x
  have := codeSize u k y
  by_cases a : j<k
  · have := Nat.pow_le_pow_right (show 0<2 by decide) (show j+1 ≤ k from a)
    omega
  by_cases b : k<j
  · have := Nat.pow_le_pow_right (show 0<2 by decide) (show k+1 ≤ j from b)
    omega
  omega

theorem nonneg (n u j i) : 0 ≤ reserve n u j i := by
  induction j generalizing i with
  | zero => exact Int.le_refl 0
  | succ j ih =>
    have a : 0 ≤ err n u i := Int.sq_nonneg _
    have := ih (w u i)
    simp only [reserve]
    omega

theorem grows (n u i j k) (h : j ≤ k) : reserve n u j i ≤ reserve n u k i := by
  induction j generalizing k i with
  | zero => exact nonneg n u k i
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have := ih (w u i) k (by omega)
      simp only [reserve]
      omega

theorem totalReserve {n u} (t : Tree n u) (k : Nat) :
    total (labels n) (reserve n u k) ≤ total (labels n) (err n u) + n := by
  induction k with
  | zero =>
    have p := mono (s:=labels n) (f:=reserve n u 0) (g:=err n u)
      (fun _ _ => Int.sq_nonneg _)
    omega
  | succ k ih =>
    have p := mono (s:=labels n)
      (f:=fun i => reserve n u (k+1) i + reserve n u (k+1) i)
      (g:=fun i => err n u i + reserve n u k (w u i) + 1)
      (fun i _ => by simp only [reserve];omega)
    have l : (labels n).length=n := List.length_range'
    rw [addSum,addSum,addSum,← mapSum _ (w u) (reserve n u k),
      sameSum t.graceful,constSum,l,Int.one_mul] at p
    omega

def sq (x y : Nat) := ((x:Int)-y)^2

private theorem expand (n : Nat) (u : Seq) (x y : Nat) (e : x < u x ↔ y < u y) :
    2*sq x y ≤ sq (w u x) (w u y) + 2*err n u x + 2*err n u y := by
  let a := (x:Int)+u x-n
  let b := (y:Int)+u y-n
  have h : sq (w u x) (w u y) = (2*((x:Int)-y)-(a-b))^2 := by
    unfold sq w gap
    unfold a b
    by_cases hx : x < u x
    · have eq : ((x-u x+(u x-x):Nat):Int) - ((y-u y+(u y-y):Nat):Int) =
          -(2*((x:Int)-y)-(((x:Int)+u x-n)-((y:Int)+u y-n))) := by omega
      rw [eq];grind
    congr 1
    omega
  rw [h]
  change 2*((x:Int)-y)^2 ≤ _ + 2*a^2 + 2*b^2
  have := Int.sq_nonneg (a+b)
  have := Int.sq_nonneg (((x:Int)-y)-(a-b))
  grind

private theorem near (n u j x y) (a : 0<j) (e : code u j x = code u j y) :
    2*sq x y ≤ sq (step u j x) (step u j y) + 4*reserve n u j x + 4*reserve n u j y := by
  induction j generalizing x y with
  | zero => contradiction
  | succ j ih =>
    simp only [code] at e
    have part : code u j (w u x) = code u j (w u y) ∧ (x < u x ↔ y < u y) := by
      (repeat' split at e) <;> omega
    have exp := expand n u x y part.2
    simp only [step,reserve]
    cases j with
    | zero =>
      simp only [step,id_eq,reserve]
      omega
    | succ j =>
      have := ih _ _ (by omega) part.1
      have good : 0 ≤ sq (step u (j+1) (w u x)) (step u (j+1) (w u y)) := Int.sq_nonneg _
      omega

theorem separate {n j k x y m : Nat} {u : Seq} (a : 0<j) (b : j≤k)
    (rx : step u j x=x) (ry : step u j y=y) (e : code u j x = code u j y)
    (hx : reserve n u k x < (m:Int)^2) (hy : reserve n u k y < (m:Int)^2)
    (mod : x%(3*m) = y%(3*m)) : x=y := by
  have h := near n u j x y a e
  rw [rx,ry] at h
  have := grows n u x j k b
  have := grows n u y j k b
  have small : sq x y < 8*(m:Int)^2 := by omega
  have diff : x < y+3*m ∧ y < x+3*m := by
    have q := Int.sq_nonneg (m:Int)
    unfold sq at small
    have l : ¬ (y:Int)+3*m ≤ x := by
      intro p
      have := Int.mul_self_le_mul_self (show 0 ≤ 3*(m:Int) by omega)
        (show 3*(m:Int) ≤ (x:Int)-y by omega)
      grind
    have r : ¬ (x:Int)+3*m ≤ y := by
      intro p
      have := Int.mul_self_le_mul_self (show 0 ≤ 3*(m:Int) by omega)
        (show 3*(m:Int) ≤ (y:Int)-x by omega)
      grind
    omega
  have tx := Nat.mod_add_div x (3*m)
  have ty := Nat.mod_add_div y (3*m)
  rcases Nat.lt_trichotomy (x/(3*m)) (y/(3*m)) with l|l|l
  · have t := Nat.mul_le_mul_left (3*m) (show x/(3*m)+1 ≤ y/(3*m) from l)
    rw [Nat.mul_add,Nat.mul_one] at t
    omega
  · rw [l] at tx
    omega
  have t := Nat.mul_le_mul_left (3*m) (show y/(3*m)+1 ≤ x/(3*m) from l)
  rw [Nat.mul_add,Nat.mul_one] at t
  omega


theorem cheap {n k m : Nat} {u : Seq} (hm : 0 < m) (s : List Nat) (d : s.Nodup)
    (low : ∀ i ∈ s, reserve n u k i < (m:Int)^2)
    (ret : ∀ i ∈ s, ∃ j ∈ labels k, step u j i=i) :
    s.length ≤ 3*m*2^(k+1) := by
  classical
  let pick := fun i => if a : i ∈ s then (ret i a).choose else 0
  have info (i) (a : i ∈ s) : (0 < pick i ∧ pick i ≤ k) ∧ step u (pick i) i=i := by
    unfold pick
    rw [dite_eq_left a]
    exact ⟨mem.mp (ret _ a).choose_spec.1,(ret _ a).choose_spec.2⟩
  let key := fun i => 3*m*code u (pick i) i + i%(3*m)
  have inj : (s.map key).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ d
    intro i j a b ne eq
    have l := Nat.mod_lt i (show 0<3*m by omega)
    have r := Nat.mod_lt j (show 0<3*m by omega)
    unfold key at eq
    have same : code u (pick i) i = code u (pick j) j := by
      rcases Nat.lt_trichotomy (code u (pick i) i) (code u (pick j) j) with t|t|t
      · have q := Nat.mul_le_mul_left (3*m) (show code u (pick i) i+1 ≤ code u (pick j) j from t)
        rw [Nat.mul_add,Nat.mul_one] at q
        omega
      · exact t
      have q := Nat.mul_le_mul_left (3*m) (show code u (pick j) j+1 ≤ code u (pick i) i from t)
      rw [Nat.mul_add,Nat.mul_one] at q
      omega
    have len := length_eq same
    rw [same] at eq
    rw [len] at same
    have hi := (info i a).2
    rw [len] at hi
    exact ne (separate (info j b).1.1 (info j b).1.2 hi (info j b).2 same
      (low i a) (low j b) (by omega))
  have sub : s.map key ⊆ List.range (3*m*2^(k+1)) := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp hy
    apply List.mem_range.mpr
    have l := Nat.mod_lt i (show 0<3*m by omega)
    have bound := Nat.lt_of_lt_of_le (codeSize u (pick i) i).2
      (Nat.pow_le_pow_right (show 0<2 by decide)
        (show pick i + 1 ≤ k + 1 by have := info i a;omega))
    have q := Nat.mul_le_mul_left (3*m) (show code u (pick i) i+1 ≤ 2^(k+1) from bound)
    rw [Nat.mul_add,Nat.mul_one] at q
    unfold key
    omega
  simpa using inj.length_le_of_subset sub
end Four
