import Core
set_option autoImplicit false
namespace Distinction.Budget
variable {Q X V : Type}

theorem collision (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L) :
    ∃ i j, i < j ∧ j ≤ L.length ∧ q i = q j := by
  apply Classical.byContradiction
  intro h
  have nd : ((List.range (L.length+1)).map q).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj ne eq
    simp only [List.mem_range] at hi hj
    by_cases lt : i < j
    · exact h ⟨i,j,lt,by omega,eq⟩
    · exact h ⟨j,i,by omega,by omega,Eq.symm eq⟩
  have a := nd.length_le_of_subset (l₂ := L) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact cover i)
  simp at a; omega

-- The entire future reuses classes from the first m observations.
theorem fold (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L)
    (next : ∀ i j, q i = q j → q (i+1) = q (j+1)) (b : Nat) :
    ∃ a, a < L.length ∧ q a = q b := by
  obtain ⟨i,j,lt,hj,e⟩ := collision q L cover
  have shift (k : Nat) : q (i+k) = q (j+k) := by
    induction k with
    | zero => exact e
    | succ k ih => exact next _ _ ih
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : b < L.length
    · exact ⟨b,h,rfl⟩
    obtain ⟨a,ha,ea⟩ := ih (i+(b-j)) (by omega)
    exact ⟨a,ha,ea.trans (by simpa only [Nat.add_sub_of_le (show j ≤ b by omega)] using shift (b-j))⟩

-- A one-sided within-class error is paid just once over the whole tail.
theorem tail (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L)
    (next : ∀ i j, q i = q j → q (i+1) = q (j+1))
    (s : Nat → V) (R : V → V → Prop) (mono : ∀ i j, i ≤ j → R (s i) (s j))
    (close : V → V → Prop) (push : ∀ x y z, close x y → R y z → close x z)
    (osc : ∀ i j, q i = q j → close (s j) (s i))
    (t b : Nat) (ht : L.length ≤ t+1) : close (s b) (s t) := by
  obtain ⟨a,ha,e⟩ := fold q L cover next b
  exact push _ _ _ (osc a b e) (mono a t (by omega))

theorem sharp (m : Nat) :
    (∀ i, min i m ∈ List.range (m+1)) ∧
    (∀ i j, min i m = min j m → min (i+1) m = min (j+1) m) ∧
    (∀ i j, i ≤ j → min i m ≤ min j m) ∧
    (∀ i, i < m → min i m < min (i+1) m) := by
  simp only [List.mem_range]
  refine ⟨?_,?_,?_,?_⟩ <;> intros <;> omega

-- Arbitrary, even externally scheduled paths. Count any selected strict jumps.
theorem jumps (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L)
    (s : Nat → V) (inv : ∀ i j, q i = q j → s i = s j)
    (R : V → V → Prop) (mono : ∀ i j, i ≤ j → R (s i) (s j))
    (times : List Nat) (ord : times.Pairwise (· < ·))
    (rise : ∀ i, i ∈ times → ¬ R (s (i+1)) (s i)) :
    times.length + 1 ≤ L.length := by
  have nd : (q 0 :: times.map (fun i => q (i+1))).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      apply rise i hi
      rw [inv _ _ e]
      exact mono 0 i (Nat.zero_le _)
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ord
      intro i j _ hj lt e
      apply rise j hj
      rw [inv _ _ (Eq.symm e)]
      exact mono _ _ lt
  have h := nd.length_le_of_subset (l₂ := L) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact cover 0
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact cover _)
  simpa using h

-- A transport of finite order turns a quotient return into a genuine return.
theorem liftReturn (x : Nat → X) (g : X → X) (a d r : Nat)
    (step : ∀ k, x (a+k+d) = g (x (a+k)))
    (order : orbit g (x a) r = x a) : x (a+r*d) = x a := by
  have h (n : Nat) : x (a+n*d) = orbit g (x a) n := by
    induction n with
    | zero => simp [orbit]
    | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, step, ih, orbit]
  exact (h r).trans order

-- After m-1 even a non-invariant persistent predicate is frozen.
theorem freeze (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L)
    (x : Nat → X) (det : ∀ i j, x i = x j → x (i+1) = x (j+1))
    (transport : ∀ a d, 0 < d → q a = q (a+d) →
      ∃ (g : X → X) (r : Nat), 0 < r ∧ orbit g (x a) r = x a ∧
        ∀ k, x (a+k+d) = g (x (a+k)))
    (P : X → Prop) (keep : ∀ i, P (x i) → P (x (i+1)))
    (t b : Nat) (ht : L.length ≤ t+1) (hb : P (x b)) : P (x t) := by
  obtain ⟨a,j,lt,hj,e⟩ := collision q L cover
  obtain ⟨g,r,hr,ord,step⟩ := transport a (j-a) (by omega) (by rwa [Nat.add_sub_of_le (Nat.le_of_lt lt)])
  let p := r*(j-a)
  have hp : 0 < p := Nat.mul_pos hr (by omega)
  have ret : x (a+p) = x a := liftReturn x g a _ r step ord
  have shift (k : Nat) : x (a+p+k) = x (a+k) := by
    induction k with
    | zero => exact ret
    | succ k ih => exact det _ _ ih
  have many (n : Nat) : x (a+n*p) = x a := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Nat.add_comm (n*p), ← Nat.add_assoc, shift, ih]
  have forward (i j : Nat) (h : i ≤ j) (hi : P (x i)) : P (x j) := by
    induction j with
    | zero => rwa [show 0 = i by omega]
    | succ j ih =>
      by_cases e : i = j+1
      · rwa [← e]
      exact keep j (ih (by omega))
  apply forward a t (by omega)
  rw [← many b]
  have h := Nat.mul_le_mul_left b hp
  exact forward b _ (by omega) hb

-- Autonomy on the quotient is essential to the deadline.
theorem delayed (N : Nat) (h : 0 < N) :
    ∃ q : Nat → Nat, (∀ i, q i ∈ [0,1]) ∧ (∀ i j, i ≤ j → q i ≤ q j) ∧
      q N < q (N+1) ∧ q 0 = q N ∧ q 1 ≠ q (N+1) := by
  refine ⟨fun i => if i ≤ N then 0 else 1, ?_,?_,?_,?_,?_⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil] <;> intros <;> grind

theorem stabilizer (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L)
    (x : Nat → X) (T : X → X) (law : ∀ i, x (i+1) = T (x i))
    (move : ∀ i j, q i = q j → ∃ (g : X → X) (r : Nat), 0 < r ∧
      orbit g (x i) r = x i ∧ g (x i) = x j ∧ ∀ z, g (T z) = T (g z))
    (h : X → X) (comm : ∀ z, h (T z) = T (h z))
    (t b : Nat) (ht : L.length ≤ t+1) (hb : h (x b) = x b) : h (x t) = x t := by
  refine freeze q L cover x ?_ ?_ (fun z => h z = z) ?_ t b ht hb
  · intro i j e
    rw [law,law,e]
  · intro a d _ e
    obtain ⟨g,r,hr,ord,act,c⟩ := move _ _ e
    refine ⟨g,r,hr,ord,?_⟩
    intro k
    induction k with
    | zero => exact act.symm
    | succ k ih =>
      rw [show a+k.succ+d = a+k+d+1 by omega, law, ih, ← c, ← law]
  · intro i hi
    dsimp only at *
    rw [law, comm, hi]

-- A profile of all future observations is determined by its first m entries
-- when the paired histories jointly visit at most m classes.
theorem distinguish (q : Nat → Q) (L : List Q) (cover : ∀ i, q i ∈ L)
    (next : ∀ i j, q i = q j → q (i+1) = q (j+1))
    (u v : Q → V) : (∀ i, u (q i) = v (q i)) ↔
      ∀ i, i < L.length → u (q i) = v (q i) := by
  refine ⟨fun h i _ => h i, ?_⟩
  intro h i
  obtain ⟨a,ha,e⟩ := fold q L cover next i
  rw [← e]
  exact h a ha
end Distinction.Budget
