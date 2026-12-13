module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An exponent-sensitive radical bound for Zaremba's problem

The target uses the actual successive quotients of Euclidean division.
We construct finite positive words ending in a digit at least two,
then prove that Euclid recovers the words exactly.
-/
namespace ProofAtlas500.Zaremba

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- With 0 < a < q these are the partial quotients of a/q after its initial 0. -/
def quotients (q a : ℕ) : List ℕ :=
  if a = 0 then [] else (q / a) :: quotients a (q % a)
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

def Bound (q k : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧ ∀ d ∈ quotients q a, d ≤ k

def act : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], v => v
  | d :: w, v => let t := act w v; (d * t.1 + t.2, t.1)

def den (w : List ℕ) : ℕ := (act w (1,0)).1
def num (w : List ℕ) : ℕ := (act w (1,0)).2

def Valid (k : ℕ) (w : List ℕ) : Prop := ∀ d ∈ w, 1 ≤ d ∧ d ≤ k

instance (k : ℕ) (w : List ℕ) : Decidable (Valid k w) := by
  unfold Valid
  infer_instance

private theorem cons_step {q a d : ℕ} (ha : 0 < a) (hlt : a < q)
    (hd : 1 ≤ d) (cop : Nat.Coprime a q) :
    q < d*q+a ∧ Nat.Coprime q (d*q+a) ∧
      quotients (d*q+a) q = d :: quotients q a := by
  have hq : 0 < q := by omega
  have e : (d*q+a) % q = a := Nat.mul_add_mod_of_lt hlt
  have ed : (d*q+a) / q = d := by
    rw [Nat.mul_comm d q, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt,Nat.add_zero]
  refine ⟨?_,?_,?_⟩
  · have := Nat.mul_le_mul_right q hd
    omega
  · unfold Nat.Coprime
    rw [Nat.gcd_rec,e]
    exact cop
  · rw [quotients,ite_eq_right (by omega : q ≠ 0),ed,e]

theorem recover {k b : ℕ} {w : List ℕ} (h : Valid k w) (hb : 2 ≤ b) :
    let l := w ++ [b]
    0 < num l ∧ num l < den l ∧ Nat.Coprime (num l) (den l) ∧
      quotients (den l) (num l) = l := by
  induction w with
  | nil =>
    have h0 : quotients 1 0 = [] := by rw [quotients]; simp
    have h1 : quotients b 1 = [b] := by
      rw [quotients]
      simp [Nat.mod_one,h0]
    simp [num,den,act,h1]
    omega
  | cons d w ih =>
    have hd := (h d (by simp)).1
    have hw : Valid k w := fun t ht => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨ha,hlt,cop,eq⟩ := ih hw
    obtain ⟨step,co,dig⟩ := cons_step ha hlt hd cop
    refine ⟨lt_trans ha hlt,step,co,?_⟩
    exact dig.trans (congrArg (List.cons d) eq)

theorem fromWord {k q b : ℕ} {w : List ℕ} (h : Valid k w) (hb : 2 ≤ b)
    (hk : b ≤ k) (eq : den (w ++ [b]) = q) : Bound q k := by
  obtain ⟨ha,hlt,cop,dig⟩ := recover h hb
  subst q
  refine ⟨_,ha,hlt,cop,?_⟩
  rw [dig]
  intro d hd
  rcases List.mem_append.mp hd with hd|hd
  · exact (h d hd).2
  · simpa [List.mem_singleton.mp hd] using hk

/-- The two end digits leave room for either type of fold. -/
def Stable (k q : ℕ) : Prop :=
  ∃ (a b : ℕ) (w : List ℕ), 2 ≤ a ∧ a < k ∧ 2 ≤ b ∧ b < k ∧
    Valid k w ∧ den ((a :: w) ++ [b]) = q

theorem Stable.bound {q k : ℕ} (h : Stable k q) : Bound q k := by
  obtain ⟨a,b,w,ha,ha',hb,hb',hw,eq⟩ := h
  refine fromWord ?_ hb hb'.le eq
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hh
  · omega
  exact hw d hh

#print axioms recover
#print axioms Stable.bound


private theorem act_append (u w : List ℕ) (v : ℕ × ℕ) :
    act (u ++ w) v = act u (act w v) := by
  induction u with
  | nil => rfl
  | cons d u ih => simp only [List.cons_append,act,ih]

private def dot (u v : ℕ × ℕ) : ℕ := u.1*v.1 + u.2*v.2

private theorem transpose (w : List ℕ) (u v : ℕ × ℕ) :
    dot u (act w v) = dot (act w.reverse u) v := by
  induction w generalizing u with
  | nil => rfl
  | cons d w ih =>
    rw [List.reverse_cons,act_append,← ih]
    simp only [dot,act]
    ring

private theorem prefix_dot (A B : List ℕ) :
    den (A ++ B) = dot (act A.reverse (1,0)) (act B (1,0)) := by
  rw [← transpose]
  simp [den,act_append,dot]

/-- The fold with multiplier one contracts a middle zero. -/
theorem square_identity (A : List ℕ) (e : ℕ) :
    den (A ++ ([e+3,e+1] ++ A.reverse)) = den (A ++ [e+2]) ^ 2 := by
  rw [prefix_dot,prefix_dot,act_append]
  simp only [dot,act]
  ring

/-- The general middle word inserts exactly z-1 for z = t+2. -/
theorem scaled_identity (A : List ℕ) (e t : ℕ) :
    den (A ++ ([e+2,t+1,1,e+1] ++ A.reverse)) =
      (t+2) * den (A ++ [e+2]) ^ 2 := by
  rw [prefix_dot,prefix_dot,act_append]
  simp only [dot,act]
  ring

private theorem doubled {a b k : ℕ} {w C : List ℕ} (ha : 2 ≤ a) (ha' : a < k)
    (hw : Valid k w) (hc : Valid k C)
    (eq : den ((a :: w) ++ (C ++ (a :: w).reverse)) = b) : Stable k b := by
  refine ⟨a,a,w ++ C ++ w.reverse,ha,ha',ha,ha',?_,?_⟩
  · intro d hd
    simp only [List.mem_append,List.mem_reverse] at hd
    rcases hd with (h|h)|h
    · exact hw d h
    · exact hc d h
    · exact hw d h
  · simpa only [List.reverse_cons,List.append_assoc,List.cons_append] using eq

theorem Stable.fold {k q z : ℕ} (h : Stable k q) (hz : 1 ≤ z) (hk : z ≤ k+1) :
    Stable k (z*q^2) := by
  obtain ⟨a,b,w,ha,ha',hb,hb',hw,eq⟩ := h
  obtain ⟨e,rfl⟩ : ∃ e, b = e+2 := ⟨b-2,by omega⟩
  subst q
  rcases z with _|(_|t)
  · omega
  · rw [Nat.zero_add,one_mul]
    exact doubled (C := [e+3,e+1]) ha ha' hw (by intro d hd; simp at hd; omega) (square_identity _ e)
  · exact doubled (C := [e+2,t+1,1,e+1]) ha ha' hw (by intro d hd; simp at hd; omega) (scaled_identity _ e t)

#print axioms Stable.fold


/-! ### Starting states

A short exceptional denominator can have a bounded expansion but fail
the conditions at the two ends. We retain it until a subsequent fold
can enter the stable class. The same lists work for composite multipliers.
-/

private def exceptions (k : ℕ) : List ℕ :=
  if k = 3 then [1,2,3,4,9,18,27,36,32,48,162,324]
  else if k = 4 then [1,2,3,4,9,32]
  else [1,2,3,4,6]

private def Ready (k q : ℕ) := q ∈ exceptions k ∨ Stable k q

private theorem initial {k : ℕ} : Ready k 1 := by
  left
  unfold exceptions
  split
  · simp
  split <;> simp

private abbrev Seed := ℕ × ℕ × List ℕ

private abbrev Matches (k q : ℕ) (s : Seed) : Prop :=
  2 ≤ s.1 ∧ s.1 < k ∧ 2 ≤ s.2.1 ∧ s.2.1 < k ∧ Valid k s.2.2 ∧
    den ((s.1 :: s.2.2) ++ [s.2.1]) = q

private abbrev Table (k : ℕ) (seed : ℕ → Seed) : Prop :=
  ∀ q ∈ exceptions k, ∀ i ∈ List.range (k+1),
    (i+1)*q^2 ∈ exceptions k ∨ Matches k ((i+1)*q^2) (seed ((i+1)*q^2))

private theorem apply_table {k q z : ℕ} {s : ℕ → Seed} (table : Table k s)
    (hq : q ∈ exceptions k) (hz : 1 ≤ z) (hk : z ≤ k+1) : Ready k (z*q^2) := by
  obtain ⟨i,rfl⟩ : ∃ i, z = i+1 := ⟨z-1,by omega⟩
  rcases table q hq i (List.mem_range.mpr (by omega)) with small|cert
  · exact .inl small
  exact .inr ⟨_,_,_,cert⟩


/-- Each entry lists the first digit, last digit and interior.
The default deliberately fails the endpoint test. -/
private def seed : ℕ → Seed
  | 5 => (2,2,[])
  | 7 => (3,2,[])
  | 8 => (2,2,[1])
  | 9 => (4,2,[])
  | 12 => (2,2,[2])
  | 16 => (2,2,[3])
  | 18 => (3,2,[1,1])
  | 20 => (2,2,[4])
  | 24 => (4,4,[1])
  | 27 => (3,2,[2,1])
  | 28 => (5,2,[1,1])
  | 32 => (4,3,[1,1])
  | 36 => (3,2,[3,1])
  | 45 => (3,2,[4,1])
  | 48 => (2,2,[1,4,1])
  | 54 => (3,2,[5,1])
  | 63 => (5,2,[1,2,1])
  | 64 => (2,2,[1,3,1,1])
  | 72 => (4,4,[4])
  | 80 => (2,2,[1,1,2,1,1])
  | 81 => (2,2,[1,1,1,1,2])
  | 96 => (4,3,[5,1])
  | 108 => (4,2,[1,2,3])
  | 112 => (4,2,[1,6,1])
  | 144 => (4,2,[1,1,1,4])
  | 162 => (3,3,[1,3,3])
  | 180 => (4,2,[2,1,1,3])
  | 216 => (4,2,[2,2,4])
  | 243 => (2,2,[1,1,1,3,1,2])
  | 252 => (5,4,[2,1,3])
  | 324 => (3,3,[1,1,1,3,1,1])
  | 405 => (3,2,[1,4,1,1,2,1])
  | 648 => (2,2,[1,1,2,1,1,3,1,1])
  | 729 => (2,2,[1,1,2,1,3,1,3])
  | 972 => (2,2,[1,1,2,1,2,3,1,1])
  | 1024 => (2,2,[1,3,1,3,3,1,1])
  | 1296 => (2,2,[1,1,2,1,3,3,1,1])
  | 1458 => (2,2,[1,2,1,1,1,3,2,2])
  | 2048 => (2,2,[1,1,2,3,3,1,1,2])
  | 2187 => (2,2,[1,2,2,1,2,3,2,1])
  | 2304 => (2,2,[1,1,1,1,3,1,2,2,2])
  | 2592 => (2,2,[1,3,2,1,1,3,3,1])
  | 2916 => (2,2,[1,3,1,3,2,1,1,1,2])
  | 3072 => (2,2,[2,1,1,1,1,3,1,2,3])
  | 3888 => (2,2,[1,3,2,1,2,3,3,1])
  | 4096 => (2,2,[1,3,1,1,1,3,1,1,3,1])
  | 4608 => (2,2,[1,1,1,3,1,1,1,1,3,3])
  | 5120 => (3,2,[1,3,1,1,1,2,1,2,4])
  | 5184 => (2,2,[1,3,1,2,1,2,2,2,1,1])
  | 6912 => (2,2,[1,3,1,1,2,1,3,2,1,2])
  | 9216 => (2,2,[1,3,1,1,1,1,1,1,1,1,3,1,1])
  | 26244 => (2,2,[1,3,3,1,1,2,1,1,3,2,1,1])
  | 52488 => (2,2,[1,3,2,2,1,1,1,2,1,2,1,2,1,1])
  | 78732 => (2,2,[1,2,1,2,3,1,2,1,1,2,2,1,1,2])
  | 104976 => (2,2,[1,3,1,3,1,1,1,1,1,2,2,2,2,2])
  | 209952 => (2,2,[1,3,1,2,1,1,2,1,1,2,1,3,1,3,1,1])
  | 314928 => (2,2,[1,1,1,3,3,1,3,2,3,1,1,2,1,1,2])
  | 419904 => (2,2,[1,3,1,3,2,1,1,2,1,3,3,1,2,2,1])
  | _ => (0,0,[])

private theorem table3 : Table 3 seed := by decide +kernel
private theorem table4 : Table 4 seed := by decide +kernel
private theorem table5 : Table 5 seed := by decide +kernel
private theorem table6 : Table 6 seed := by decide +kernel


private theorem stable_mono {k l q : ℕ} (h : Stable k q) (hkl : k ≤ l) : Stable l q := by
  obtain ⟨a,b,w,h₁,h₂,h₃,h₄,hw,e⟩ := h
  exact ⟨a,b,w,h₁,lt_of_lt_of_le h₂ hkl,h₃,lt_of_lt_of_le h₄ hkl,
    fun d hd => ⟨(hw d hd).1,le_trans (hw d hd).2 hkl⟩,e⟩

private theorem large_start {k z : ℕ} (hk : 7 ≤ k) (hz : 1 ≤ z) (hz' : z ≤ k+1) :
    Ready k z := by
  by_cases h : z ∈ exceptions k
  · exact .inl h
  simp [exceptions,show k ≠ 3 by omega,show k ≠ 4 by omega] at h
  right
  by_cases odd : z % 2 = 1
  · obtain ⟨a,e⟩ : ∃ a, 2 ≤ a ∧ a < k ∧ z = 2*a+1 := ⟨z/2,by omega⟩
    refine ⟨a,2,[],e.1,e.2.1,by decide,by omega,by simp [Valid],?_⟩
    rw [e.2.2]
    simp [den,act,mul_comm]
  by_cases four : z % 4 = 0
  · obtain ⟨m,hm,hm',e⟩ : ∃ m, 1 ≤ m ∧ m ≤ k ∧ z = 4*m+4 := ⟨z/4-1,by omega⟩
    refine ⟨2,2,[m],by decide,by omega,by decide,by omega,by simpa [Valid] using And.intro hm hm',?_⟩
    rw [e]
    simp [den,act]
    ring
  by_cases ten : z = 10
  · subst z
    exact ⟨3,3,[],by decide,by omega,by decide,by omega,by simp [Valid],by decide⟩
  by_cases six : z % 8 = 6
  · obtain ⟨m,hm,hm',e⟩ : ∃ m, 1 ≤ m ∧ m ≤ k ∧ z = 8*m+6 := ⟨z/8,by omega⟩
    refine ⟨2,4,[m],by decide,by omega,by decide,by omega,by simpa [Valid] using And.intro hm hm',?_⟩
    rw [e]
    simp [den,act]
    ring
  obtain ⟨m,hm,hm',e⟩ : ∃ m, 1 ≤ m ∧ m ≤ k ∧ z = 8*m+10 := ⟨z/8-1,by omega⟩
  refine ⟨2,3,[m,1],by decide,by omega,by decide,by omega,?_,?_⟩
  · intro d hd
    simp at hd
    omega
  rw [e]
  simp [den,act]
  ring

private theorem large_step {q k z : ℕ} (hk : 7 ≤ k) (hq : q ∈ exceptions k)
    (hz : 1 ≤ z) (hz' : z ≤ k+1) : Ready k (z*q^2) := by
  simp [exceptions,show k ≠ 3 by omega,show k ≠ 4 by omega] at hq
  by_cases one : q = 1
  · simpa [one] using large_start hk hz hz'
  by_cases single : z = 1
  · subst z
    rcases hq with h|rfl|rfl|rfl|rfl
    · contradiction
    · left
      simp [exceptions,show k ≠ 3 by omega,show k ≠ 4 by omega]
    · exact .inr (stable_mono (k := 5)
        ⟨4,2,[],by decide,by decide,by decide,by decide,by decide,by decide⟩ (by omega))
    · exact .inr (stable_mono (k := 5)
        ⟨2,2,[3],by decide,by decide,by decide,by decide,by decide,by decide⟩ (by omega))
    · exact .inr (stable_mono (k := 5)
        ⟨3,2,[3,1],by decide,by decide,by decide,by decide,by decide,by decide⟩ (by omega))
  obtain ⟨t,rfl⟩ : ∃ t, z = t+2 := ⟨z-2,by omega⟩
  right
  by_cases two : q = 2
  · subst q
    refine ⟨2,2,[t+1],by decide,by omega,by decide,by omega,?_,?_⟩
    · intro d hd
      simp at hd
      omega
    simp [den,act]
    ring
  obtain ⟨b,rfl⟩ : ∃ b, q = b+3 := ⟨q-3,by omega⟩
  refine ⟨b+3,b+2,[t+1,1],by omega,by omega,by omega,by omega,?_,?_⟩
  · intro d hd
    simp at hd
    omega
  simp [den,act]
  ring

private theorem advance {q k z : ℕ} (hk : 3 ≤ k) (hq : Ready k q)
    (hz : 1 ≤ z) (hz' : z ≤ k+1) : Ready k (z*q^2) := by
  rcases hq with h|h
  · have : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k := by omega
    rcases this with rfl|rfl|rfl|rfl|big
    · exact apply_table table3 h hz hz'
    · exact apply_table table4 h hz hz'
    · exact apply_table table5 h hz hz'
    · exact apply_table table6 h hz hz'
    exact large_step big h hz hz'
  exact .inr (h.fold hz hz')

private theorem finish {q k : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (state : Ready k q) :
    Bound q k := by
  rcases state with h|h
  · by_cases six : q = 6
    · subst q
      have h5 : 5 ≤ k := by
        by_contra ht
        have : k = 3 ∨ k = 4 := by omega
        rcases this with rfl|rfl <;> simp [exceptions] at h
      exact fromWord (b := 5) (w := [1]) (by simp [Valid]; omega) (by decide) h5 (by decide)
    have sm : q ∈ exceptions 3 := by
      by_cases e : k = 3
      · rwa [← e]
      by_cases f : k = 4
      · subst k
        simp [exceptions] at h ⊢
        omega
      simp [exceptions,e,f] at h ⊢
      omega
    have m : Bound q 3 := by
      simp [exceptions] at sm
      rcases sm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · omega
      · exact fromWord (w := []) (b := 2) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := []) (b := 3) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [1]) (b := 3) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [1,3]) (b := 2) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [3,1,1]) (b := 2) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [3,2,1]) (b := 2) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [3,3,1]) (b := 2) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [1,3,1,1]) (b := 3) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [1,3,2,1]) (b := 3) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [3,1,3,3]) (b := 3) (by decide) (by decide) (by decide) (by decide)
      · exact fromWord (w := [3,1,1,1,3,1,1]) (b := 3) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨a,ha,lt,co,d⟩ := m
    exact ⟨a,ha,lt,co,fun x hx => le_trans (d x hx) hk⟩
  exact h.bound


/-! ### Reading the exponents one binary column at a time -/

/-- Product of the bases whose exponents have bit i set. -/
def column (S : Finset ℕ) (e : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (e p / 2^i % 2)

private theorem shift (S : Finset ℕ) (e : ℕ → ℕ) (i : ℕ) :
    column S (fun p => e p / 2) i = column S e (i+1) := by
  simp only [column,Nat.div_div_eq_div_mul,pow_succ']

private theorem split (S : Finset ℕ) (e : ℕ → ℕ) :
    (∏ p ∈ S, p ^ e p) = column S e 0 * (∏ p ∈ S, p ^ (e p / 2))^2 := by
  simp only [column,pow_zero,Nat.div_one,← Finset.prod_pow,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul,← pow_add, Nat.mul_comm (e p / 2) 2, Nat.mod_add_div]

private theorem build {S : Finset ℕ} {k : ℕ} (hk : 3 ≤ k)
    (hp : ∀ p ∈ S, 0 < p) (n : ℕ) (e : ℕ → ℕ)
    (ht : ∀ p ∈ S, e p ≤ n) (hc : ∀ i, column S e i ≤ k+1) :
    Ready k (∏ p ∈ S, p ^ e p) := by
  induction n generalizing e with
  | zero =>
    have h : (∏ p ∈ S, p ^ e p) = 1 := by
      apply Finset.prod_eq_one
      intro p h
      rw [Nat.eq_zero_of_le_zero (ht p h),pow_zero]
    rw [h]
    exact initial
  | succ n ih =>
    have lo : 1 ≤ column S e 0 :=
      Finset.prod_pos fun p h => Nat.pow_pos (hp p h)
    have prev := ih (fun p => e p / 2)
      (fun p h => by have := ht p h; omega)
      (fun i => by rw [shift]; exact hc _)
    rw [split S e]
    exact advance hk prev lo (hc 0)

/-- No primality assumption is needed for this version. -/
theorem column_bound {S : Finset ℕ} {k : ℕ} (e : ℕ → ℕ) (hk : 3 ≤ k)
    (hp : ∀ p ∈ S, 0 < p) (hq : 2 ≤ ∏ p ∈ S, p ^ e p)
    (hc : ∀ i, column S e i ≤ k+1) : Bound (∏ p ∈ S, p ^ e p) k :=
  finish hk hq (build hk hp (S.sup e) e (fun _ h => Finset.le_sup h) hc)

/-- A pointwise sharpening of the radical theorem. Only the product
within a single binary column of prime valuations matters. -/
theorem binary_bound {q k : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k)
    (hc : ∀ i, column q.primeFactors q.factorization i ≤ k+1) : Bound q k := by
  have eq := Nat.prod_primeFactors_pow_factorization (n := q) (by omega)
  have h := column_bound q.factorization hk (fun _ hp => Nat.pos_of_mem_primeFactors hp)
    (hq.trans eq.le) hc
  rw [← eq] at h
  exact h


/-- Product of distinct primes dividing q. -/
def rad (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p

theorem column_le_rad (q i : ℕ) : column q.primeFactors q.factorization i ≤ rad q := by
  apply Finset.prod_le_prod
  intro p hp
  have := Nat.pos_of_mem_primeFactors hp
  rcases (show q.factorization p / 2^i % 2 = 0 ∨ q.factorization p / 2^i % 2 = 1 by omega)
    with e|e
  · rw [e,pow_zero]
    exact this
  · rw [e,pow_one]

theorem radical_all {q : ℕ} (hq : 2 ≤ q) : Bound q (max 3 (rad q - 1)) := by
  apply binary_bound hq (by omega)
  intro i
  have := column_le_rad q i
  omega

private theorem small_rad {q : ℕ} (hq : 2 ≤ q) (hr : rad q < 4) :
    (∃ n : ℕ, q = 2^n) ∨ (∃ n : ℕ, q = 3^n) := by
  have hp : (rad q).primeFactors = q.primeFactors := Nat.primeFactors_prod_primeFactors q
  have eq := Nat.prod_primeFactors_pow_factorization (n := q) (by omega)
  have hpos : 0 < rad q := Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h
  have h : rad q = 1 ∨ rad q = 2 ∨ rad q = 3 := by omega
  rcases h with h|h|h
  · rw [h,Nat.primeFactors_one] at hp
    rw [← hp,Finset.prod_empty] at eq
    omega
  · rw [h,Nat.prime_two.primeFactors] at hp
    rw [← hp,Finset.prod_singleton] at eq
    exact .inl ⟨_,eq⟩
  · rw [h,Nat.prime_three.primeFactors] at hp
    rw [← hp,Finset.prod_singleton] at eq
    exact .inr ⟨_,eq⟩

/-- Shulga, *Radical bound for Zaremba's conjecture*, Theorem 1.2.
The complete conclusion is expanded here to expose the exact quantifiers. -/
theorem shulga (q : ℕ) (hq : 2 ≤ q) (h2 : ∀ n : ℕ, q ≠ 2^n) (h3 : ∀ n : ℕ, q ≠ 3^n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.Coprime a q ∧
      ∀ d ∈ quotients q a, d ≤ (∏ p ∈ q.primeFactors, p) - 1 := by
  have hr : 4 ≤ rad q := by
    by_contra h
    rcases small_rad hq (by omega) with ⟨n,e⟩|⟨n,e⟩
    · exact h2 n e
    · exact h3 n e
  have h := radical_all hq
  rw [max_eq_right (by omega : 3 ≤ rad q - 1)] at h
  exact h

#print axioms column_bound
#print axioms binary_bound
#print axioms radical_all
#print axioms shulga


/-! ### Infinite families -/

/-- The radical bound specializes to all positive powers of any prime. -/
theorem prime_powers {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    Bound (p^n) (max 3 (p-1)) := by
  have e : rad (p^n) = p := by
    rw [rad,Nat.primeFactors_pow p (by omega : n ≠ 0),hp.primeFactors,Finset.prod_singleton]
  have h := radical_all (q := p^n) (hp.two_le.trans (Nat.le_self_pow (by omega) _))
  rwa [e] at h

theorem eleven_all (n : ℕ) (hn : 1 ≤ n) : Bound (11^n) 10 :=
  prime_powers (p := 11) (by decide) hn

/-- A fold with multiplier p places p-1 at the centre. -/
theorem odd_fold_wall (p : ℕ) (hp : 7 ≤ p) : ¬ (p-1 ≤ 5) := by omega

theorem Stable.tower {k q : ℕ} (h : Stable k q) (j : ℕ) :
    Stable k (q ^ (2^j)) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ, pow_mul]
    simpa only [one_mul] using ih.fold (z := 1) (by decide) (by omega)

private theorem from_table {p N : ℕ} {s : ℕ → Seed}
    (tbl : ∀ i ∈ List.range N, Matches 5 (p^(2*i+1)) (s (2*i+1)))
    (m : ℕ) : 1 ≤ m → m ≤ 2*N → Stable 5 (p^m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hs
    by_cases he : m % 2 = 0
    · have h := ih (m/2) (by omega) (by omega) (by omega)
      have eq : p ^ m = (p ^ (m/2))^2 := by rw [← pow_mul, show m/2*2 = m by omega]
      rw [eq]
      simpa only [one_mul] using h.fold (z := 1) (by decide) (by decide)
    · obtain ⟨i,rfl⟩ : ∃ i, m = 2*i+1 := ⟨m/2,by omega⟩
      have h := tbl i (List.mem_range.mpr (by omega))
      exact ⟨_,_,_,h⟩

#print axioms prime_powers
#print axioms eleven_all
#print axioms Stable.tower


private def sevenSeed : ℕ → Seed
  | 1 => (3,2,[])
  | 3 => (3,2,[1,5,1,5])
  | 5 => (3,3,[1,5,1,1,1,4,1,1,4,1])
  | 7 => (3,2,[1,5,1,5,4,2,2,2,1,1,2,4,1])
  | 9 => (3,4,[1,5,1,5,1,4,1,2,2,3,1,1,5,5,2,1,1])
  | 11 => (3,4,[5,5,2,1,5,5,4,2,2,1,1,1,2,1,2,1,1,3,3,1,1])
  | 13 => (3,2,[2,1,2,1,2,1,1,1,2,2,1,4,2,1,4,4,2,1,1,2,2,1,1,1,1,2,1,4,1,1,5])
  | 15 => (2,4,[1,1,1,2,1,1,1,3,2,1,3,5,3,1,1,4,1,3,1,1,1,5,1,2,5,2,1,1,3,2,1,1,1,4,1])
  | 17 => (4,2,[4,2,3,2,1,2,1,1,2,4,4,2,4,1,2,3,1,1,2,1,2,1,4,2,1,1,4,2,1,1,5,4,2,1,4])
  | 19 => (4,2,[1,1,2,4,3,2,1,2,1,2,4,3,2,1,3,2,2,1,1,5,1,1,3,1,2,1,3,1,5,1,1,2,1,1,1,1,1,1,1,1,2,1,1,3,1,1,1,1])
  | 21 => (2,3,[4,4,5,1,3,5,1,3,1,1,1,1,1,5,1,3,3,3,3,1,4,3,2,3,4,4,1,1,2,1,2,2,5,3,1,1,1,2,1,4,1,1,2])
  | 23 => (3,4,[1,1,2,4,4,3,1,2,2,5,1,2,5,1,1,1,5,2,3,4,1,2,1,2,5,2,5,4,4,2,2,1,1,1,1,3,1,3,1,1,1,5,1,4,3,2,1])
  | 25 => (3,2,[1,2,2,5,1,2,1,2,4,1,1,2,3,1,3,5,1,1,3,4,1,1,2,2,1,3,3,1,1,1,4,2,4,2,3,2,2,2,1,1,1,2,1,3,2,2,1,1,3,1,1,3,1,1,1,2,1,2,1])
  | 27 => (4,4,[5,2,2,2,1,1,2,3,2,3,4,1,2,2,5,1,1,4,4,4,1,5,1,2,2,1,4,3,4,1,1,2,1,4,4,2,3,1,1,3,1,1,4,1,4,1,1,1,1,3,1,1,1,5,1,4,1])
  | 29 => (3,4,[2,4,2,2,2,4,5,1,2,2,5,4,1,3,1,2,1,3,1,4,1,4,3,1,1,2,1,1,4,4,1,3,2,3,3,1,3,1,1,1,2,4,2,1,1,1,5,1,1,3,2,1,1,1,1,1,1,3,1,2,3,2,3,1])
  | 31 => (2,2,[5,1,4,1,1,1,1,2,1,1,1,1,1,2,5,4,2,1,1,1,4,3,2,2,3,4,3,2,1,5,2,4,1,3,2,2,2,3,1,4,4,1,1,2,1,4,2,1,4,4,1,2,1,2,1,2,5,3,1,1,1,2,1,2,2,1,3,4])
  | 33 => (4,2,[1,2,2,5,1,3,5,5,2,1,2,4,2,5,1,4,2,3,2,1,1,3,2,2,2,2,3,4,4,1,3,1,5,1,2,1,5,3,1,1,2,2,2,3,1,1,1,1,5,1,4,1,2,3,4,1,1,1,1,1,3,5,2,1,2,1,1,4,2,1])
  | 35 => (4,2,[3,1,3,1,2,4,2,1,2,3,1,3,1,1,1,5,3,1,3,5,1,1,2,3,1,1,3,1,1,5,3,1,1,2,2,1,2,2,4,2,1,1,1,1,1,1,2,1,1,2,5,1,1,1,2,2,1,1,1,3,1,4,2,4,1,3,1,5,1,3,1,2,3,3,1,2,1,1,1,2,1,1,2,1,1])
  | 37 => (4,2,[1,1,3,5,1,5,2,4,4,5,1,1,1,4,1,2,3,4,3,1,2,4,1,1,1,3,1,2,1,3,5,2,5,1,4,2,5,1,3,1,2,1,5,1,2,1,1,1,1,1,2,1,1,5,5,2,2,2,1,5,1,1,1,1,1,2,1,3,4,1,3,4,4,1,5,2,4,1,2])
  | 39 => (2,3,[2,4,1,2,2,4,1,2,3,1,1,2,1,3,1,1,4,3,4,1,4,2,2,1,5,4,2,3,1,1,2,5,2,1,5,1,2,5,1,5,3,2,3,1,1,2,3,1,1,4,5,1,1,1,2,3,1,2,2,3,3,5,5,3,5,1,2,1,2,1,1,3,4,2,3,1,4,1,2,4])
  | 41 => (3,2,[3,2,1,4,2,2,4,1,2,1,5,1,1,3,1,2,1,1,1,4,2,2,1,3,5,1,1,1,1,1,1,1,2,3,2,1,1,4,3,1,1,5,2,1,1,1,1,1,4,2,2,1,4,1,1,2,1,2,1,1,1,2,5,1,1,1,2,2,3,3,2,5,2,3,2,1,1,1,3,4,1,1,3,2,3,5,2,3,1,4,5,3,1,2])
  | 43 => (2,2,[2,1,5,3,1,5,5,1,4,3,4,4,1,1,1,1,4,1,1,1,5,1,4,2,1,4,1,1,1,1,1,1,2,2,1,1,1,1,5,1,3,1,5,1,1,5,3,1,3,1,2,1,1,1,1,1,1,5,1,2,2,4,3,5,1,1,3,1,3,2,2,5,1,1,3,1,3,2,2,1,5,1,2,1,1,3,1,1,4,1,2,4,1,3,1,4,2,1,1,2])
  | 45 => (3,3,[4,5,2,1,2,3,1,1,5,1,1,2,1,2,1,1,1,2,1,2,4,1,4,1,1,1,1,3,2,3,3,1,4,1,1,3,3,4,2,1,4,1,1,5,3,1,1,4,1,1,5,2,2,3,1,5,1,1,4,1,1,1,5,4,3,4,1,1,1,4,1,1,2,1,1,4,1,1,1,1,1,2,2,3,1,4,2,1,1,1,4,2,2,2,5,2,2,1,1,1,2,3,1,1])
  | 47 => (3,2,[1,4,5,3,2,4,4,1,4,1,1,1,2,5,1,3,4,2,2,3,5,2,1,3,3,3,2,2,1,1,3,1,3,4,4,1,3,1,5,4,2,1,2,2,5,2,1,1,1,2,1,3,1,2,1,3,4,3,3,5,3,4,1,2,2,1,3,3,2,1,3,2,2,1,1,4,5,1,1,1,2,4,2,1,1,1,1,2,1,3,5,2,2,1,1,1,2,1,1,1])
  | 49 => (2,3,[3,4,1,3,1,1,2,1,5,1,2,2,3,4,1,2,1,1,4,4,3,3,2,4,1,4,2,1,2,3,1,5,2,3,2,4,5,3,2,4,1,5,1,3,2,3,4,1,1,2,3,2,1,4,4,4,1,1,4,5,1,5,3,4,2,1,2,3,1,3,3,1,1,3,1,2,1,2,4,4,1,1,5,1,1,1,2,1,3,1,4,1,1,1,1,1,1,1,2,1,2,3,1,3])
  | 51 => (2,2,[1,2,2,2,4,5,3,3,4,2,4,1,1,1,2,1,5,1,3,2,3,5,2,1,5,1,5,1,1,1,1,1,5,1,4,4,2,3,1,5,4,1,1,1,5,2,1,1,2,2,2,1,2,1,1,1,2,1,2,5,5,5,4,1,2,2,1,2,1,4,3,4,1,1,3,1,3,1,1,1,4,1,1,1,3,2,1,3,1,4,1,1,1,2,1,5,1,2,2,1,5,2,1,2,1,2,2,3,1,4,1,1,1,2,1])
  | 53 => (4,3,[2,5,5,3,5,1,1,1,3,1,2,1,1,1,3,2,5,2,2,1,1,3,3,4,1,3,2,1,1,4,4,5,2,1,1,5,5,2,3,2,5,1,2,1,3,3,1,2,1,2,5,2,1,1,5,1,1,5,3,1,3,1,4,3,1,5,1,2,1,2,1,1,1,1,2,1,1,3,5,1,2,2,1,3,1,1,2,4,4,2,4,1,1,1,1,5,3,2,5,4,1,2,1,4,1,5,2,1,4,1,2,1,1,1])
  | 55 => (2,4,[2,1,5,2,2,1,4,5,1,4,1,2,1,2,2,3,2,1,1,4,5,5,5,1,5,2,3,1,2,2,4,4,5,1,2,1,2,3,4,3,3,5,3,1,1,3,5,2,2,1,3,4,2,1,2,3,4,3,4,2,1,2,1,4,1,1,4,2,1,2,1,3,1,5,1,2,1,4,2,3,2,1,1,1,2,2,2,1,2,1,3,2,1,2,1,3,2,3,1,1,1,2,1,2,3,1,1,4,1,1,1,3,1,2,2,1,2,2])
  | 57 => (2,4,[3,1,2,3,5,2,4,4,1,1,3,4,4,1,5,2,1,1,1,4,1,4,1,4,3,2,2,2,4,2,4,5,1,5,5,1,4,1,3,5,1,5,4,1,5,1,3,1,3,1,1,4,1,3,1,5,1,1,1,1,1,2,1,2,1,1,1,1,2,1,3,1,1,2,1,3,5,1,1,1,1,3,2,3,4,5,1,4,1,2,1,3,1,1,2,1,1,4,1,1,2,1,2,1,4,2,3,1,2,1,1,1,1,3,2,5,4,2,1,1,3,3,1,1,2,1,1,1])
  | 59 => (2,2,[1,5,1,1,2,1,1,5,4,5,2,1,3,1,1,1,3,1,3,2,1,1,2,1,1,2,2,1,1,3,1,4,1,1,5,2,2,3,4,2,1,1,4,5,3,2,3,1,1,5,2,2,5,3,1,1,5,2,4,1,3,2,3,3,1,1,1,1,5,2,2,2,2,2,1,2,2,1,2,1,1,3,1,1,5,4,1,4,3,1,2,3,3,2,1,3,5,2,2,3,3,2,5,4,1,3,1,1,2,1,5,1,3,4,3,1,4,2,1,1,3,5,2,1,1,2,3])
  | 61 => (3,2,[1,2,3,2,3,1,5,3,3,1,4,5,3,1,3,1,1,1,3,1,4,1,1,4,2,2,3,5,3,3,1,2,4,4,2,1,1,1,3,5,1,4,1,2,1,4,1,1,5,4,2,1,3,1,1,1,1,5,4,1,3,1,3,3,1,3,2,1,3,2,5,1,3,1,2,2,3,2,3,4,1,2,2,3,2,1,1,1,1,3,1,3,5,1,4,4,5,1,3,1,1,2,1,1,2,2,2,4,2,1,1,3,1,1,1,1,2,1,3,1,1,1,3,1,3,3,2,1,4,5,3,1,2])
  | 63 => (3,3,[5,2,2,5,1,4,1,1,2,2,1,2,1,2,1,3,2,2,1,1,1,2,4,4,3,5,2,1,1,1,3,3,1,1,1,1,4,5,1,3,1,3,1,3,4,1,2,1,2,2,4,5,1,1,3,3,4,1,5,3,3,1,2,1,3,3,1,1,2,2,3,4,3,2,1,2,1,1,2,5,1,2,4,3,4,1,4,2,3,5,1,2,1,4,2,4,1,5,1,2,1,1,1,4,4,2,4,1,1,4,2,1,1,2,4,1,2,2,1,1,1,1,2,1,4,1,3,1,1,1,1,1,1,5,1,1,2,2,3,1])
  | 65 => (3,4,[2,2,2,5,5,5,3,4,2,1,5,2,2,5,1,2,1,1,1,1,1,3,3,3,2,2,4,5,5,1,1,1,3,2,3,2,1,1,4,1,2,1,1,1,4,4,1,4,3,2,2,2,2,1,3,2,1,2,4,1,1,1,2,1,1,3,2,2,1,5,3,3,1,4,5,1,3,2,4,4,2,3,1,2,3,1,2,2,2,2,1,1,4,1,5,4,1,5,5,1,2,1,5,1,1,3,2,2,1,5,3,1,4,1,1,1,1,1,1,5,1,1,4,2,2,1,2,3,4,1,2,4,1,5,1,1,3,1])
  | 67 => (2,2,[1,4,5,4,2,4,5,2,2,1,1,2,1,1,5,1,1,1,5,2,2,4,1,4,1,1,3,1,5,2,4,1,3,1,4,1,5,3,2,1,1,1,1,2,5,1,4,1,2,5,1,2,1,4,2,1,4,2,5,1,2,2,1,4,1,3,5,2,1,3,4,1,1,1,1,2,1,1,1,1,1,4,5,1,2,2,1,4,2,1,5,1,3,4,1,2,2,1,2,1,2,1,3,1,1,1,1,1,3,1,1,1,3,1,3,3,1,1,3,5,5,1,1,5,1,3,1,5,2,3,4,1,2,4,1,3,1,3,2,2,5,5,3,1,4,1,1,2])
  | _ => (0,0,[])

private theorem sevenTable : ∀ i ∈ List.range 34,
    Matches 5 (7^(2*i+1)) (sevenSeed (2*i+1)) := by decide +kernel

/-- All exponents with odd part at most 67. -/
theorem seven_towers (c j : ℕ) (hc : 1 ≤ c) (ht : c ≤ 68) :
    Bound (7 ^ (c*2^j)) 5 := by
  rw [pow_mul]
  exact ((from_table sevenTable c hc ht).tower j).bound

#print axioms seven_towers


private def elevenSeed : ℕ → Seed
  | 1 => (3,2,[1])
  | 3 => (3,3,[1,4,1,2,2,1,1])
  | 5 => (4,2,[2,3,1,3,1,2,3,1,3,1,1,3])
  | 7 => (3,2,[1,4,1,1,1,3,4,2,1,2,2,2,1,1,2,1,4,4])
  | 9 => (3,4,[3,2,1,1,1,3,5,3,1,3,1,1,1,1,2,2,3,2,3,1,2,2,2])
  | 11 => (3,3,[5,5,2,1,5,1,1,5,5,1,3,1,3,1,2,2,3,1,3,1,1,1,3,1,5,3])
  | 13 => (3,2,[2,1,2,1,2,1,1,1,2,2,1,4,1,1,2,3,1,2,1,4,1,1,2,2,2,2,2,5,2,1,5,2,1,1,1,5,1,1])
  | 15 => (2,3,[1,1,1,2,1,1,1,3,2,1,3,5,3,2,4,5,3,1,1,2,1,3,1,1,1,2,3,2,3,1,1,2,2,1,1,2,1,2,3,2,1,1,2])
  | 17 => (4,4,[4,2,3,2,1,2,1,1,2,4,4,2,3,4,4,2,2,1,1,1,1,3,1,1,1,3,4,2,1,1,3,4,2,2,2,2,2,5,1,3,4,1])
  | 19 => (4,4,[1,1,2,4,3,2,1,2,1,2,4,3,2,1,3,2,1,2,1,2,1,1,4,4,3,5,1,5,1,1,5,2,1,1,2,3,2,1,1,2,1,1,1,1,5,1,1,5,1,2,2,1])
  | 21 => (2,2,[4,4,2,5,2,5,1,2,1,1,3,4,1,1,2,2,1,4,4,4,1,1,1,4,5,1,1,2,1,4,1,1,3,1,1,4,1,1,1,1,1,2,2,4,2,1,1,2,1,2,4,3,1,3,3,2,1])
  | 23 => (3,2,[1,1,2,4,4,3,1,2,2,5,1,2,5,1,1,1,5,4,1,4,3,4,2,1,1,1,1,2,2,1,1,4,3,1,1,1,3,1,3,3,2,2,3,4,1,1,1,1,1,1,4,1,1,2,1,2,3,3,1,2,5,1,1,1])
  | 25 => (3,2,[1,2,2,5,1,2,1,2,4,1,1,2,3,1,3,5,1,1,3,4,3,2,1,5,3,1,5,5,2,1,2,1,1,1,1,5,2,1,1,1,4,5,1,4,1,1,1,4,1,5,5,1,3,1,2,3,1,4,1,4,4,1,3,2,1,1])
  | 27 => (4,2,[5,2,2,2,1,1,2,3,2,3,4,1,2,2,5,1,1,4,4,1,5,3,1,5,2,2,4,1,3,3,2,1,3,1,1,5,3,5,4,1,4,5,4,2,1,2,2,2,4,2,2,2,1,5,1,1,2,5,5,1,3,3,3])
  | 29 => (4,2,[1,3,2,1,3,4,4,1,1,1,5,2,3,1,5,3,4,2,5,1,2,4,4,2,4,5,2,1,2,4,5,1,2,1,1,2,1,2,5,1,2,2,3,3,1,2,4,1,5,5,2,4,2,2,2,1,3,1,2,2,1,1,1,1,2,1,2,1,2,3,1,2,1,1,1])
  | 31 => (2,3,[5,1,4,1,1,1,1,2,1,1,1,1,1,2,5,4,2,1,1,1,4,3,2,2,3,4,3,2,2,2,4,3,2,5,3,4,2,5,1,2,1,3,1,2,5,4,1,4,1,1,3,5,5,1,2,1,1,5,1,2,2,3,2,1,2,3,4,3,2,2,1,3,1,2,1,2,1,2,4,1])
  | 33 => (4,2,[1,2,2,5,1,3,5,5,2,1,2,4,2,5,1,4,2,3,2,1,1,3,2,2,1,3,1,3,2,2,5,1,5,4,2,2,2,1,3,2,2,3,2,2,4,2,1,1,1,2,3,2,1,2,1,3,1,1,3,5,1,4,5,5,1,1,3,3,1,2,1,1,3,3,1,5,1,5,2,1,1,5,3])
  | 35 => (4,2,[3,1,3,1,2,4,2,1,2,3,1,3,1,1,1,5,3,1,3,5,1,1,2,3,1,1,3,1,1,5,3,1,2,1,1,1,5,3,4,2,1,4,1,1,2,4,2,1,1,5,1,2,1,1,1,2,2,3,3,2,1,1,1,2,4,2,2,1,3,2,1,1,2,1,1,1,1,2,3,2,3,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,2,2,3,2,2,2,1])
  | 37 => (4,3,[1,1,3,5,1,5,2,4,4,5,1,1,1,4,1,2,3,4,3,1,2,4,1,1,1,3,1,2,1,3,3,1,1,1,2,2,2,5,1,2,1,1,1,1,2,4,1,3,1,1,5,1,1,1,1,1,1,3,4,5,1,1,3,5,1,1,1,2,2,1,1,1,1,3,1,5,1,2,2,5,2,2,4,1,2,2,1,5,4,5,4,1,2,3,2,2,2,2,1,1,3])
  | 39 => (2,2,[2,4,1,2,2,4,1,2,3,1,1,2,1,3,1,1,4,3,4,1,4,2,2,1,5,4,2,3,1,1,2,5,4,3,2,4,3,4,1,1,1,1,1,2,1,1,2,1,1,2,1,2,3,1,3,1,1,1,1,1,1,1,3,4,1,1,2,4,1,4,4,1,2,1,1,3,1,1,5,3,1,5,4,2,1,1,1,1,1,1,3,1,3,1,1,3,1,3,1,1,2,5,1,1,1,1,1,1,1,1,1,2,3,1,1,1])
  | 41 => (3,3,[3,2,1,4,2,2,4,1,2,1,5,1,1,3,1,2,1,1,1,4,2,2,1,3,5,1,1,1,1,1,1,1,2,3,2,1,1,4,1,2,4,1,1,1,4,1,5,3,3,4,1,1,1,1,1,1,2,2,4,5,2,1,2,2,1,1,2,2,1,2,3,4,3,1,2,2,5,1,2,2,2,5,5,1,2,1,2,1,2,5,1,1,3,5,5,2,4,1,1,2,1,4,3,1,3,2,2,1,3,1,3,4])
  | 43 => (2,2,[2,1,5,3,1,5,5,1,4,3,4,4,1,1,1,1,4,1,1,1,5,1,4,2,1,4,1,1,1,1,1,1,2,2,1,1,1,1,5,3,3,5,1,1,1,3,4,1,1,1,1,1,1,2,2,2,3,3,2,1,1,1,5,1,1,4,1,1,1,1,2,4,1,2,1,1,2,1,1,1,2,3,1,2,1,1,1,2,1,1,4,1,2,1,2,1,1,4,1,1,2,3,2,3,5,2,5,3,2,5,1,3,3,3,3,1,4,1,3,1,2,1,1,1,5])
  | 45 => (3,2,[4,5,2,1,2,3,1,1,5,1,1,2,1,2,1,1,1,2,1,2,4,1,4,1,1,1,1,3,2,3,3,1,4,1,1,3,3,4,2,1,5,3,2,3,1,1,2,5,2,2,1,1,1,1,3,2,5,1,2,2,3,1,2,1,1,1,4,3,3,4,3,3,5,4,1,2,4,1,1,1,2,2,1,1,2,5,1,3,2,2,1,1,4,1,1,2,1,4,1,2,2,1,3,5,3,1,4,2,2,3,2,4,3,1,1,1,1,2,1,2,1,2,2,1,1])
  | 47 => (3,3,[1,4,5,3,2,4,4,1,4,1,1,1,2,5,1,3,4,2,2,3,5,2,1,3,3,3,2,2,1,1,3,1,3,4,2,1,2,3,2,5,1,4,3,2,5,2,4,1,1,4,1,2,2,1,3,1,5,3,1,2,2,2,3,3,1,4,1,3,1,1,1,2,2,1,1,2,1,1,1,2,1,5,1,3,3,3,2,1,1,3,1,2,2,1,3,3,1,1,5,3,1,1,3,4,5,1,4,1,4,1,4,1,1,1,3,5,3,1,3,1,4,1,2])
  | 49 => (2,2,[3,4,1,3,1,1,2,1,5,1,2,2,3,4,1,2,1,1,4,4,3,3,2,4,1,4,2,1,2,3,1,5,2,3,2,4,5,5,4,2,1,1,1,2,1,2,1,1,3,2,1,1,2,1,3,1,1,1,1,1,4,4,3,1,5,1,5,4,2,2,1,3,3,4,1,2,4,4,1,1,1,1,5,1,2,2,2,1,3,3,1,2,1,2,1,2,3,1,1,1,4,2,2,1,3,1,2,2,3,1,1,2,4,4,1,2,2,1,1,1,2,2,1,5,2,1,3,2,2,4,1,1,4,1])
  | 51 => (2,4,[1,2,2,2,4,5,3,3,4,2,4,1,1,1,2,1,5,1,3,2,3,5,2,1,5,1,5,1,1,1,1,1,5,1,4,4,2,3,1,5,1,3,5,5,1,5,1,4,1,5,4,1,1,2,3,1,1,1,1,1,1,3,2,2,1,5,1,1,2,3,1,3,1,1,1,5,1,3,2,2,1,5,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,3,4,2,1,1,1,2,5,1,1,1,4,4,1,1,2,5,1,1,1,1,2,3,3,1,2,3,4,5,1,5,3,1,2,2,1,3,3,1,2,3,2])
  | 53 => (4,3,[2,5,5,3,5,1,1,1,3,1,2,1,1,1,3,2,5,2,2,1,1,3,3,4,1,3,2,1,1,4,4,5,2,1,1,5,5,2,3,2,1,1,1,1,1,5,4,3,2,2,1,4,5,3,1,3,1,1,1,3,1,1,1,2,2,4,2,2,2,4,1,2,3,4,2,2,2,2,3,3,1,3,1,1,3,3,1,1,1,4,1,2,2,2,1,2,1,2,2,1,1,1,3,1,4,1,1,4,1,5,1,1,3,3,2,3,1,1,1,3,4,1,1,4,3,2,1,2,3,1,1,1,4,3,3,1,1,4,3,1,3,2,1])
  | 55 => (2,2,[2,1,2,1,1,2,1,3,5,4,4,4,3,4,1,2,1,2,1,5,2,1,4,2,1,4,2,2,2,4,1,2,3,1,1,4,2,3,3,2,2,5,1,1,2,2,1,5,2,2,1,4,5,1,4,3,1,1,4,2,1,1,4,1,2,1,1,1,1,2,1,4,1,1,5,3,2,5,2,2,1,4,1,1,1,1,1,1,2,4,3,1,3,2,2,1,1,3,1,4,1,4,3,3,1,3,3,3,5,3,1,1,5,2,1,1,4,1,1,1,3,2,1,2,4,1,1,1,4,2,1,1,1,2,1,5,1,2,1,2,1,1,1,1,1,1,4,4,5,2,1,2])
  | _ => (0,0,[])

private theorem elevenTable : ∀ i ∈ List.range 28,
    Matches 5 (11^(2*i+1)) (elevenSeed (2*i+1)) := by decide +kernel

/-- All exponents with odd part at most 55. -/
theorem eleven_towers (c j : ℕ) (hc : 1 ≤ c) (ht : c ≤ 56) :
    Bound (11 ^ (c*2^j)) 5 := by
  rw [pow_mul]
  exact ((from_table elevenTable c hc ht).tower j).bound

#print axioms eleven_towers


/-! ### Obstruction to replacing the middle of a symmetric fold -/

private theorem linear (C : List ℕ) (x y : ℕ) :
    act C (x,y) = (den C*x + (act C (0,1)).1*y, num C*x + (act C (0,1)).2*y) := by
  unfold den num
  induction C with
  | nil => simp [act]
  | cons d C ih =>
    simp only [act,ih]
    congr 1
    ring

private theorem unimodular (C : List ℕ) :
    den C * (act C (0,1)).2 = num C * (act C (0,1)).1 + 1 ∨
    num C * (act C (0,1)).1 = den C * (act C (0,1)).2 + 1 := by
  unfold den num
  induction C with
  | nil => simp [act]
  | cons d C ih =>
    simp only [act]
    rcases ih with h|h
    · right; linarith
    · left; linarith

private theorem shape {C : List ℕ} (hc : Valid 5 C) :
    let v := act C (0,1)
    (v.1 = 0 ∨ v.2 ≤ v.1) ∧ (0 < v.2 → v.1 ≤ 6*v.2) := by
  induction C with
  | nil => simp [act]
  | cons d C ih =>
    obtain ⟨hd,hd'⟩ := hc d (by simp)
    obtain ⟨lower,upper⟩ := ih fun x h => hc x (List.mem_cons_of_mem _ h)
    simp only [act]
    constructor
    · right
      have := Nat.mul_le_mul_right (act C (0,1)).1 hd
      omega
    · intro pos
      have := Nat.mul_le_mul_right (act C (0,1)).1 hd'
      omega

private theorem no_plus {p b : ℕ} {C : List ℕ} (hc : Valid 5 C)
    (hp : 7 ≤ p) (h₁ : (act C (0,1)).1 = b*p+1) (h₂ : (act C (0,1)).2 = p) : False := by
  cases C with
  | nil => simp [act] at h₁
  | cons d C =>
    simp only [act] at h₁ h₂
    obtain ⟨lower,upper⟩ := shape (C := C) fun x h => hc x (List.mem_cons_of_mem _ h)
    have low : (act C (0,1)).2 ≤ p := by omega
    rw [h₂] at h₁
    have rem : (act C (0,1)).2 % p = 1 := by
      have h := congrArg (fun t => t % p) h₁
      simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega : 1 < p)] using h
    have lt : (act C (0,1)).2 < p := by
      rcases low.eq_or_lt with e|e
      · simp [e] at rem
      exact e
    rw [Nat.mod_eq_of_lt lt] at rem
    have := upper (by omega)
    omega

private theorem flip (C : List ℕ) : (act C.reverse (0,1)).1 = num C ∧
    (act C.reverse (0,1)).2 = (act C (0,1)).2 := by
  have h := transpose C (0,1) (1,0)
  have h' := transpose C (0,1) (0,1)
  simp [dot] at h h'
  exact ⟨h.symm,h'.symm⟩

private theorem cross {u v t : ℕ} (sum : u+v = 2*t)
    (det : t^2 = u*v+1 ∨ u*v = t^2+1) : u = t+1 ∨ v = t+1 := by
  have h : (u+v)^2 = (2*t)^2 := congrArg (fun n : ℕ => n^2) sum
  rcases det with d|d
  · have near : (u : ℤ)^2 + v^2 = 2*u*v+4 := by zify at h d; nlinarith
    have alt : u ≤ v+2 ∧ v ≤ u+2 := by
      zify
      constructor
      · by_contra! big
        have : (v : ℤ)+3 ≤ u := by omega
        nlinarith
      · by_contra! big
        have : (u : ℤ)+3 ≤ v := by omega
        nlinarith
    have ne : u ≠ v := by intro e; subst v; nlinarith
    omega
  · zify at h d
    nlinarith [sq_nonneg ((u : ℤ)-v)]


private theorem coefficients {A u v D p b m n : ℕ} (hm : 0 < m)
    (tests : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      (i*m+n)*(A*(i*m+n) + u*m) + m*(v*(i*m+n)+D*m) =
        p*((i*m+n)*b + m)^2) :
    A = p*b^2 ∧ u+v = 2*(b*p) ∧ D = p := by
  have h₁ := tests 1 (by decide) (by decide)
  have h₂ := tests 2 (by decide) (by decide)
  have h₃ := tests 3 (by decide) (by decide)
  have hp : 0 < m^2 := Nat.pow_pos hm
  have eq : A = p*b^2 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    linarith
  subst A
  have sum : u+v = 2*(b*p) := by
    apply Nat.eq_of_mul_eq_mul_right hp
    linarith
  have d : D = p := by
    apply Nat.eq_of_mul_eq_mul_right hp
    linarith [congrArg (fun t : ℕ => t*m*(1*m+n)) sum]
  exact ⟨rfl,sum,d⟩

private theorem positive_den {P : List ℕ} (h : Valid 5 P) : 0 < den P := by
  induction P with
  | nil => decide
  | cons a w ih =>
    have hw := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact Nat.add_pos_left (Nat.mul_pos (h a (by simp)).1 hw) _

/-- Even if the whole prefix P and final digit b are fixed, one positive
central word cannot work for the three inputs P ++ [i,b] with i = 1,2,3.
The centre can have arbitrary length. -/
theorem no_fixed_center {p : ℕ} (hp : 7 ≤ p) (b : ℕ) (P : List ℕ) (hP : Valid 5 P) :
    ¬ ∃ C : List ℕ, Valid 5 C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      den ((P ++ [i]) ++ (C ++ (P ++ [i]).reverse)) =
        p * den ((P ++ [i]) ++ [b]) ^ 2 := by
  rintro ⟨C,hc,test⟩
  have hm : 0 < den P.reverse :=
    positive_den fun d hd => hP d (List.mem_reverse.mp hd)
  have h (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ 3) := test i hi hl
  have eq (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ 3) :
      let m := den P.reverse
      let n := num P.reverse
      (i*m+n)*(den C*(i*m+n) + (act C (0,1)).1*m) +
        m*(num C*(i*m+n) + (act C (0,1)).2*m) = p*((i*m+n)*b+m)^2 := by
    have e := h i hi hl
    rw [prefix_dot,prefix_dot,act_append] at e
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,act] at e
    rw [linear C] at e
    simpa only [dot,den,num,mul_one,add_zero] using e
  obtain ⟨A,sum,D⟩ := coefficients (n := num P.reverse) (A := den C)
    (u := (act C (0,1)).1) (v := num C) (D := (act C (0,1)).2) (b := b) (p := p) hm eq
  have det := unimodular C
  rw [D,A,show p*b^2*p = (b*p)^2 by ring,mul_comm (num C)] at det
  rcases cross sum det with plus|minus
  · exact no_plus hc hp plus D
  · have rev : Valid 5 C.reverse := fun d hd => hc d (List.mem_reverse.mp hd)
    exact no_plus rev hp ((flip C).1.trans minus) ((flip C).2.trans D)

#print axioms no_fixed_center


/-! ### At most two distinct inputs for each fixed centre and final digit -/

private theorem interpolate {A B D a b d x y u v s t : ℤ}
    (h₁ : A*x^2 + B*x*y + D*y^2 = a*x^2 + b*x*y + d*y^2)
    (h₂ : A*u^2 + B*u*v + D*v^2 = a*u^2 + b*u*v + d*v^2)
    (h₃ : A*s^2 + B*s*t + D*t^2 = a*s^2 + b*s*t + d*t^2)
    (e₁ : x*v ≠ u*y) (e₂ : x*t ≠ s*y) (e₃ : u*t ≠ s*v) :
    A = a ∧ B = b ∧ D = d := by
  have det : (x*v-u*y)*(x*t-s*y)*(u*t-s*v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr e₁) (sub_ne_zero.mpr e₂)) (sub_ne_zero.mpr e₃)
  refine ⟨mul_right_cancel₀ det ?_,mul_right_cancel₀ det ?_,mul_right_cancel₀ det ?_⟩
  · linarith only [congrArg (fun n => n*y*v*(x*v-u*y)) h₃,
      congrArg (fun n => n*y*t*(x*t-s*y)) h₂,congrArg (fun n => n*v*t*(u*t-s*v)) h₁]
  · linarith only [congrArg (fun n => n*(x*v+u*y)*(x*v-u*y)) h₃,
      congrArg (fun n => n*(x*t+s*y)*(x*t-s*y)) h₂,
      congrArg (fun n => n*(u*t+s*v)*(u*t-s*v)) h₁]
  · linarith only [congrArg (fun n => n*x*u*(x*v-u*y)) h₃,
      congrArg (fun n => n*x*s*(x*t-s*y)) h₂,congrArg (fun n => n*u*s*(u*t-s*v)) h₁]

private theorem primitive (w : List ℕ) : Nat.Coprime (den w) (num w) := by
  unfold den num Nat.Coprime
  induction w with
  | nil => decide
  | cons d w ih =>
    simp only [act]
    rw [Nat.gcd_comm,Nat.gcd_rec,Nat.mul_add_mod_self_right,← Nat.gcd_rec]
    exact ih

private theorem den_end (P : List ℕ) (b : ℕ) :
    den (P ++ [b]) = den P.reverse * b + num P.reverse := by
  rw [prefix_dot]
  simp [dot,den,act,num]

private theorem slopes {P Q : List ℕ} {b : ℕ} (hp : Valid 5 P)
    (ne : den (P ++ [b]) ≠ den (Q ++ [b])) :
    den P.reverse * num Q.reverse ≠ den Q.reverse * num P.reverse := by
  intro h
  have h₁ : den P.reverse ∣ den Q.reverse :=
    (primitive P.reverse).dvd_of_dvd_mul_right ⟨num Q.reverse,h.symm⟩
  have h₂ : den Q.reverse ∣ den P.reverse :=
    (primitive Q.reverse).dvd_of_dvd_mul_right ⟨num P.reverse,h⟩
  have hd := Nat.dvd_antisymm h₁ h₂
  rw [← hd] at h
  have hm : 0 < den P.reverse := positive_den fun d hr => hp d (List.mem_reverse.mp hr)
  have hn := Nat.eq_of_mul_eq_mul_left hm h
  exact ne (by rw [den_end,den_end,hd,hn])

def Hits (p b : ℕ) (C : List ℕ) (q : ℕ) : Prop :=
  ∃ P : List ℕ, Valid 5 P ∧ den (P ++ [b]) = q ∧ den (P ++ (C ++ P.reverse)) = p*q^2

private theorem hit_eq {p b : ℕ} {C P : List ℕ}
    (h : den (P ++ (C ++ P.reverse)) = p * den (P ++ [b])^2) :
    den C * den P.reverse^2 +
      ((act C (0,1)).1 + num C) * den P.reverse * num P.reverse +
      (act C (0,1)).2 * num P.reverse^2 =
    p*b^2 * den P.reverse^2 + 2*(b*p) * den P.reverse * num P.reverse +
      p * num P.reverse^2 := by
  rw [den_end,prefix_dot,act_append] at h
  change dot (act P.reverse (1,0)) (act C (den P.reverse, num P.reverse)) = _ at h
  rw [linear C] at h
  change den P.reverse * (den C * den P.reverse + (act C (0,1)).1 * num P.reverse) +
    num P.reverse * (num C * den P.reverse + (act C (0,1)).2 * num P.reverse) = _ at h
  linarith

private theorem no_three {p b q r s : ℕ} {C : List ℕ} (hp : 7 ≤ p) (hc : Valid 5 C)
    (hq : Hits p b C q) (hr : Hits p b C r) (hs : Hits p b C s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) : False := by
  obtain ⟨P,hP,rfl,h₁⟩ := hq
  obtain ⟨Q,hQ,rfl,h₂⟩ := hr
  obtain ⟨R,_,rfl,h₃⟩ := hs
  have e₁ := slopes hP qr
  have e₂ := slopes hP qs
  have e₃ := slopes hQ rs
  have t₁ := hit_eq h₁
  have t₂ := hit_eq h₂
  have t₃ := hit_eq h₃
  have res : den C = p*b^2 ∧ (act C (0,1)).1 + num C = 2*(b*p) ∧ (act C (0,1)).2 = p := by
    zify at e₁ e₂ e₃ t₁ t₂ t₃ ⊢
    exact interpolate t₁ t₂ t₃ e₁ e₂ e₃
  obtain ⟨A,sum,D⟩ := res
  have det := unimodular C
  rw [D,A,show p*b^2*p = (b*p)^2 by ring,mul_comm (num C)] at det
  rcases cross sum det with plus|minus
  · exact no_plus hc hp plus D
  · have rev : Valid 5 C.reverse := fun d hd => hc d (List.mem_reverse.mp hd)
    exact no_plus rev hp ((flip C).1.trans minus) ((flip C).2.trans D)

/-- A single template can serve at most two distinct denominators,
even when the represented fractions and their lengths may vary freely. -/
theorem center_capacity {p b : ℕ} {C : List ℕ} (hp : 7 ≤ p) (hc : Valid 5 C)
    (S : Finset ℕ) (cover : ∀ q ∈ S, Hits p b C q) : S.card ≤ 2 := by
  by_cases small : S.card ≤ 1
  · omega
  obtain ⟨q,hq,r,hr,ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have sub : S ⊆ {q,r} := by
    intro s hs
    by_contra h
    simp at h
    exact no_three hp hc (cover q hq) (cover r hr) (cover s hs) ne (Ne.symm h.1) (Ne.symm h.2)
  simpa [ne] using Finset.card_le_card sub

/-- A menu of final-digit/centre pairs covers at most twice its size. -/
theorem menu_capacity {p : ℕ} (hp : 7 ≤ p) (M : Finset (ℕ × List ℕ))
    (S : Finset ℕ) (cover : ∀ q ∈ S, ∃ t ∈ M, Valid 5 t.2 ∧ Hits p t.1 t.2 q) :
    S.card ≤ 2 * M.card := by
  classical
  let f := fun t : ℕ × List ℕ => S.filter fun q => Valid 5 t.2 ∧ Hits p t.1 t.2 q
  have sub : S ⊆ M.biUnion f := by
    intro q hq
    obtain ⟨t,ht,h⟩ := cover q hq
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr ⟨hq,h⟩⟩
  have cost (t) : (f t).card ≤ 2 := by
    rcases (f t).eq_empty_or_nonempty with e|⟨q,hq⟩
    · simp [e]
    exact center_capacity (b := t.1) hp (Finset.mem_filter.mp hq).2.1 (f t)
      (fun _ hr => (Finset.mem_filter.mp hr).2.2)
  calc
    S.card ≤ (M.biUnion f).card := Finset.card_le_card sub
    _ ≤ ∑ t ∈ M, (f t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ M, 2 := Finset.sum_le_sum fun t _ => cost t
    _ = 2 * M.card := by simp [Nat.mul_comm]

#print axioms center_capacity
#print axioms menu_capacity

/-- In particular, even allowing a new choice at every exponent, some
power among the first 2 |M| + 1 defeats the whole menu. -/
theorem missed_odd_fold {p : ℕ} (hp : 7 ≤ p) (M : Finset (ℕ × List ℕ)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 * M.card + 1 ∧
      ¬ ∃ t ∈ M, Valid 5 t.2 ∧ Hits p t.1 t.2 (p^n) := by
  let I := Finset.range (2*M.card + 1)
  let f := fun n : ℕ => p^(n+1)
  have inj : Function.Injective f := by
    intro i j h
    have hne := (pow_right_strictMono₀ (by omega : 1 < p)).injective h
    omega
  by_contra! bad
  have cover : ∀ q ∈ I.image f, ∃ t ∈ M, Valid 5 t.2 ∧ Hits p t.1 t.2 q := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have hi' := Finset.mem_range.mp hi
    exact bad (i+1) (by omega) (by omega)
  have h := menu_capacity hp M _ cover
  rw [Finset.card_image_of_injective _ inj,Finset.card_range] at h
  omega

#print axioms missed_odd_fold


/-! ### Mixed denominators -/

/-- Exponents of 2 and 3 can be appended in the low j bits, independently. -/
private theorem mix23 {q : ℕ} (h : Ready 5 q) (j a b : ℕ)
    (ha : a < 2^j) (hb : b < 2^j) : Ready 5 (2^a * 3^b * q^(2^j)) := by
  induction j generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    simpa [show a = 0 by omega,show b = 0 by omega]
  | succ j ih =>
    rw [pow_succ] at ha hb
    have prev := ih (a/2) (b/2) (by omega) (by omega)
    have za : a%2 = 0 ∨ a%2 = 1 := by omega
    have zb : b%2 = 0 ∨ b%2 = 1 := by omega
    have bound : 1 ≤ 2^(a%2)*3^(b%2) ∧ 2^(a%2)*3^(b%2) ≤ 5+1 := by
      rcases za with z|z <;> rcases zb with v|v <;> rw [z,v] <;> decide
    have hh := advance (by decide : 3 ≤ 5) prev bound.1 bound.2
    have e (x y : ℕ) : x^(y%2) * (x^(y/2))^2 = x^y := by
      rw [← pow_mul,← pow_add,Nat.mul_comm (y/2) 2, Nat.mod_add_div]
    rw [pow_succ,pow_mul,← e 2 a,← e 3 b]
    convert hh using 1
    ring

/-- Shulga's 2,3 corollary, with denominator one explicitly excluded. -/
theorem two_three (a b : ℕ) (hn : 2 ≤ 2^a * 3^b) : Bound (2^a * 3^b) 5 := by
  have ha : a < 2^(a+b) := lt_of_le_of_lt (by omega : a ≤ a+b) (Nat.lt_two_pow_self)
  have hb : b < 2^(a+b) := lt_of_le_of_lt (by omega : b ≤ a+b) (Nat.lt_two_pow_self)
  apply finish (by decide) hn
  simpa using mix23 initial (a+b) a b ha hb

/-- A mixed-prime extension of both seed families. -/
theorem mixed_towers (p c j a b : ℕ) (hp : (p = 7 ∧ c ≤ 68) ∨ (p = 11 ∧ c ≤ 56))
    (hc : 1 ≤ c) (ha : a < 2^j) (hb : b < 2^j) :
    Bound (2^a * 3^b * p^(c*2^j)) 5 := by
  have hs : Stable 5 (p^c) := by
    rcases hp with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
    · exact from_table sevenTable c hc ht
    · exact from_table elevenTable c hc ht
  have large : 2 ≤ p := by omega
  have hq : 2 ≤ 2^a * 3^b * p^(c*2^j) := by
    have pow : 2 ≤ p^(c*2^j) :=
      large.trans (Nat.le_self_pow (Nat.ne_of_gt (Nat.mul_pos hc (Nat.pow_pos (by decide)))) _)
    exact pow.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
  apply finish (by decide) hq
  rw [pow_mul]
  exact mix23 (.inr hs) j a b ha hb

#print axioms two_three
#print axioms mixed_towers

/-- An explicit check at the first odd exponent left uncovered on the
cited powers-of-seven results page (edition 6). -/
theorem seven47 :
    let a : ℕ := 1377185366348545616981663917583787856030
    0 < a ∧ a < 7^47 ∧ Nat.Coprime a (7^47) ∧
      (quotients (7^47) a).length = 102 ∧ ∀ d ∈ quotients (7^47) a, d ≤ 5 := by
  let w := (sevenSeed 47).1 :: (sevenSeed 47).2.2
  have hv : Valid 5 w := by decide +kernel
  have e : den (w ++ [2]) = 7^47 := by decide +kernel
  have f : num (w ++ [2]) = 1377185366348545616981663917583787856030 := by decide +kernel
  obtain ⟨a,b,c,h⟩ := recover hv (b := 2) (by decide)
  rw [f] at a
  rw [e,f] at b c h
  refine ⟨a,b,c,?_⟩
  rw [h]
  decide +kernel

#print axioms seven47


/-! ### Mixing powers of five with the two seed families -/

/-- In columns containing 5, neither 2 nor 3 can occur. -/
private theorem mix235 {q : ℕ} (h : Ready 5 q) (j a b d : ℕ)
    (ha : a < 2^j) (hb : b < 2^j) (hd : d < 2^j)
    (bits : ∀ i < j, d / 2^i % 2 = 1 → a / 2^i % 2 = 0 ∧ b / 2^i % 2 = 0) :
    Ready 5 (2^a * 3^b * 5^d * q^(2^j)) := by
  induction j generalizing a b d with
  | zero =>
    simp only [pow_zero] at ha hb hd
    simpa [show a = 0 by omega,show b = 0 by omega,show d = 0 by omega]
  | succ j ih =>
    rw [pow_succ] at ha hb hd
    have prev := ih (a/2) (b/2) (d/2) (by omega) (by omega) (by omega) (by
      intro i hi
      simpa only [Nat.div_div_eq_div_mul,pow_succ'] using bits (i+1) (by omega))
    have bound : 1 ≤ 2^(a%2)*3^(b%2)*5^(d%2) ∧ 2^(a%2)*3^(b%2)*5^(d%2) ≤ 5+1 := by
      rcases (show d%2 = 0 ∨ d%2 = 1 by omega) with e|e
      · rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with x|x <;>
          rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with y|y <;> rw [x,y,e] <;> decide
      · have h0 := bits 0 (by omega)
        simp only [pow_zero,Nat.div_one] at h0
        rw [(h0 e).1,(h0 e).2,e]
        decide
    have hh := advance (by decide : 3 ≤ 5) prev bound.1 bound.2
    have e (x y : ℕ) : x^(y%2) * (x^(y/2))^2 = x^y := by
      rw [← pow_mul,← pow_add,Nat.mul_comm (y/2) 2, Nat.mod_add_div]
    rw [pow_succ,pow_mul,← e 2 a,← e 3 b,← e 5 d]
    convert hh using 1
    ring

/-- Seeds with low binary columns chosen independently from 1, 2, 3, 5 and 6.
The column 5 requires the corresponding bits of both other exponents to vanish. -/
def Covered (q : ℕ) : Prop :=
  ∃ s j a b d : ℕ,
    (s = 1 ∨ (∃ c : ℕ, 1 ≤ c ∧ c ≤ 68 ∧ s = 7^c) ∨
      (∃ c : ℕ, 1 ≤ c ∧ c ≤ 56 ∧ s = 11^c)) ∧
    a < 2^j ∧ b < 2^j ∧ d < 2^j ∧
    (∀ i < j, d / 2^i % 2 = 1 → a / 2^i % 2 = 0 ∧ b / 2^i % 2 = 0) ∧
    q = 2^a * 3^b * 5^d * s^(2^j)

theorem covered_six : Covered 6 := by
  refine ⟨1,1,1,1,0,.inl rfl,by decide,by decide,by decide,?_,by decide⟩
  simp

theorem covered_bound (q : ℕ) (h : Covered q) (hq : 2 ≤ q) : Bound q 5 := by
  obtain ⟨s,j,a,b,d,hs,ha,hb,hd,bits,rfl⟩ := h
  have seedReady : Ready 5 s := by
    rcases hs with rfl|⟨c,hc,ht,rfl⟩|⟨c,hc,ht,rfl⟩
    · exact initial
    · exact .inr (from_table sevenTable c hc ht)
    · exact .inr (from_table elevenTable c hc ht)
  exact finish (by decide) hq (mix235 seedReady j a b d ha hb hd bits)

theorem four_primes (j : ℕ) :
    Bound (2 * 3 * 5^2 * 11^(2^(j+2))) 5 := by
  apply covered_bound
  · have h : 4 ≤ 2^(j+2) :=
      (show 4 = 2^2 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨11,j+2,1,1,2,.inr (.inr ⟨1,by decide,by decide,by decide⟩),
      by omega,by omega,by omega,?_,by simp⟩
    rintro (_|i) _ hd
    · simp at hd
    · have hi : 1 < 2^(i+1) := Nat.one_lt_two_pow (by omega)
      simp [Nat.div_eq_of_lt hi]
  · have := Nat.pow_pos (n := 2^(j+2)) (by decide : 0 < 11)
    omega

end ProofAtlas500.Zaremba
