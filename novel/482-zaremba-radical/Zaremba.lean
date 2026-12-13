import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

end ProofAtlas500.Zaremba
