import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace Gap373
open Nat
set_option maxHeartbeats 2000000

def v (x : ℕ) := x.factorial.factorization 2

lemma evenV (k : ℕ) : v (2*k) = k + v k ∧ v (2*k+1) = k + v k := by
  induction k with
  | zero => simp [v]
  | succ k ih =>
    have odd : ¬ 2 ∣ 2*(k+1)+1 := by omega
    have hh : v (2*(k+1)) = k+1 + v (k+1) := by
      change v (2*k+1+1) = _
      unfold v at *
      rw [factorial_succ, factorization_mul (by omega) (factorial_ne_zero _),
          Finsupp.add_apply, ih.2, show 2*k+1+1 = 2*(k+1) by omega,
          factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Prime.factorization_self prime_two, factorial_succ,
          factorization_mul (by omega) (factorial_ne_zero _), Finsupp.add_apply]
      omega
    refine ⟨hh, ?_⟩
    unfold v at *
    rw [factorial_succ, factorization_mul (by omega) (factorial_ne_zero _),
        Finsupp.add_apply, factorization_eq_zero_of_not_dvd odd, zero_add, hh]

lemma half (x : ℕ) : v x = x/2 + v (x/2) := by
  rcases show x = 2*(x/2) ∨ x = 2*(x/2)+1 by omega with h|h
  · exact (congrArg v h).trans (evenV _).1
  · exact (congrArg v h).trans (evenV _).2

lemma bounds (b x : ℕ) (h : x < 2^b) : v x ≤ x ∧ x ≤ v x + b := by
  induction b generalizing x with
  | zero => have : x = 0 := by omega
            simp [this,v]
  | succ b ih =>
    rw [pow_succ] at h
    have := ih (x/2) (by omega)
    rw [half x]
    omega

def cost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, x => x/2 + cost b (x/2)

lemma cost_eq (b x : ℕ) (h : x < 2^b) : cost b x = v x := by
  induction b generalizing x with
  | zero => have : x = 0 := by omega
            simp [this,cost,v]
  | succ b ih =>
    rw [pow_succ] at h
    rw [cost, ih _ (by omega), ← half]

end Gap373
namespace Gap373
open Nat
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

lemma pair (x k c : ℕ) (h : 2*x+k ≤ 2*c+1) : x.ascFactorial k ≤ c^k := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simpa [ascFactorial_succ] using (show x ≤ c by omega)
    | k+2 =>
      have e := ih k (by omega) (x+1) (by omega)
      have f : x*(x+(k+1)) ≤ c*c := by
        nlinarith [Nat.mul_le_mul (show x+(x+(k+1)) ≤ 2*c by omega)
          (show x+(x+(k+1)) ≤ 2*c by omega), sq_nonneg (k+1)]
      rw [ascFactorial_succ, ascFactorial_succ, ← succ_ascFactorial, pow_succ, pow_succ]
      nlinarith [Nat.mul_le_mul f e]

lemma facBound (x c : ℕ) (h : x+1 ≤ 2*c) : x.factorial ≤ c^x := by
  simpa using pair 1 x c (by omega)

lemma lower (n : ℕ) : (n+1)^n ≤ 4^n*n.factorial := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · simp [z]
    let k := n/2
    have e := ih k (by unfold k; omega)
    have hk : k+k ≤ n := by unfold k; omega
    have h := @factorial_mul_pow_le_factorial k (n-k)
    rw [show k+(n-k) = n by omega] at h
    have u : 2^n * 4^k ≤ 4^n := by
      rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (2*(k+1))^n := Nat.pow_le_pow_left (by unfold k; omega) _
      _ = 2^n*((k+1)^k*(k+1)^(n-k)) := by rw [mul_pow, ← pow_add, show k+(n-k) = n by omega]
      _ ≤ 2^n*(4^k*k.factorial*(k+1)^(n-k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)
      _ = (2^n*4^k)*(k.factorial*(k+1)^(n-k)) := by ring
      _ ≤ _ := Nat.mul_le_mul u h

lemma absorb (x B c b : ℕ) (hv : x ≤ v x + b) (hc : x+1 ≤ 2*c)
    (hs : 2*c^2 ≤ B^2) (hb : B ≤ 2^b) (hx : 2*b*b ≤ x) (hp : 0 < B) :
    x.factorial ≤ B^(v x) := by
  have e : (B^b)^2 ≤ 2^x := by
    refine le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb b) 2) ?_
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have f : (c^x*B^b)^2 ≤ (B^x)^2 := by
    rw [mul_pow, mul_comm, pow_right_comm c, pow_right_comm B x]
    exact (Nat.mul_le_mul e le_rfl).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left hs _)
  have g : c^x*B^b ≤ B^x := le_of_not_gt fun t => (Nat.pow_lt_pow_left t (by decide : 2 ≠ 0)).not_ge f
  apply (facBound x c hc).trans
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B^b from Nat.pow_pos hp)
  rw [← pow_add]
  exact g.trans (Nat.pow_le_pow_right hp hv)
end Gap373
namespace Gap373
open Nat
set_option maxRecDepth 5000
set_option maxHeartbeats 0
def cert (B C : ℕ) : Bool :=
  (List.range (C+10)).all fun x =>
    decide (cost 9 x ≤ C → x.factorial ≤ B^(cost 9 x))

theorem tables : cert 24 41 ∧ cert 32 56 ∧ cert 40 68 ∧ cert 64 139 ∧ cert 128 254 := by
  decide +kernel

lemma lookup {B C x : ℕ} (t : cert B C) (hc : C ≤ 254) (h : v x ≤ C) :
    x.factorial ≤ B^(v x) := by
  have hx : x < 2^9 := by
    have z := half x
    omega
  have u := (bounds 9 x hx).2
  have j := List.all_eq_true.mp t x (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, cost_eq 9 x hx] at j
  exact j h

lemma mid {x : ℕ} (h : v x ≤ 639) : x.factorial ≤ 512^(v x) := by
  by_cases z : v x ≤ 254
  · exact (lookup tables.2.2.2.2 (by decide) z).trans (Nat.pow_le_pow_left (by decide) _)
  have f := half x
  have e := bounds 11 x (by omega)
  exact absorb x 512 330 11 e.2 (by omega) (by decide) (by decide) (by omega) (by decide)

lemma wide {x : ℕ} (h : x ≤ 66000) : x.factorial ≤ 50000^(v x) := by
  by_cases z : x < 578
  · have u := bounds 10 x (by omega)
    by_cases q : v x ≤ 639
    · exact (mid q).trans (Nat.pow_le_pow_left (by decide) _)
    exact absorb x 50000 300 16 (by omega) (by omega) (by decide) (by decide) (by omega) (by decide)
  exact absorb x 50000 33001 17 (bounds 17 x (by omega)).2 (by omega) (by decide)
    (by decide) (by omega) (by decide)

lemma big {x M : ℕ} (h : x ≤ M) (hm : 200000 ≤ M) (hu : M < 2^127) :
    x.factorial ≤ (M*3/4)^(v x) := by
  by_cases z : x ≤ 66000
  · exact (wide z).trans (Nat.pow_le_pow_left (by omega) _)
  apply absorb x (M*3/4) (M/2+1) 127 (bounds 127 x (by omega)).2 (by omega) _ (by omega)
    (by omega) (by omega)
  have t : 10*(M/2+1) ≤ 7*(M*3/4) := by omega
  nlinarith [Nat.mul_le_mul t t]
end Gap373
namespace Gap373
open Nat
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def P (l : List ℕ) := (l.map Nat.factorial).prod
def V (l : List ℕ) := (l.map v).sum

lemma bookkeeping (l : List ℕ) : P l ≠ 0 ∧ (P l).factorization 2 = V l := by
  induction l with
  | nil => simp [P,V]
  | cons x l ih =>
    change x.factorial * P l ≠ 0 ∧ (x.factorial * P l).factorization 2 = v x + V l
    exact ⟨mul_ne_zero (factorial_ne_zero _) ih.1, by
      rw [factorization_mul (factorial_ne_zero _) ih.1, Finsupp.add_apply, ih.2]; rfl⟩

lemma prodBound {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, v x ≤ V l → x.factorial ≤ B^(v x)) :
    P l ≤ B^(V l) := by
  induction l with
  | nil => simp [P,V]
  | cons x l ih =>
    change x.factorial * P l ≤ B^(v x + V l)
    rw [pow_add]
    change ∀ y ∈ x::l, v y ≤ v x + V l → _ at h
    exact Nat.mul_le_mul (h x (by simp) (by omega))
      (ih fun y hy hv => h y (by simp [hy]) (by omega))

lemma headLarge (a n : ℕ) (l : List ℕ) (hn : 1000000 ≤ n) (hu : n < 2^127)
    (e : n.factorial = P (a::l)) (s : ∀ x ∈ l, a ≥ x) : 200000 ≤ a := by
  by_contra! ha
  have eq : V (a::l) = v n := by rw [← (bookkeeping _).2, ← e]; rfl
  have w : n.factorial ≤ 150000^n := by
    rw [e]
    refine le_trans (prodBound (B := 150000) ?_) (Nat.pow_le_pow_right (by decide)
      (eq.le.trans (bounds 127 n hu).1))
    intro x hx _
    apply big (M := 200000) _ le_rfl (by decide)
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · have := s x hx; omega
  have t := (lower n).trans (Nat.mul_le_mul_left (4^n) w)
  rw [← mul_pow] at t
  exact (Nat.pow_lt_pow_left (show 4*150000 < n+1 by omega) (by omega : n ≠ 0)).not_ge t

lemma impossible {a d B b : ℕ} {l : List ℕ} (lo : a^d ≤ P l) (hi : V l ≤ d+b)
    (hp : B > 0) (h : ∀ x ∈ l, v x ≤ V l → x.factorial ≤ B^(v x))
    (gap : B^(d+b) < a^d) : False :=
  gap.not_ge (lo.trans ((prodBound h).trans (Nat.pow_le_pow_right hp hi)))

lemma compareP {B p q a b d : ℕ} (hb : B^q ≤ 2^p) (ha : 2^(b-1) ≤ a)
    (h : p*(d+b) < (b-1)*d*q) : B^(d+b) < a^d := by
  have e : (B^(d+b))^q < (a^d)^q := by
    calc
      _ = (B^q)^(d+b) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2^p)^(d+b) := Nat.pow_le_pow_left hb _
      _ < ((2^(b-1))^d)^q := by
        simp only [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) h
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_pow_left ha _) _
  exact lt_of_not_ge fun t => e.not_ge (Nat.pow_le_pow_left t q)

lemma bits (a k : ℕ) (h : a < 2^k) (ha : 2^19 ≤ a) :
    ∃ b : ℕ, 20 ≤ b ∧ b ≤ k ∧ a < 2^b ∧ 2^(b-1) ≤ a := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases u : a < 2^k
    · obtain ⟨b,hb,t,vv,w⟩ := ih u
      exact ⟨b,hb,by omega,vv,w⟩
    have hk : 19 < k+1 := lt_of_not_ge fun t =>
      h.not_ge ((Nat.pow_le_pow_right (by decide) t).trans ha)
    exact ⟨k+1,hk,le_rfl,h,by simpa using le_of_not_gt u⟩

lemma small (a d b : ℕ) (l : List ℕ) (lo : a^d ≤ P l) (hi : V l ≤ d+b)
    (ha : 2^(b-1) ≤ a) (bl : 20 ≤ b) (bu : b ≤ 127) (dl : 7 ≤ d) (du : d ≤ 127) : False := by
  have t : b-1+1 = b := by omega
  by_cases u : 13 ≤ d
  · apply impossible lo hi (B := 128) (by decide)
      (fun x _ hx => lookup tables.2.2.2.2 (by decide) (by omega))
    apply compareP (p := 7) (q := 1) (by decide) ha
    have w := Nat.mul_le_mul (show 19 ≤ b-1 by omega) (show 13 ≤ d by omega)
    have g := Nat.mul_le_mul_left (b-1-19) (show 13 ≤ d by omega)
    have r : b-1-19+19 = b-1 := by omega
    nlinarith [congrArg (fun m : ℕ => m*d) r]
  by_cases h : b ≤ 29
  · apply impossible lo hi (B := 24) (by decide)
      (fun x _ hx => lookup tables.1 (by decide) (by omega))
    apply compareP (p := 14) (q := 3) (by decide) ha
    have w := Nat.mul_le_mul (show 19 ≤ b-1 by omega) (show 7 ≤ d by omega)
    have g := Nat.mul_le_mul_left (b-1-19) (show 7 ≤ d by omega)
    have r : b-1-19+19 = b-1 := by omega
    nlinarith [congrArg (fun m : ℕ => m*d) r]
  by_cases j : b ≤ 44
  · apply impossible lo hi (B := 32) (by decide)
      (fun x _ hx => lookup tables.2.1 (by decide) (by omega))
    apply compareP (p := 5) (q := 1) (by decide) ha
    have w := Nat.mul_le_mul (show 29 ≤ b-1 by omega) (show 7 ≤ d by omega)
    have g := Nat.mul_le_mul_left (b-1-29) (show 7 ≤ d by omega)
    have r : b-1-29+29 = b-1 := by omega
    nlinarith [congrArg (fun m : ℕ => m*d) r]
  by_cases k : b ≤ 56
  · apply impossible lo hi (B := 40) (by decide)
      (fun x _ hx => lookup tables.2.2.1 (by decide) (by omega))
    apply compareP (p := 16) (q := 3) (by decide) ha
    have w := Nat.mul_le_mul (show 44 ≤ b-1 by omega) (show 7 ≤ d by omega)
    have g := Nat.mul_le_mul_left (b-1-44) (show 7 ≤ d by omega)
    have r : b-1-44+44 = b-1 := by omega
    nlinarith [congrArg (fun m : ℕ => m*d) r]
  apply impossible lo hi (B := 64) (by decide)
    (fun x _ hx => lookup tables.2.2.2.1 (by decide) (by omega))
  apply compareP (p := 6) (q := 1) (by decide) ha
  have w := Nat.mul_le_mul (show 56 ≤ b-1 by omega) (show 7 ≤ d by omega)
  have g := Nat.mul_le_mul_left (b-1-56) (show 7 ≤ d by omega)
  have r : b-1-56+56 = b-1 := by omega
  nlinarith [congrArg (fun m : ℕ => m*d) r]

set_option exponentiation.threshold 65536 in
lemma far (a d : ℕ) (ha : 200000 ≤ a) (hu : a < 2^127) (hd : 65536 ≤ d) :
    (a*3/4)^(d+127) < a^d := by
  let B := a*3/4
  have e : 2*B^3 ≤ a^3 := by
    have t := Nat.pow_le_pow_left (show 4*B ≤ 3*a by unfold B; omega) 3
    rw [mul_pow, mul_pow] at t
    norm_num at t
    omega
  have f : B^(127*3) < 2^d := by
    have h : B ≤ 2^127 := by unfold B; omega
    refine lt_of_le_of_lt (Nat.pow_le_pow_left h _) ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have g : (B^(d+127))^3 < (a^d)^3 := by
    have hh : 0 < B := by unfold B; omega
    calc
      _ = B^(127*3) * (B^3)^d := by
        rw [pow_add, mul_pow, pow_mul B 127, pow_right_comm B d, mul_comm]
      _ < 2^d * (B^3)^d := Nat.mul_lt_mul_of_pos_right f (Nat.pow_pos (Nat.pow_pos hh))
      _ = (2*B^3)^d := (mul_pow _ _ _).symm
      _ ≤ (a^3)^d := Nat.pow_le_pow_left e d
      _ = _ := pow_right_comm a 3 d
  exact lt_of_not_ge fun t => g.not_ge (Nat.pow_le_pow_left t 3)

lemma medium (a d : ℕ) (ha : 930000 ≤ a) (hd : 512 ≤ d) :
    50000^(d+127) < a^d := by
  have e : (50000^(d+127))^5 < (a^d)^5 := by
    calc
      _ = (50000^5)^(d+127) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ ((2:ℕ)^79)^(d+127) := Nat.pow_le_pow_left (by decide) _
      _ < (2^99)^d := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      _ ≤ (a^5)^d := Nat.pow_le_pow_left (le_trans (by decide : 2^99 ≤ (930000:ℕ)^5)
        (Nat.pow_le_pow_left ha 5)) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  exact lt_of_not_ge fun t => e.not_ge (Nat.pow_le_pow_left t 5)

theorem gap (n a : ℕ) (l : List ℕ) (hn : 1000000 ≤ n) (hu : n < 2^127)
    (eq : n.factorial = ((a::l).map Nat.factorial).prod)
    (s : ∀ x ∈ l, a ≥ x) : n-a ≤ 6 := by
  by_contra! h
  let d := n-a
  have hd : 7 ≤ d := h
  have e : a+d = n := by unfold d; omega
  have ha := headLarge a n l hn hu eq s
  have lo : a^d ≤ P l := by
    apply Nat.le_of_mul_le_mul_left _ (factorial_pos a)
    change n.factorial = a.factorial * P l at eq
    rw [← eq]
    exact factorial_mul_pow_sub_le_factorial (by omega : a ≤ n)
  have vv : v n = v a + V l := by
    rw [show v n = V (a::l) from (congrArg (fun x : ℕ => x.factorization 2) eq).trans
      (bookkeeping _).2]
    rfl
  have ub := (bounds 127 n hu).1
  have hi : V l ≤ d+127 := by have := (bounds 127 a (by omega)).2; omega
  by_cases z : 65536 ≤ d
  · exact impossible lo hi (B := a*3/4) (by omega)
      (fun x hx _ => big (s x hx) ha (by omega)) (far a d ha (by omega) z)
  by_cases y : 512 ≤ d
  · apply impossible lo hi (B := 50000) (by decide) _ (medium a d (by omega) y)
    intro x _ hx
    have w := half x
    have t := bounds 127 x (by omega)
    apply wide
    omega
  by_cases w : 128 ≤ d
  · apply impossible lo hi (B := 512) (by decide) (fun x _ hx => mid (by omega))
    have hh : 2^19 ≤ a := by omega
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hh d)
    rw [show (512:ℕ) = 2^9 by decide, ← pow_mul, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨b,bl,bu,ab,ba⟩ := bits a 127 (by omega) (by omega)
  exact small a d b l lo (by have := (bounds b a ab).2; omega) ba bl bu hd (by omega)

#print axioms gap
end Gap373
