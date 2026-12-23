import Multiplier

namespace Planar
variable {G : Type} [Zero G] [Sub G] {D : G → Prop}

/-- A parallelogram of actions collapses along one of its two sides. -/
theorem fork (P : Plane D) (large : ¬ Small D)
    {a b c : G → G} (A : Action D a) (B : Action D b) (C : Action D c)
    (rel : ∀ x, D x → a x - b x = c x - x) :
    b = id ∨ c = id := by
  by_cases h : a = b
  · right
    apply same P C ⟨fun _ _ => rfl, fun h => h, fun h => h⟩
    intro x hx
    exact (P.eq _ _).mp ((rel x hx).symm.trans ((P.eq _ _).mpr (congrFun h x)))
  · exact Or.inl (multiplierSidon P large A B C
      (show Action D id from ⟨fun _ _ => rfl, fun h => h, fun h => h⟩) h rel).2

private theorem powCong {x y q : Nat} (h : x % q = y % q) (k : Nat) :
    x^k % q = y^k % q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod (y^k), ih, h]

private theorem noSquare {n s : Nat} (pos : 0 < n) (eq : n*n+n+1 = s*s) : False := by
  by_cases h : s ≤ n
  · have := Nat.mul_le_mul h h
    omega
  · have g : n+1 ≤ s := by omega
    have t := Nat.mul_le_mul g g
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at t
    omega

private theorem minusOne {q p h n k : Nat} (hq : 2 < q) (hn : 0 < n)
    (one : (n*n+n+1)%q = 1) (neg : p^h % q = q-1)
    (eq : n*n+n+1 = p^k) : False := by
  have odd : k = 2*(k/2)+1 := by
    by_cases even : k = 2*(k/2)
    · rw [even,Nat.mul_comm 2 (k/2),Nat.pow_mul,Nat.pow_two] at eq
      exact False.elim (noSquare hn eq)
    omega
  rw [eq] at one
  have m : (q-1)*(q-1)%q = 1 := by
    have z : (q-1)*(q-1) = q*(q-2)+1 := by
      have t := Nat.add_mul (q-1) 1 (q-1)
      rw [show q-1+1=q by omega,Nat.one_mul] at t
      have w := Nat.mul_add q (q-2) 1
      rw [show q-2+1=q-1 by omega,Nat.mul_one] at w
      omega
    rw [z,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have t : (p^h)^2 % q = 1 % q := by
    rw [Nat.pow_two,Nat.mul_mod,neg,m,Nat.mod_eq_of_lt (by omega)]
  have z := powCong (y := 1) (by rw [one,Nat.mod_eq_of_lt (by omega)] : p^k % q = 1 % q) h
  rw [Nat.pow_right_comm,odd,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,
    powCong t, Nat.one_pow, Nat.one_pow, neg,Nat.mod_eq_of_lt (by omega : 1 < q),
    Nat.one_mul,Nat.mod_eq_of_lt (by omega : q-1 < q)] at z
  omega

private theorem triple {q p h n k : Nat} (hq : 1 < q)
    (one : (n*n+n+1)%q = 1) (period : p^h % q = 1)
    (bad : 3^h % q ≠ 1) (eq : n*n+n+1 = 3*p^k) : False := by
  rw [eq] at one
  have z := powCong (y := 1) (by rw [one,Nat.mod_eq_of_lt hq] : (3*p^k) % q = 1 % q) h
  have l := powCong (show p^h % q = 1 % q by rw [period,Nat.mod_eq_of_lt hq]) k
  rw [Nat.mul_pow,Nat.pow_right_comm p k h,Nat.mul_mod,l,Nat.one_pow,Nat.one_pow,
    Nat.mod_eq_of_lt hq,Nat.mul_one,Nat.mod_mod] at z
  exact bad z

private theorem oneMod {n q : Nat} (hq : 1 < q) (d : q ∣ n) : (n*n+n+1)%q = 1 := by
  obtain ⟨k,rfl⟩ := d
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

theorem exclude2062 {n k : Nat} (pos : 0 < n) (d : 1031 ∣ n) :
    ¬ (n*n+n+1 = 7^k ∨ n*n+n+1 = 31^k ∨ n*n+n+1 = 3*31^k) := by
  have h := oneMod (by decide) d
  rintro (e|e|e)
  · exact minusOne (h := 103) (by decide) pos h (by decide) e
  · exact minusOne (h := 103) (by decide) pos h (by decide) e
  · exact triple (h := 206) (by decide) h (by decide) (by decide) e

theorem exclude382 {n k : Nat} (pos : 0 < n) (d : 191 ∣ n) :
    ¬ (n*n+n+1 = 127^k ∨ n*n+n+1 = 7^k ∨ n*n+n+1 = 3*7^k) := by
  have h := oneMod (by decide) d
  rintro (e|e|e)
  · exact minusOne (h := 95) (by decide) pos h (by decide) e
  · exact minusOne (h := 5) (by decide) pos h (by decide) e
  · exact triple (h := 10) (by decide) h (by decide) (by decide) e

#print axioms fork
#print axioms exclude2062
#print axioms exclude382
end Planar

namespace Planar

/-- Cauchy's theorem supplies this when m annihilates a finite group of size v.
Take a prime factor of d and an element of that prime order. -/
def Support (v m : Nat) : Prop := ∀ d, d ∣ v → 1 < d → ∃ r, 1 < r ∧ r ∣ d ∧ r ∣ m

private theorem strip {v p : Nat} (hp : 1 < p) (hv : 0 < v)
    (h : ∀ d, d ∣ v → 1 < d → p ∣ d) : ∃ k, v = p^k := by
  by_cases small : v = 1
  · exact ⟨0,small⟩
  have dv := h v (Nat.dvd_refl v) (by omega)
  have eq := Nat.mul_div_cancel' dv
  have div : v / p ∣ v := ⟨p,by rw [Nat.mul_comm,eq]⟩
  have pos : 0 < v / p := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero] at eq
    omega
  obtain ⟨k,hk⟩ := strip hp pos (fun d hd => h d (Nat.dvd_trans hd div))
  exact ⟨k+1,by rw [Nat.pow_succ,← hk,Nat.mul_comm,eq]⟩
termination_by v
decreasing_by exact Nat.div_lt_self hv hp

private theorem factors {v m p : Nat} (sup : Support v m) (hm : 0 < m) (h11 : ¬ 11 ∣ v)
    (cert : (List.range (m+1)).all (fun r =>
      decide (1 < r → r ∣ m → 3 ∣ r ∨ 11 ∣ r ∨ p ∣ r)) = true)
    (d : Nat) (hd : d ∣ v) (big : 1 < d) : 3 ∣ d ∨ p ∣ d := by
  obtain ⟨r,hr,rd,rm⟩ := sup d hd big
  have check := List.all_eq_true.mp cert r (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm rm)))
  rcases of_decide_eq_true check hr rm with h|h|h
  · exact Or.inl (Nat.dvd_trans h rd)
  · exact False.elim (h11 (Nat.dvd_trans h (Nat.dvd_trans rd hd)))
  · exact Or.inr (Nat.dvd_trans h rd)

private theorem split {v m p : Nat} (sup : Support v m) (hm : 0 < m) (hp : 1 < p)
    (hv : 0 < v) (h9 : ¬ 9 ∣ v) (h11 : ¬ 11 ∣ v)
    (cert : (List.range (m+1)).all (fun r =>
      decide (1 < r → r ∣ m → 3 ∣ r ∨ 11 ∣ r ∨ p ∣ r)) = true) :
    ∃ k, v = p^k ∨ v = 3*p^k := by
  have h := factors sup hm h11 cert
  by_cases dv : 3 ∣ v
  · obtain ⟨u,eu⟩ := dv
    have uv : u ∣ v := ⟨3,by rw [Nat.mul_comm,eu]⟩
    have h3 : ¬ 3 ∣ u := fun ⟨l,hl⟩ => h9 ⟨l,by omega⟩
    obtain ⟨k,hk⟩ := strip hp (show 0 < u by omega) (fun d hd big =>
      (h d (Nat.dvd_trans hd uv) big).resolve_left (fun z => h3 (Nat.dvd_trans z hd)))
    exact ⟨k,Or.inr (by rw [eu,hk])⟩
  · obtain ⟨k,hk⟩ := strip hp hv (fun d hd big =>
      (h d hd big).resolve_left (fun z => dv (Nat.dvd_trans z hd)))
    exact ⟨k,Or.inl hk⟩

private theorem single {v m : Nat} (sup : Support v m) (hm : 1 < m) (hv : 0 < v)
    (cert : (List.range (m+1)).all (fun r => decide (1 < r → r ∣ m → r = m)) = true) :
    ∃ k, v = m^k := by
  apply strip hm hv
  intro d hd big
  obtain ⟨r,hr,rd,rm⟩ := sup d hd big
  have check := List.all_eq_true.mp cert r (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) rm)))
  exact (of_decide_eq_true check hr rm) ▸ rd

private theorem avoid (n m : Nat) (cert : (List.range m).all fun i =>
    decide ((i*i+i+1)%m ≠ 0)) : ¬ m ∣ n*n+n+1 := by
  have pos : 0 < m ∨ m = 0 := by omega
  rcases pos with h|h
  · have z := of_decide_eq_true (List.all_eq_true.mp cert (n%m)
      (List.mem_range.mpr (Nat.mod_lt n h)))
    intro bad
    apply z
    have hm := Nat.mod_eq_zero_of_dvd bad
    rw [Nat.add_mod,Nat.add_mod (n*n),Nat.mul_mod] at hm
    rw [Nat.add_mod,Nat.add_mod (n%m*(n%m)),Nat.mod_mod, Nat.mul_mod (n%m),Nat.mod_mod]
    exact hm
  · rintro ⟨t,ht⟩
    rw [h,Nat.zero_mul] at ht
    omega

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem support2062 {n : Nat} (pos : 0 < n) (d : 1031 ∣ n) :
    ¬ (Support (n*n+n+1) 7 ∨ Support (n*n+n+1) 1023) := by
  rintro (s|s)
  · obtain ⟨k,h⟩ := single s (by decide) (by omega) (by decide)
    exact exclude2062 pos d (k := k) (Or.inl h)
  · obtain ⟨k,h⟩ := split s (p := 31) (by decide) (by decide) (by omega)
      (avoid n 9 (by decide)) (avoid n 11 (by decide)) (by decide)
    exact exclude2062 pos d (k := k) (Or.inr h)

theorem support382 {n : Nat} (pos : 0 < n) (d : 191 ∣ n) :
    ¬ (Support (n*n+n+1) 127 ∨ Support (n*n+n+1) 63) := by
  rintro (s|s)
  · obtain ⟨k,h⟩ := single s (by decide) (by omega) (by decide)
    exact exclude382 pos d (k := k) (Or.inl h)
  · obtain ⟨k,h⟩ := split s (p := 7) (by decide) (by decide) (by omega)
      (avoid n 9 (by decide)) (avoid n 11 (by decide)) (by decide)
    exact exclude382 pos d (k := k) (Or.inr h)

variable {G : Type} [Zero G] [Sub G] {D : G → Prop} {n : Nat}

/-- The standard numerical multiplier inputs. The difference set is centered.
The final two fields isolate Cauchy's theorem and the First Multiplier Theorem. -/
structure Scalars (D : G → Prop) (n : Nat) where
  mul : Nat → G → G
  one : mul 1 = id
  comp : ∀ i j x, mul (i*j) x = mul i (mul j x)
  diff : ∀ i j x, mul (i+j) x - mul j x = mul i x
  cauchy : ∀ m, (∀ x, mul m x = 0) → Support (n*n+n+1) m
  first : ∀ q, q ∣ n → Action D (mul q)

theorem Scalars.binary (S : Scalars D n) (even : 2 ∣ n) (k : Nat) :
    Action D (S.mul (2^k)) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,S.one]
    exact ⟨fun _ _ => rfl,fun h => h,fun h => h⟩
  | succ k ih =>
    have h := S.first 2 even
    rw [Nat.pow_succ]
    exact ⟨fun x y => by rw [S.comp,h.sub,ih.sub,S.comp,S.comp],
      fun {x} hx => by rw [S.comp]; exact ih.maps (h.maps hx),
      fun {x y} e => by rw [S.comp,S.comp] at e; exact h.inj (ih.inj e)⟩

theorem Scalars.kill (P : Plane D) (S : Scalars D n) (m : Nat)
    (h : S.mul (m+1) = id) : Support (n*n+n+1) m := by
  apply S.cauchy
  intro x
  rw [← S.diff m 1 x,h,S.one]
  exact (P.eq _ _).mpr rfl

theorem obstruction (P : Plane D) (large : ¬ Small D) (S : Scalars D n)
    (even : 2 ∣ n) {u v i j : Nat} (hu : u+1 = 2^i) (hv : v+1 = 2^j)
    (div : (v+(u+1)) ∣ n) :
    Support (n*n+n+1) u ∨ Support (n*n+n+1) v := by
  have B := S.binary even i
  have C := S.binary even j
  rw [← hu] at B
  rw [← hv] at C
  apply Or.imp (S.kill P u) (S.kill P v)
  apply fork P large (S.first _ div) B C
  intro x _
  rw [S.diff,← S.diff v 1 x,S.one]
  rfl

theorem no2062 (P : Plane D) (large : ¬ Small D) (S : Scalars D n)
    (pos : 0 < n) (d : 2062 ∣ n) : False :=
  support2062 pos (Nat.dvd_trans (by decide : 1031 ∣ 2062) d)
    (obstruction P large S (Nat.dvd_trans (by decide : 2 ∣ 2062) d)
      (i := 3) (j := 10) (by decide) (by decide) (Nat.dvd_trans (by decide) d))

theorem no382 (P : Plane D) (large : ¬ Small D) (S : Scalars D n)
    (pos : 0 < n) (d : 382 ∣ n) : False :=
  support382 pos (Nat.dvd_trans (by decide : 191 ∣ 382) d)
    (obstruction P large S (Nat.dvd_trans (by decide : 2 ∣ 382) d)
      (i := 7) (j := 6) (by decide) (by decide) (Nat.dvd_trans (by decide) d))

#print axioms obstruction
#print axioms no2062
#print axioms no382
end Planar

