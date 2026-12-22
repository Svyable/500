import Lean

namespace Guard460

/-- A prime-residue profile is independent of any finite integer endpoint.
The true anchored rough criterion is exactly this when residues come
from one n and a<n. -/
def ProfileRough (prime : Nat → Prop) (rho : Nat → Nat) (a : Nat) : Prop :=
  ∀ q, prime q → q ≤ a → a%q ≠ rho q

theorem mod_eq_iff_dvd_diff {n a q : Nat} (ha : a ≤ n) :
    a%q = n%q ↔ q ∣ n-a := by
  constructor
  · intro h
    have hdiv : a/q ≤ n/q := Nat.div_le_div_right ha
    have hmul : q*(n/q-a/q) + q*(a/q) = q*(n/q) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hdiv]
    have ha' := Nat.mod_add_div a q
    have hn' := Nat.mod_add_div n q
    refine ⟨n/q-a/q,?_⟩
    omega
  · intro h
    have he : n = n-a+a := by omega
    calc
      a%q = (n-a+a)%q := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h]; simp
      _ = n%q := by rw [←he]

/-- A finite common residue prefix transfers the rough predicate exactly.
It does not transfer any unexamined offsets beyond that prefix. -/
theorem finite_shadow_exact (prime : Nat → Prop) (rho : Nat → Nat)
    {n a : Nat} (ha : a ≤ n)
    (hres : ∀ q, prime q → q ≤ a → rho q = n%q) :
    ProfileRough prime rho a ↔ ∀ q, prime q → q ≤ a → ¬ q ∣ n-a := by
  constructor
  · intro hr q hp hqa hd
    exact hr q hp hqa ((mod_eq_iff_dvd_diff ha).mpr hd |>.trans (hres q hp hqa).symm)
  · intro hr q hp hqa he
    exact hr q hp hqa ((mod_eq_iff_dvd_diff ha).mp (he.trans (hres q hp hqa)))

#print axioms mod_eq_iff_dvd_diff
#print axioms finite_shadow_exact

theorem rough_factor_exception (prime : Nat → Prop) (rho : Nat → Nat)
    {a p : Nat} (ha : 0 < a) (hp : prime p) (hd : p ∣ a)
    (hr : ProfileRough prime rho a) : rho p ≠ 0 := by
  intro hz
  exact hr p hp (Nat.le_of_dvd ha hd) (by simpa [hz] using Nat.mod_eq_zero_of_dvd hd)

theorem prod_residue_one (q : Nat) (hq : 1 < q) (l : List Nat)
    (h : ∀ p ∈ l, p%q=1) : l.prod%q = 1 := by
  induction l with
  | nil => simp [Nat.mod_eq_of_lt hq]
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih (fun s hs => h s (by simp [hs]))
    rw [List.prod_cons,Nat.mul_mod,hp,hl]
    simp [Nat.mod_eq_of_lt hq]

theorem member_dvd_prod (l : List Nat) (p : Nat) (hp : p ∈ l) : p ∣ l.prod := by
  induction l with
  | nil => simp at hp
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left _ _)

theorem prod_pos (l : List Nat) (h : ∀ p ∈ l, 0 < p) : 0 < l.prod := by
  induction l with
  | nil => decide
  | cons p l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h p (by simp)) (ih (fun s hs => h s (by simp [hs])))

/-- The guard is placed before all block primes and records the old factor u.
Every nonempty block product then switches off the entire old-factor fiber. -/
theorem guard_blocks_fiber (prime : Nat → Prop) (rho : Nat → Nat)
    {u q : Nat} (hu : 0 < u) (huq : u < q) (hq : 1 < q) (hprime : prime q)
    (hres : rho q = u) (l : List Nat) (hne : l ≠ [])
    (h : ∀ p ∈ l, q < p ∧ p%q=1) :
    ¬ ProfileRough prime rho (u*l.prod) := by
  have hpos := prod_pos l (fun p hp => by have := (h p hp).1; omega)
  have hprod := prod_residue_one q hq l (fun p hp => (h p hp).2)
  have hqle : q ≤ l.prod := by
    cases l with
    | nil => contradiction
    | cons p l =>
      have hp := (h p (by simp)).1
      have hd := member_dvd_prod (p::l) p (by simp)
      have := Nat.le_of_dvd hpos hd
      omega
  have hle : q ≤ u*l.prod := by
    have hm := Nat.mul_le_mul_right l.prod hu
    simp only [Nat.one_mul] at hm
    omega
  intro hr
  apply hr q hprime hle
  rw [Nat.mul_mod,Nat.mod_eq_of_lt huq,hprod,Nat.mul_one,Nat.mod_eq_of_lt huq,hres]

/-- If every good old factor has a guard, a rough point in a pure
new-block fiber must belong to the old-factor tail. -/
theorem rough_in_tail (prime : Nat → Prop) (rho : Nat → Nat)
    (good : Nat → Prop) (u : Nat) (hu : 0 < u) (l : List Nat) (hne : l ≠ [])
    (hguard : good u → ∃ q, u < q ∧ 1 < q ∧ prime q ∧ rho q=u ∧
       ∀ p ∈ l, q < p ∧ p%q=1)
    (hr : ProfileRough prime rho (u*l.prod)) : ¬ good u := by
  intro hg
  obtain ⟨q,huq,hq,hp,he,hl⟩ := hguard hg
  exact guard_blocks_fiber prime rho hu huq hq hp he l hne hl hr

/-- A finite exact guard control: 7 has residue 1 and all 43-powers
lie in its forbidden fiber, not just the prime itself. -/
theorem guard_control (l : List Nat) (hne : l ≠ [])
    (h : ∀ p ∈ l, p = 43) :
    ¬ ProfileRough (fun q => q=7) (fun _ => 1) l.prod := by
  have hg := guard_blocks_fiber (fun q => q=7) (fun _ => 1)
    (u:=1) (q:=7) (by decide) (by decide) (by decide) rfl rfl l hne
    (fun p hp => by rw [h p hp]; decide)
  simpa using hg

#print axioms rough_factor_exception
#print axioms prod_residue_one
#print axioms guard_blocks_fiber
#print axioms rough_in_tail
#print axioms guard_control
end Guard460
