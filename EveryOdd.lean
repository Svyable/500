module

public import NoLookahead
public import MoveFour

@[expose] public section
namespace PrimeRota.Two
open Finset Matrix ThreeMarks Equiv Function
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable {K : Type*} [Field K] [CharP K p]

theorem pair (h : 2 < p) (a b : D) (ab : a ≠ b)
    (B : Matrix D D K) (nb : B.det ≠ 0) :
    ∃ r, placed (couple a b 1 B r) ≠ 0 := by
  by_cases t : 5 ≤ p
  · exact available t a b ab B nb
  have ne : p ≠ 4 := by
    intro z
    have q := hp.out
    rw [z] at q
    exact (by decide : ¬ Nat.Prime 4) q
  have e : p = 3 := by omega
  by_contra! fail
  obtain ⟨flat,_,_⟩ := rigidity h a b ab B nb fail
  obtain ⟨f,fa,fb⟩ := Four.pick (by simp [ZMod.card,e]) a b ab
  have u := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  have r : out (f 0) (f 1) (f 2) (f 3) := by
    unfold out
    simp [Four.J]
  have z := conflict h ab (f.injective.ne (by decide : (0:Four.J) ≠ 1))
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) r B B⁻¹ nb u flat fail a b ab
  apply z
  rw [← fa,← fb,Four.transport]
  have three : (3:K) = 0 := by simpa [e] using CharP.cast_eq_zero K p
  push_cast
  calc
    (6:K) = 2 * 3 := by ring
    _ = 0 := by rw [three,mul_zero]

/-- Choose the second row after seeing that basis alone, with the first row fixed. -/
theorem choose_second (h : 2 < p) (a b : D) (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ∃ r, placed (couple a b A B r) ≠ 0 := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  by_contra! bad
  obtain ⟨r,n⟩ := pair h _ _ ab _ ne
  exact transport _ _ ab _ _ _ ha n (bad r)

open Function in
/-- No initial batch. The first permutation can be the identity. -/
theorem no_lookahead (K : Type*) [Field K] [CharP K p] (h : 2 < p) :
    Wins (p+1) ∅ (fun _ => (1 : Matrix D D K)) (fun _ => 1) := by
  have k : p = (p-1)+1 := by omega
  rw [Wins]
  intro a _ A ha
  refine ⟨1,?_⟩
  have step (n : ℕ) (e : n + 1 = p) :
      Wins (n+1) (insert a ∅) (update (fun _ => 1) a A) (update (fun _ => 1) a 1) := by
    rw [Wins]
    intro b fresh B hb
    have ab : a ≠ b := by simpa [eq_comm] using fresh
    obtain ⟨r,q⟩ := choose_second h a b ab A B ha hb
    refine ⟨r,play n ?_ ?_⟩
    · simp [ab.symm,ZMod.card]
      omega
    · unfold ready
      convert q using 2
      funext i j
      by_cases ia : i = a
      · subst i; simp [couple,ab]
      by_cases ib : i = b
      · subst i; simp [couple,ab.symm]
      simp [couple,ia,ib]
  simpa only [← k] using step (p-1) k.symm

end PrimeRota.Two

