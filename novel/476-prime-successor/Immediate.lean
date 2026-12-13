import Opening

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks Function
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable {K : Type*} [Field K] [CharP K p]

/-- Any pair resisting the signed test has a flat transition matrix,
all its nontrivial cross ratios are signs, and the order is divisible by four. -/
theorem rigidity (h : 2 < p) (a b : D) (ab : a ≠ b)
    (B : Matrix D D K) (nb : B.det ≠ 0)
    (fail : ∀ r, placed (couple a b 1 B r) = 0) :
    Flat B B⁻¹ ∧ (∀ x y i j, ratio B B⁻¹ x y i j = 1 ∨ ratio B B⁻¹ x y i j = -1) ∧
    4 ∣ p+1 := by
  have by' := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  have bad (i j : D) (U V : Matrix D D K) (hu : FilterRow B U) (hv : FilterRow B V) :
      placed (grid a b i j U V) = 0 := by
    by_contra ne
    obtain ⟨r,n⟩ := keep _ _ _ _ ab B _ _ nb hu hv ne
    exact n (fail r)
  have flat : Flat B B⁻¹ := by
    intro x i
    obtain ⟨j,ji⟩ := exists_ne i
    have t := bad i j _ 1 (filter_proj B B⁻¹ by' x) (fun _ => Or.inl (by rw [mul_one]))
    rw [one_mark h a b i j ab ji.symm B B⁻¹ by' x] at t
    exact (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (M_ne K h a b i j ab ji.symm))).symm
  have eq (x y i j : D) (xy : x ≠ y) (ij : i ≠ j) : g B B⁻¹ x y i j = g B B⁻¹ x y j i :=
    symmetric h _ _ _ _ ab ij B B⁻¹ by' flat
      (fun u v => bad i j _ _ (filter_proj _ _ by' u) (filter_proj _ _ by' v)) x y xy
  refine ⟨flat,?_,divisible h B B⁻¹ by' flat eq⟩
  intro x y i j
  apply ratio_sign _ _ flat
  by_cases xy : x = y
  · subst y; exact sym _ _ _ _ _ _
  by_cases ij : i = j
  · rw [ij]
  exact eq x y i j xy ij

/-- Choose the second row after seeing that basis alone, with the first row fixed. -/
theorem second (h : 2 < p) (hn : ¬4 ∣ p+1) (a b : D) (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    ∃ r, placed (couple a b A B r) ≠ 0 := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  by_contra! bad
  apply hn
  refine (rigidity h a b ab (B * A⁻¹) ne ?_).2.2
  intro r
  by_contra z
  exact transport _ _ ab _ _ _ ha z (bad r)

open Function in
/-- No initial batch. The first permutation can be the identity. -/
theorem immediate (K : Type*) [Field K] [CharP K p] (h : 2 < p) (hn : ¬4 ∣ p+1) :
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
    obtain ⟨r,q⟩ := second h hn a b ab A B ha hb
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
#print axioms PrimeRota.Two.immediate
#print axioms PrimeRota.Two.rigidity
