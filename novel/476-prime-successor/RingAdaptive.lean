import RingPrime
import SecondGain
import CharThree

/-! Adaptive vetoes over commutative rings, including the stronger second move. -/
namespace PrimeRota.Rings
open Matrix Finset Equiv Function IsLocalRing

variable {I : Type} [Fintype I] [DecidableEq I] {R : Type*} [CommRing R]

/-- On move k the adversary can exclude fewer than q k permutations.
Both the next basis and the exclusions can depend on all prior replies. -/
def VetoGame (q : ℕ → ℕ) : ℕ → Finset I → (I → Matrix I I R) → (I → Perm I) → Prop
  | 0, S, B, σ => S = univ ∧ ∀ j, IsUnit (column B σ j).det
  | n+1, S, B, σ =>
    ∀ i ∉ S, ∀ A : Matrix I I R, IsUnit A.det →
      ∀ bad : Finset (Perm I), bad.card < q (S.card+1) →
        ∃ r ∉ bad, VetoGame q n (insert i S) (update B i A) (update σ i r)

def VetoOnline (I : Type) [Fintype I] [DecidableEq I] (R : Type*) [CommRing R]
    (q : ℕ → ℕ) : Prop :=
  VetoGame q (Fintype.card I) ∅ (fun _ => (1 : Matrix I I R)) (fun _ => 1)

lemma VetoGame.forget {q : ℕ → ℕ} (pos : ∀ k, 0 < q k) {n : ℕ} {S : Finset I}
    {B : I → Matrix I I R} {σ : I → Perm I} (win : VetoGame q n S B σ) :
    Game n S B σ := by
  induction n generalizing S B σ with
  | zero => exact win
  | succ n ih =>
    intro i hi A ha
    obtain ⟨r,_,w⟩ := win i hi A ha ∅ (pos _)
    exact ⟨r,ih w⟩

lemma VetoOnline.online {q : ℕ → ℕ} (h : VetoOnline I R q) (pos : ∀ k, 0 < q k) :
    Online I R := VetoGame.forget pos h

variable {K : Type*} [Field K]

/-- All positions and all veto schedules transfer both ways. Lifting the next
basis suffices, since the vetoes and the replies are unchanged by reduction. -/
theorem veto_game_map (f : R →+* K) (onto : Surjective f)
    (detect : ∀ a, IsUnit a ↔ f a ≠ 0) (q : ℕ → ℕ) (n : ℕ) (S : Finset I)
    (B : I → Matrix I I R) (σ : I → Perm I) :
    VetoGame q n S B σ ↔ VetoGame q n S (fun i => f.mapMatrix (B i)) σ := by
  induction n generalizing S B σ with
  | zero =>
    rw [VetoGame,VetoGame]
    exact and_congr_right fun _ => forall_congr' fun j => unit_map f detect (column B σ j)
  | succ n ih =>
    rw [VetoGame,VetoGame]
    constructor
    · intro h i hi A ha bad small
      obtain ⟨C,rfl⟩ := lift_matrix f onto A
      obtain ⟨r,nb,w⟩ := h i hi C ((unit_map f detect C).mpr ha) bad small
      refine ⟨r,nb,?_⟩
      have t := (ih _ _ _).mp w
      rw [mapped_update] at t
      exact t
    · intro h i hi A ha bad small
      obtain ⟨r,nb,w⟩ := h i hi _ ((unit_map f detect A).mp ha) bad small
      refine ⟨r,nb,(ih _ _ _).mpr ?_⟩
      rw [mapped_update]
      exact w

theorem veto_residue [IsLocalRing R] (q : ℕ → ℕ) :
    VetoOnline I R q ↔ VetoOnline I (ResidueField R) q := by
  unfold VetoOnline
  rw [veto_game_map (residue R) residue_surjective
    (fun a => (residue_ne_zero_iff_isUnit a).symm)]
  simp only [map_one]

/-- In every rank at least two a positive schedule forces locality, and
the residue field determines exactly which schedules can be sustained. -/
theorem veto_iff [Nontrivial R] [Nontrivial I] (q : ℕ → ℕ) (pos : ∀ k, 0 < q k) :
    VetoOnline I R q ↔ ∃ loc : IsLocalRing R, letI := loc; VetoOnline I (ResidueField R) q := by
  constructor
  · intro h
    obtain ⟨x,y,xy⟩ := exists_pair_ne I
    let _ := (h.online pos).offline.localRing xy
    exact ⟨inferInstance,(veto_residue q).mp h⟩
  · rintro ⟨loc,h⟩
    let _ := loc
    exact (veto_residue q).mpr h

/-- The second threshold is nine in rank four and the second gain in
larger even ranks. All other rounds keep the product bound. -/
def profile (n k : ℕ) : ℕ :=
  if k = 2 then if n = 4 then 9 else Branching.secondBound (n/2) else Branching.quota k n

lemma profile_pos {n : ℕ} (hn : 4 ≤ n) (k : ℕ) : 0 < profile n k := by
  unfold profile
  split
  · split
    · decide
    · unfold Branching.secondBound
      exact Nat.mul_pos (by omega) (pow_pos (Nat.factorial_pos _) _)
  · clear hn
    induction n with
    | zero => exact Nat.one_pos
    | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

lemma of_resilient {n : ℕ} {S : Finset I} {B : I → Matrix I I K} {σ : I → Perm I}
    (hs : 2 ≤ S.card) (w : Branching.Resilient n S B σ) :
    VetoGame (profile (Fintype.card I)) n S B σ := by
  induction n generalizing S B σ with
  | zero => simpa only [VetoGame,column,isUnit_iff_ne_zero,Branching.Resilient] using w
  | succ n ih =>
    intro i hi A ha bad small
    rw [profile, ite_eq_right (by omega : S.card + 1 ≠ 2)] at small
    obtain ⟨r,nb,hr⟩ := w i hi A ha.ne_zero bad small
    exact ⟨r,nb,ih (by rw [card_insert_of_notMem hi]; omega) hr⟩

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

theorem field_profile (K : Type*) [Field K] [CharP K p] (odd : 2 < p) :
    VetoOnline D K (profile (p+1)) := by
  unfold VetoOnline
  rw [Fintype.card_option,ZMod.card]
  intro a _ A ha bad small
  have card : profile (p+1) ((∅ : Finset D).card + 1) =
      (univ : Finset (Perm D)).card := by
    simpa [profile,Fintype.card_perm,ZMod.card] using Branching.quota_formula
      (k := 1) (by decide) (p+1) 0 (by decide)
  rw [card] at small
  obtain ⟨ρ,_,nb⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨ρ,nb,?_⟩
  have step (n : ℕ) (e : n+1 = p) :
      VetoGame (profile (p+1)) (n+1) (insert a ∅) (update (fun _ => 1) a A)
        (update (fun _ => 1) a ρ) := by
    intro b fresh B hb ban width
    have ab : a ≠ b := by simpa [eq_comm] using fresh
    simp only [card_insert_of_notMem (notMem_empty a),card_empty,profile,ite_eq_left] at width
    have get : ∃ r ∉ ban, Branching.Resilient (p-1) {b,a}
        (update (update (fun _ => 1) a A) b B)
        (update (update (fun _ => 1) a ρ) b r) := by
      by_cases p3 : p = 3
      · subst p3
        exact Branching.upgrade ab A B ha.ne_zero hb.ne_zero ρ ban 9
          (by simpa using width) (Branching.char_three_scores ab)
      · have shape : p+1 = 2*((p+1)/2) := by
          obtain ⟨k,hk⟩ := hp.out.odd_of_ne_two (by omega)
          omega
        exact Branching.avoid_second (m := (p+1)/2) (by omega) shape ab A B
          ha.ne_zero hb.ne_zero ρ ban (by simpa [show p+1 ≠ 4 by omega] using width)
    obtain ⟨r,ok,hr⟩ := get
    refine ⟨r,ok,?_⟩
    have win := of_resilient (S := {b,a}) (by simp [ab.symm]) hr
    simpa only [insert_empty_eq,Fintype.card_option,ZMod.card,show p - 1 = n by omega] using win
  simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using step (p-1) (by omega)

/-- In rank p+1, for an odd prime that is a nonunit, the full adaptive
schedule including the enhanced second move is equivalent to locality. -/
theorem prime_veto_iff [Nontrivial R] (odd : 2 < p) (h : ¬ IsUnit (p : R)) :
    VetoOnline D R (profile (p+1)) ↔ IsLocalRing R := by
  constructor
  · intro win
    exact (win.online (profile_pos (by omega))).offline.localRing
      (x := none) (y := some 0) (by simp)
  · intro loc
    let _ := loc
    let _ := residue_char hp.out h
    exact (veto_residue _).mpr (field_profile (ResidueField R) odd)

end PrimeRota.Rings

#print axioms PrimeRota.Rings.veto_game_map
#print axioms PrimeRota.Rings.veto_iff
#print axioms PrimeRota.Rings.field_profile
#print axioms PrimeRota.Rings.prime_veto_iff
