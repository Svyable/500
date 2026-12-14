import RingRota
import EveryOdd
import Rota

/-! Rota in dimension p+1 for rings where the prime p is not invertible. -/
namespace PrimeRota.Rings
open Matrix IsLocalRing

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- On fields the unit-determinant game is exactly the original online game. -/
lemma field_game (n : ℕ) (S : Finset I) (B : I → Matrix I I K) (σ : I → Equiv.Perm I) :
    Game n S B σ ↔ Wins n S B σ := by
  induction n generalizing S B σ with
  | zero => simp only [Game,Wins,column,isUnit_iff_ne_zero]
  | succ n ih => simp only [Game,Wins,isUnit_iff_ne_zero,ih]

variable {p : ℕ} {R : Type*} [CommRing R]

lemma residue_char [IsLocalRing R] (hp : p.Prime) (h : ¬ IsUnit (p : R)) :
    CharP (ResidueField R) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  rw [← map_natCast (residue R)]
  exact not_ne_iff.mp (fun ne => h ((residue_ne_zero_iff_isUnit _).mp ne))

/-- No hypothesis on the characteristic of R itself. -/
theorem prime_online [Nontrivial R] [hp : Fact p.Prime] (odd : 2 < p)
    (h : ¬ IsUnit (p : R)) : Online (Option (ZMod p)) R ↔ IsLocalRing R := by
  constructor
  · intro win
    exact win.offline.localRing (x := none) (y := some 0) (by simp)
  · intro loc
    let _ := loc
    let _ := residue_char hp.out h
    apply online_residue.mpr
    unfold Online
    rw [field_game]
    simpa only [Fintype.card_option,ZMod.card] using Two.no_lookahead (p := p) (ResidueField R) odd

/-- The offline boundary includes the prime two. -/
theorem prime_offline [Nontrivial R] (hp : p.Prime) (h : ¬ IsUnit (p : R)) :
    Offline (Fin (p+1)) R ↔ IsLocalRing R := by
  constructor
  · intro ok
    exact ok.localRing (x := 0) (y := ⟨1,by have := hp.two_le; omega⟩)
      (fun e => by have q := congrArg Fin.val e; exact Nat.zero_ne_one q)
  · intro loc
    let _ := loc
    let _ := residue_char hp h
    apply offline_residue.mpr
    intro B hb
    have li (i : Fin (p+1)) := Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (B i)).mpr (hb i))
    obtain ⟨σ,w⟩ := PrimeRota.prime_add_one (K := ResidueField R)
      (V := Fin (p+1) → ResidueField R) hp (by simp) (fun i => (B i).row) li
    refine ⟨σ, ?_⟩
    intro j
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    exact w j

end PrimeRota.Rings

#print axioms PrimeRota.Rings.prime_online
#print axioms PrimeRota.Rings.prime_offline
