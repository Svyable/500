import Link
import Return
import Threshold
import Compare

/-!
# An upper bound with exponential base 16 for mixed clique packing

One exchange reserve consumes polynomially many vertices times 4^t.
It can be found once the population exceeds a polynomial times 8^t.
At most R(t,t) such reserves suffice.
-/

namespace Erdos1015

open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {t : ℕ}

def routeBound (t : ℕ) := 6 * (2^t * routeSize t) + 3

theorem exchange_reserve (G : SimpleGraph V) (ht : 3 ≤ t) {S : Finset V}
    (hs : routeBound t ≤ S.card) :
    ∃ I ⊆ S, I.card ≤ routeCost t ∧ Flexible G t I := by
  have hd : 2^(t+t) ≤ 2^(t+t)*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hl : routeCost t + 2^(t+t) + t + 3 ≤ routeSize t := by
    unfold routeSize
    omega
  obtain ⟨U,hu,hsize,link⟩ := linked_exists G ht hl (S := S) hs
  exact flexible_of_linked ht hu hsize link

/-- Each returned block removes at least one unit from the excess over
the target. The parameter m counts blocks, not vertices. -/
theorem pack_exchanges (G : SimpleGraph V) (ht : 3 ≤ t)
    (m : ℕ) (S : Finset V) (hs : routeBound t + m * routeCost t ≤ S.card) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card <
        max (classicalRamsey t (t - 1)) (classicalRamsey t t - m) - 1 + t := by
  induction m generalizing S with
  | zero => exact pack_greedy G ht S
  | succ m ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hA, ha, hf⟩ := exchange_reserve G ht (S := S) (by omega)
    have hpart := card_sdiff_add_card_eq_card hA
    obtain ⟨P, hP, hp, hps, small⟩ := ih (S \ A) (by omega)
    obtain ⟨hPsub, hPdis⟩ := subset_sdiff.mp hps
    have hleft : A ⊆ S \ P.biUnion id := subset_sdiff.mpr ⟨hA, hPdis.symm⟩
    obtain ⟨Q, hQ, hq, hqs, shrinks⟩ :=
      hf _ hleft
    obtain ⟨hQsub, hQdis⟩ := subset_sdiff.mp hqs
    refine ⟨P ∪ Q, ?_, ?_, ?_, ?_⟩
    · rw [coe_union]
      refine hP.union hQ fun K hK L hL _ => ?_
      exact hQdis.symm.mono (fun x hx => mem_biUnion.mpr ⟨K, hK, hx⟩)
        (fun x hx => mem_biUnion.mpr ⟨L, hL, hx⟩)
    · intro K hK
      exact (mem_union.mp hK).elim (hp K) (hq K)
    · rw [union_biUnion]
      exact union_subset hPsub hQsub
    · rw [union_biUnion, card_union_of_disjoint hQdis.symm]
      rw [card_sdiff_of_subset hleft, card_sdiff_of_subset hPsub] at shrinks
      have := ramsey_pos t (t - 1) (by omega) (by omega)
      omega

theorem erdos_1015_exchanges {n : ℕ} (ht : 3 ≤ t)
    (h₁ : classicalRamsey t (t - 1) - 1 ≤ n)
    (h₂ : routeBound t + (classicalRamsey t t - classicalRamsey t (t - 1)) * routeCost t ≤ n) :
    f t n = erdos_1015.answer t n := by
  have h : CanLeave t n (erdos_1015.answer t n) := by
    intro G
    obtain ⟨P, hp, hp', hs, hh⟩ := pack_exchanges G ht
      (classicalRamsey t t - classicalRamsey t (t - 1)) univ (by simpa using h₂)
    have hx := card_le_card hs
    rw [card_univ, Fintype.card_fin] at hh hx
    refine ⟨P, hp, hp', round_bound hx ?_ ?_⟩
    · rw [packed_card hp hp']
      exact dvd_mul_left ..
    · omega
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
    (lower ht h₁ (Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨_, h⟩))

/-- The polynomial multiplying 16^t. -/
def routeFactor (t : ℕ) := t^2 * (2*t+1)^2 + t

theorem exchange_cost_le (ht : 3 ≤ t) :
    routeBound t + (classicalRamsey t t - classicalRamsey t (t - 1)) * routeCost t ≤
      2 * routeFactor t * 16^t := by
  let p := routeFactor t
  let x := 2^t
  let d := 2^(t+t)
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hd : 1 ≤ d := Nat.pow_pos (by decide)
  have hp : 3 * (p + 2*t + 5) ≤ 4*p := by
    have h1 : 9 ≤ t^2 := by nlinarith
    have h2 := Nat.mul_le_mul_right ((2*t+1)^2) h1
    unfold p routeFactor
    nlinarith only [h2, ht, Nat.zero_le (t^2)]
  have hsize : routeSize t + 1 ≤ (p+2*t+5)*d := by
    change p*d + d*(t+1) + t + 3 + 1 ≤ _
    have h := Nat.le_mul_of_pos_right (t+4) hd
    linarith only [h]
  have hfirst : routeBound t ≤ p*(d*d) := by
    calc
      _ ≤ 6 * (x * (routeSize t + 1)) := by
        unfold routeBound
        change 6 * (x * routeSize t) + 3 ≤ _
        rw [mul_add x, mul_one]
        omega
      _ ≤ 6 * (x * ((p+2*t+5)*d)) :=
        Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left x hsize)
      _ = x * (2 * (3 * (p+2*t+5))) * d := by ring
      _ ≤ x * (2 * (4*p)) * d :=
        Nat.mul_le_mul_right d (Nat.mul_le_mul_left x (Nat.mul_le_mul_left 2 hp))
      _ = p * ((x * 8)*d) := by ring
      _ ≤ p * (d*d) := by
        have he : d = x*x := pow_add 2 t t
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_left x hx).trans he.ge))
  have hcount : classicalRamsey t t - classicalRamsey t (t-1) ≤ d :=
    (Nat.sub_le ..).trans (ramsey_le ..)
  have he : 16^t = d*d := by
    rw [show (16 : ℕ) = 4 * 4 by decide, mul_pow, show (4 : ℕ) = 2 * 2 by decide,
      mul_pow, ← pow_add]
  refine (Nat.add_le_add hfirst (Nat.mul_le_mul_right (routeCost t) hcount)).trans ?_
  rw [he]
  change p*(d*d) + d*(p*d) ≤ 2*p*(d*d)
  exact le_of_eq (by ring)

theorem erdos_1015_base16 {n : ℕ} (ht : 3 ≤ t) (hn : 2 * routeFactor t * 16^t ≤ n) :
    f t n = erdos_1015.answer t n := by
  apply erdos_1015_exchanges ht _ ((exchange_cost_le ht).trans hn)
  calc
    _ ≤ classicalRamsey t (t-1) := Nat.sub_le ..
    _ ≤ 2 ^ (t + (t-1)) := ramsey_le _ _
    _ ≤ 2 ^ (t+t) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 ^ t := by rw [← two_mul, pow_mul, show (2 : ℕ)^2 = 4 by decide]
    _ ≤ 16 ^ t := Nat.pow_le_pow_left (by decide) _
    _ ≤ 2 * routeFactor t * 16^t := Nat.le_mul_of_pos_left _ (by unfold routeFactor; positivity)
    _ ≤ n := hn

theorem onset_base16 (ht : 3 ≤ t) : onset t ≤ 2 * routeFactor t * 16^t :=
  Nat.sInf_le (s := {n | ∀ m ≥ n, f t m = erdos_1015.answer t m})
    (fun _ hn => erdos_1015_base16 ht hn)

end Erdos1015

namespace FCReference.Erdos1015

/-- Finite bound in the independently elaborated FC definitions. -/
theorem base16 {t n : ℕ} (ht : 3 ≤ t)
    (hn : 2 * (t^2 * (2*t+1)^2 + t) * 16^t ≤ n) :
    f t n = erdos_1015.answer t n :=
  _root_.Erdos1015.erdos_1015_base16 ht hn

end FCReference.Erdos1015

#print axioms Erdos1015.exchange_reserve
#print axioms Erdos1015.pack_exchanges
#print axioms Erdos1015.erdos_1015_exchanges
#print axioms Erdos1015.exchange_cost_le
#print axioms Erdos1015.erdos_1015_base16
#print axioms Erdos1015.onset_base16
#print axioms FCReference.Erdos1015.base16
