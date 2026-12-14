import Universal

/-!
A closed miss-rate test. No property of the target is used.
The accuracy, the size, the test set and the shift occur in that order.
-/
namespace PrimePatterns.Selection
open Finset
open scoped Classical

def TailRate (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ H : Finset ℕ, Admissible H → ∀ N : ℕ, ∃ z ≥ N,
    b * toll H (fun t => ¬ P (z+t)) ≤ a * H.card

def BoxRate (e : ℕ → ℕ) (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ d L : ℕ, ∃ k ≥ L, ∀ A : Finset ℕ, Fits e k A →
    ∃ x : ℕ, d * (b * toll A (fun t => ¬ P (x+t))) ≤ d * (a*k) + k

/-- Integrality leaves one unit of slack per complete copy.
The partial copy costs less than another h positions. -/
theorem amplify {a b h k t : ℕ} (hh : 0 < h)
    (hk : ((2*h)*a+1)*h < k/h)
    (low : (k/h) * (a*h+1) ≤ b*t) :
    (2*h)*(a*k) + k < (2*h)*(b*t) := by
  let m := k/h
  have hu : k < (m+1)*h := by
    rw [Nat.mul_comm (m+1)]
    exact Nat.lt_mul_div_succ _ hh
  have he : k ≤ m*h+h := by rw [Nat.succ_mul] at hu; omega
  have hx : ((2*h)*a)*h + h < m := by
    rw [Nat.succ_mul] at hk
    exact hk
  have hm : ((2*h)*a)*h + h < h*m := hx.trans_le (Nat.le_mul_of_pos_left _ hh)
  calc
    (2*h)*(a*k) + k ≤ (2*h)*(a*(m*h+h)) + (m*h+h) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)) he
    _ = (2*h)*(m*(a*h)) + h*m + (((2*h)*a)*h+h) := by
      rw [Nat.mul_add a, Nat.mul_add (2*h), Nat.mul_comm m h]
      ac_rfl
    _ < (2*h)*(m*(a*h)) + h*m + h*m := by omega
    _ = (2*h)*(m*(a*h+1)) := by
      rw [Nat.mul_add m, Nat.mul_one, Nat.mul_add (2*h), Nat.mul_assoc 2 h m, Nat.two_mul (h*m)]
      omega
    _ ≤ (2*h)*(b*t) := Nat.mul_le_mul_left _ low

/-- The tolerance can be approached from above, on different cofinal
sizes for each accuracy. The recovered tolerance is exact. -/
theorem rate_iff (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k)
    (P : ℕ → Prop) (a b : ℕ) :
    BoxRate e P a b ↔ TailRate P a b := by
  constructor
  · intro test H ha N
    by_cases he : H.card = 0
    · rw [card_eq_zero.mp he]
      exact ⟨N,le_rfl,by simp [toll]⟩
    by_contra! hno
    have empty : Positive ∅ := ⟨fun _ hp => ⟨0,hp.pos,by simp⟩,by simp⟩
    obtain ⟨J,v,hj,hc,ht⟩ := append_block empty ha
    simp only [card_empty,zero_add] at hc
    have hpos : 0 < J.card := by omega
    let w := J.sup id
    have hi : ∀ t ∈ J, 1 ≤ t ∧ t ≤ w := fun t h => ⟨hj.2 t h,le_sup (f := id) h⟩
    obtain ⟨L,hL⟩ := growth (2*J.card+1)
    let B := ((2*J.card)*a+1)*J.card
    obtain ⟨k,hk,hall⟩ := test (2*J.card)
      (max (max L 2) (max (cutoff J N w) ((B+1)*J.card)))
    have hk0 : cutoff J N w ≤ k := by omega
    have hk2 : 2 ≤ k := by omega
    have hp : 0 < k.log2 :=
      (Nat.le_log2 (by omega : k ≠ 0)).mpr (by simpa using hk2 : 2^1 ≤ k)
    obtain ⟨A,T,hk',hA,hT,hb,hs,_⟩ := pack hj.1 hpos hi k N
    have fit : Fits e k A := by
      refine ⟨hk',hA,?_⟩
      intro t hh
      obtain ⟨hl,hu⟩ := hb t hh
      refine ⟨by omega,hu.trans (le_min (fits_square hj.1 N w hk0) ?_)⟩
      exact (fits_log hj.1 N w hk0).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hL k (by omega))))
    obtain ⟨x,hx⟩ := hall A fit
    let bad := fun y => ¬ P (x+y)
    have low (i : ℕ) (_ : i ∈ T) :
        a*J.card+1 ≤ b*toll J (fun t => bad (startAt N w i+t)) := by
      rw [ht,hc]
      have h := hno (x+startAt N w i+v) (by unfold startAt; omega)
      have hempty : ∀ f, toll ∅ f = 0 := fun f => by simp [toll]
      rw [hempty,zero_add]
      simpa only [bad, Nat.add_assoc] using Nat.succ_le_of_lt h
    have hsum := sum_le_sum low
    rw [← Finset.mul_sum] at hsum
    replace hsum := hsum.trans (Nat.mul_le_mul_left b (packed_toll hi N T hs bad))
    rw [sum_const,Nat.nsmul_eq_mul,hT] at hsum
    have hlarge : B < k/J.card := (Nat.le_div_iff_mul_le hpos).mpr
      ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
    exact hx.not_gt (amplify hpos hlarge hsum)
  · intro tail d L
    refine ⟨L,le_rfl,?_⟩
    intro A hA
    obtain ⟨x,_,hx⟩ := tail A hA.2.1 0
    rw [hA.1] at hx
    exact ⟨x,(Nat.mul_le_mul_left _ hx).trans (Nat.le_add_right _ _)⟩

end PrimePatterns.Selection
