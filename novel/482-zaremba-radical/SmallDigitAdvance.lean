module

public import SmallDigitTowers

@[expose] public section

namespace ProofAtlas500.SmallDigitAdvance
open ProofAtlas500.Zaremba ProofAtlas500.SmallDigitTowers ZarembaConjecture

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem seed_11_19 : Stable 3 (11^19) := by
  exact ⟨2,2,[3,2,1,1,2,3,2,3,3,1,1,1,1,1,1,1,1,2,1,3,2,1,1,3,1,1,1,2,3,2,1,1,2,2,3,1,1,3,1,1,1,3,1,2,3,3,1,2,1,2,3,2,2,1,1,1,1,2,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_21 : Stable 3 (11^21) := by
  exact ⟨2,2,[1,1,1,2,1,1,2,1,1,1,3,1,1,2,3,1,1,1,1,1,1,2,1,2,2,1,3,2,1,3,1,1,1,3,2,3,1,2,1,1,2,1,2,1,3,1,1,3,1,2,2,3,2,3,2,2,1,3,1,2,2,3,2,1,3,3,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_23 : Stable 3 (11^23) := by
  exact ⟨2,2,[2,2,3,2,2,3,2,2,2,1,3,1,1,1,3,1,1,1,3,1,3,1,1,3,2,2,3,1,3,3,2,1,1,3,1,3,1,3,1,1,2,1,1,3,2,2,1,1,1,2,2,2,2,1,1,1,1,3,3,3,2,1,1,1,1,2,1,1,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_25 : Stable 3 (11^25) := by
  exact ⟨2,2,[2,1,2,1,1,2,3,2,1,3,3,2,3,3,2,2,1,3,1,1,1,2,1,1,1,2,1,1,1,3,3,3,1,1,1,2,1,2,3,1,3,1,2,1,3,3,2,2,1,3,1,2,1,1,2,3,1,3,2,3,1,1,1,2,1,1,2,1,1,3,3,3,2,2,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_27 : Stable 3 (7^27) := by
  exact ⟨2,2,[1,3,3,3,1,1,2,2,1,2,1,3,2,1,2,3,1,3,1,2,1,1,1,3,1,1,1,3,2,2,1,1,2,1,1,1,1,3,1,1,1,1,3,3,2,1,3,3,2,3,3,1,1,1,1,3,2,2,1,2,1,2,3,2,1,3,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_29 : Stable 3 (7^29) := by
  exact ⟨2,2,[2,1,3,2,1,1,3,3,2,1,1,1,3,2,3,2,1,3,1,1,1,1,1,1,1,1,1,2,1,3,1,2,1,1,1,1,2,1,3,1,1,3,1,1,3,1,2,3,2,1,1,2,3,3,2,2,1,1,3,1,1,3,2,3,3,1,2,1,3,2,2,2,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_31 : Stable 3 (7^31) := by
  exact ⟨2,2,[2,3,2,1,1,1,3,2,3,2,1,1,3,1,1,3,1,3,3,1,1,1,1,2,1,1,2,1,2,1,3,2,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,3,1,2,2,1,3,2,1,2,3,1,2,2,2,2,2,3,1,2,1,1,3,3,3,2,1,2,1,1,1,1,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_7_33 : Stable 3 (7^33) := by
  exact ⟨2,2,[2,3,2,1,3,3,1,1,2,3,2,1,3,3,2,1,3,2,1,2,3,1,3,2,3,1,2,1,3,1,1,2,2,1,1,1,2,1,2,1,2,1,2,2,1,2,1,1,3,2,1,2,2,2,3,1,2,1,2,1,2,3,1,3,1,1,2,1,3,1,2,1,2,1,1,2,1,1,3,2,1,1,2],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_27 : Stable 3 (11^27) := by
  exact ⟨2,2,[3,2,1,3,3,3,2,3,1,2,1,1,1,3,1,1,1,3,1,1,2,1,2,1,1,1,2,3,2,2,2,1,1,1,1,1,2,2,2,3,2,2,1,1,3,3,3,2,2,2,2,1,1,1,1,1,2,1,1,2,1,3,2,1,2,3,1,2,1,2,1,2,3,2,3,3,3,3,1,2,3],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem seed_11_29 : Stable 3 (11^29) := by
  exact ⟨2,2,[3,1,3,2,2,2,2,1,1,2,2,3,2,3,3,1,3,1,1,1,2,3,3,1,3,1,2,1,1,1,1,2,2,2,1,3,1,1,2,1,1,1,2,1,3,3,1,3,1,1,2,2,3,3,3,3,1,2,2,1,1,1,2,2,3,1,1,1,2,2,1,3,3,1,2,1,1,2,3,1,2,3,2,2,1,2,1,1],by decide,by decide,by decide,by decide,
    by decide +kernel,by decide +kernel⟩

theorem stable_7_expanded (c : ℕ) (hc : 3≤c) (hm : c≤33) (ho : c%2=1) :
    Stable 3 (7^c) := by
  by_cases h : c≤25
  · exact stable_7_odd c hc h ho
  · have hnew : c=27 ∨ c=29 ∨ c=31 ∨ c=33 := by omega
    rcases hnew with rfl | rfl | rfl | rfl
    · exact seed_7_27
    · exact seed_7_29
    · exact seed_7_31
    · exact seed_7_33

theorem towers_7_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤33) :
    Bound (7^(c*2^j)) 3 := by
  by_cases h : c≤25
  · exact towers_7_three c j hc h
  · rw [pow_mul]
    exact ((stable_7_expanded c (by omega) hm hc).tower j).bound

theorem minimax_7_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤33) :
    minmaxPartialQuotient (7^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 7≤7^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_7_expanded c j hc hm)

theorem stable_11_expanded (c : ℕ) (hc : 3≤c) (hm : c≤29) (ho : c%2=1) :
    Stable 3 (11^c) := by
  by_cases h : c≤17
  · exact stable_11_odd c hc h ho
  · have hnew : c=19 ∨ c=21 ∨ c=23 ∨ c=25 ∨ c=27 ∨ c=29 := by omega
    rcases hnew with rfl | rfl | rfl | rfl | rfl | rfl
    · exact seed_11_19
    · exact seed_11_21
    · exact seed_11_23
    · exact seed_11_25
    · exact seed_11_27
    · exact seed_11_29

theorem towers_11_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤29) :
    Bound (11^(c*2^j)) 3 := by
  by_cases h : c≤17
  · exact towers_11_three c j hc h
  · rw [pow_mul]
    exact ((stable_11_expanded c (by omega) hm hc).tower j).bound

theorem minimax_11_expanded (c j : ℕ) (hc : c%2=1) (hm : c≤29) :
    minmaxPartialQuotient (11^(c*2^j)) ≤ 3 := by
  have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
  have he : 0<c*2^j := Nat.mul_pos (by omega) hp
  have hl : 11≤11^(c*2^j) := Nat.le_self_pow (by omega) _
  exact bound_minimax (by omega) (towers_11_expanded c j hc hm)

/-- Capacity for redundant binary digits in a chain of square folds. -/
def twistCap : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*twistCap j+2

theorem twistCap_formula (j : ℕ) : twistCap j = 2*(2^j-1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hp : 0<(2:ℕ)^j := pow_pos (by decide) _
    rw [twistCap,ih,pow_succ]
    omega

theorem twist_digit (C a : ℕ) (ha : a≤2*C+2) :
    ∃ b e : ℕ, b≤C ∧ e≤2 ∧ a=e+b*2 := by
  by_cases h : a≤2*C+1
  · exact ⟨a/2,a%2,by omega,by omega,by omega⟩
  · exact ⟨C,2,le_rfl,le_rfl,by omega⟩

/-- All twists in the entire redundant-digit interval are attainable.
The fold multipliers are 1, 2 and 4, so the digit bound stays three. -/
theorem stable_two_twist (q : ℕ) (h : Stable 3 q) (j a : ℕ)
    (ha : a≤twistCap j) : Stable 3 (2^a*q^(2^j)) := by
  induction j generalizing a with
  | zero =>
    have hz : a=0 := by simpa [twistCap] using ha
    subst a
    simpa using h
  | succ j ih =>
    obtain ⟨b,e,hb,he,hae⟩ := twist_digit (twistCap j) a (by simpa [twistCap] using ha)
    have hm : (2:ℕ)^e≤4 := by
      interval_cases e <;> decide
    have hs := (ih b hb).fold (z := 2^e) (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) e)) (by omega : 2^e≤3+1)
    have hden : 2^e*(2^b*q^(2^j))^2=2^a*q^(2^(j+1)) := by
      calc
        _ = (2^e*(2^b)^2)*(q^(2^j))^2 := by rw [mul_pow,mul_assoc]
        _ = 2^(e+b*2)*q^(2^j*2) := by rw [pow_add,pow_mul,pow_mul]
        _ = 2^a*q^(2^(j+1)) := by rw [←hae,pow_succ (2:ℕ) j]
    rw [hden] at hs
    exact hs

theorem seven_two_twist (c j a : ℕ) (hc : 3≤c) (hm : c≤33) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*7^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (7^c) (stable_7_expanded c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound

theorem eleven_two_twist (c j a : ℕ) (hc : 3≤c) (hm : c≤29) (ho : c%2=1)
    (ha : a≤2*(2^j-1)) : Bound (2^a*11^(c*2^j)) 3 := by
  have hcap : a≤twistCap j := by rwa [twistCap_formula]
  have hh := stable_two_twist (11^c) (stable_11_expanded c hc hm ho) j a hcap
  simpa only [pow_mul] using hh.bound


/-- Exponent pairs generated by exactly j folds, stripping the oldest digit first. -/
def Schedule : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a = 0 ∧ b = 0
  | j+1, a, b => ∃ u v e f : ℕ, Schedule j u v ∧ e+2*f ≤ 2 ∧
      a = u+2^j*e ∧ b = v+2^j*f

def Fits (j a b : ℕ) : Prop :=
  a+2*b ≤ 2*(2^j-1) ∧ ∀ k : ℕ, k ≤ j →
    a % 2^k + 2*(b % 2^k) ≤ 2*(2^k-1)

theorem low_digit_mod (u j e k : ℕ) (hk : k ≤ j) :
    (u+2^j*e) % 2^k = u % 2^k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,mul_assoc,Nat.add_mul_mod_self_left]

theorem split_top (t a b : ℕ) (ht : 0 < t)
    (cap : a+2*b ≤ 2*(t*2-1)) (lo : a%t+2*(b%t) ≤ 2*(t-1)) :
    ∃ u v e f : ℕ, u+2*v ≤ 2*(t-1) ∧ e+2*f ≤ 2 ∧ a=u+t*e ∧ b=v+t*f := by
  by_cases hb : t ≤ b
  · exact ⟨a,b-t,0,1,by omega,by decide,by omega,by omega⟩
  by_cases ha : t*2 ≤ a
  · exact ⟨a-t*2,b,2,0,by omega,by decide,by omega,by omega⟩
  rw [Nat.mod_eq_of_lt (show b<t by omega)] at lo
  by_cases h : t ≤ a
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show a-t<t by omega)] at lo
    exact ⟨a-t,b,1,0,lo,by decide,by omega,by omega⟩
  rw [Nat.mod_eq_of_lt (show a<t by omega)] at lo
  exact ⟨a,b,0,0,lo,by decide,by omega,by omega⟩

theorem schedule_iff (j a b : ℕ) : Schedule j a b ↔ Fits j a b := by
  induction j generalizing a b with
  | zero =>
    simp [Schedule,Fits]
    omega
  | succ j ih =>
    have ht : 0 < (2:ℕ)^j := pow_pos (by decide) _
    rw [Schedule]
    constructor
    · rintro ⟨u,v,e,f,prev,he,rfl,rfl⟩
      obtain ⟨cap,lo⟩ := (ih u v).mp prev
      have big : u+2^j*e+2*(v+2^j*f) ≤ 2*(2^(j+1)-1) := by
        have z := Nat.mul_le_mul_left (2^j) he
        rw [mul_add,← mul_assoc (2^j) 2 f,mul_comm (2^j) 2,mul_assoc 2] at z
        rw [pow_succ]
        omega
      refine ⟨big,fun k hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · have l := Nat.mod_le (u+2^j*e) (2^(j+1))
        have r := Nat.mod_le (v+2^j*f) (2^(j+1))
        omega
      · have le : k ≤ j := by omega
        rw [low_digit_mod _ _ _ _ le,low_digit_mod _ _ _ _ le]
        exact lo k le
    · rintro ⟨cap,lo⟩
      rw [pow_succ] at cap
      obtain ⟨u,v,e,f,small,he,rfl,rfl⟩ := split_top _ a b ht cap (lo j (by omega))
      refine ⟨u,v,e,f,(ih u v).mpr ⟨small,?_⟩,he,rfl,rfl⟩
      intro k hk
      have z := lo k (by omega)
      rw [low_digit_mod _ _ _ _ hk,low_digit_mod _ _ _ _ hk] at z
      exact z

theorem mixed_folds (j a b q : ℕ) (hq : Stable 3 q) (ok : Schedule j a b) :
    Stable 3 (2^a * 3^b * q^(2^j)) := by
  induction j generalizing a b q with
  | zero =>
    rw [Schedule] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simpa using hq
  | succ j ih =>
    rw [Schedule] at ok
    obtain ⟨u,v,e,f,prev,he,rfl,rfl⟩ := ok
    have hm : 1 ≤ 2^e*3^f ∧ 2^e*3^f ≤ (3:ℕ)+1 := by
      have cases : (e=0 ∧ f=0) ∨ (e=1 ∧ f=0) ∨ (e=2 ∧ f=0) ∨ (e=0 ∧ f=1) := by omega
      rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have hs := ih u v _ (hq.fold (z := 2^e*3^f) hm.1 hm.2) prev
    have den : 2^u * 3^v * (2^e * 3^f * q^2)^(2^j) =
        2^(u+2^j*e) * 3^(v+2^j*f) * q^(2^(j+1)) := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,pow_add,pow_add,
        pow_succ (2:ℕ) j,mul_comm e (2^j),mul_comm f (2^j),mul_comm 2 (2^j)]
      ac_rfl
    rw [den] at hs
    exact hs

theorem stable_mixed (j a b q : ℕ) (hq : Stable 3 q) (ok : Fits j a b) :
    Stable 3 (2^a * 3^b * q^(2^j)) :=
  mixed_folds j a b q hq ((schedule_iff j a b).mpr ok)

end ProofAtlas500.SmallDigitAdvance
