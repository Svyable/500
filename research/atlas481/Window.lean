import Edge

namespace Bridge
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def witness : List ℕ := [2, 0, 19, 0, 5, 0, 0, 13, 5, 13, 523, 13, 5, 0, 17, 11, 5, 19, 193, 13, 5, 13, 17, 13, 5, 11, 227, 2749, 5, 31, 17, 13, 5, 13, 31, 11, 5, 673, 17, 29, 5, 41, 1453, 13, 5, 11, 17, 13, 5, 31, 19, 12466418992213357, 5, 19, 17, 11, 5, 13, 2131, 13, 5, 41, 17, 211, 5, 11, 44059, 13, 5, 13, 17, 13, 5, 53, 19, 11, 5, 179, 17, 13, 5, 13, 643, 13, 5, 11, 17, 13729, 5, 19, 461, 13, 5, 13, 17, 11, 5, 523, 203922689, 31, 5, 41, 17, 13, 5, 11, 43, 13, 5, 31, 17, 353, 5, 103, 31, 11, 5, 13, 17, 13, 5, 41, 19, 29, 5, 11, 17, 13, 5, 13, 47, 13, 5, 503, 17, 11, 5, 229, 839, 13, 5, 13, 17, 13, 5, 11, 19, 67, 5, 31, 17, 13, 5, 13, 31, 11, 5, 389437, 17, 31, 5, 19, 43, 13, 5, 11, 17, 13, 5, 31, 27241, 389083, 5, 157, 17, 11, 5, 13, 541, 13, 5, 41, 17, 4561, 5, 11, 337, 13, 5, 13, 17, 13, 5, 881, 19, 11, 5, 19, 17, 13, 5, 13, 67, 13, 5, 11, 17, 29, 5, 31, 193, 13, 5, 13, 17, 11, 5, 1051, 19, 31, 5, 41, 17, 13, 5, 11, 193, 13, 5, 31, 17, 407757079, 5, 19, 31, 11, 5, 13, 17, 13, 5, 41, 193, 283, 5, 11, 17, 13, 5, 13, 1299499, 13, 5, 199, 17, 11, 5, 67, 1483, 13, 5, 13, 17, 13, 5, 11, 19, 55807, 5, 19, 17, 13, 5, 13, 31, 11, 5, 157, 17, 31, 5, 41, 82463, 13, 5, 11, 17, 13, 5, 31, 19, 29, 5, 499, 17, 11, 5, 13, 823, 13, 5, 41, 17, 881, 5, 11, 193, 13, 5, 13, 17, 13, 5, 349, 31, 11, 5, 103, 17, 13, 5, 13, 101, 13, 5, 11, 17, 479, 5, 31, 43, 13, 5, 13, 17, 11, 5, 47, 19, 31, 5, 19, 17, 13, 5, 11, 139, 13, 5, 31, 17, 103, 5, 223, 31, 11, 5, 13, 17, 13, 5, 41, 19, 149, 5, 11, 17, 13, 5, 13, 373, 13, 5, 673, 17, 11, 5, 19, 719, 13, 5, 13, 17, 13, 5, 11, 43, 2677, 5, 31, 17, 13, 5, 13, 31, 11, 5, 457, 17, 31, 5, 41, 103, 13, 5, 11, 17, 13, 5, 31, 19, 67, 5, 19, 17, 11, 5, 13, 167, 13, 5, 41, 17, 311, 5, 11, 1129, 13, 5, 13, 17, 13, 5, 157, 19, 11, 5, 53, 17, 13, 5, 13, 43, 13, 5, 11, 17, 163, 5, 19, 2389, 13, 5, 13, 17, 11, 5, 197]

private def entry (e : ℕ) : Prop :=
  let n := 21*2^e-1
  let v := n*n+n+1
  let b := witness[e]?.getD 0
  (1 < b ∧ b < v ∧ b ∣ v) ∨
  (1 < b ∧ b ∣ n ∧ b^6 ≤ 2*v) ∨
  n=41 ∨ n=167 ∨ n=172031 ∨ n=671 ∨ n=1343

private instance (e : ℕ) : Decidable (entry e) := by unfold entry; infer_instance

private theorem certificate : (List.range 458).all (fun i => decide (entry i)) = true := by
  decide +kernel

private theorem small {n p r : ℕ} (pp : p.Prime) (rp : r.Prime) (lt : p < r)
    (hn : n=p*r) (hit : p^21 ≡ 1 [MOD n*n+n+1])
    (ex : n=41 ∨ n=167 ∨ n=172031 ∨ n=671 ∨ n=1343) : False := by
  have pd : p ∣ n := hn.symm ▸ Nat.dvd_mul_right p r
  have notPrime (pr : n.Prime) : False := by
    have en := (Nat.prime_dvd_prime_iff_eq pp pr).mp pd
    have l := Nat.mul_lt_mul_of_pos_left rp.one_lt pp.pos
    rw [mul_one] at l
    omega
  have le : p*p < n := hn.symm ▸ Nat.mul_lt_mul_of_pos_left lt pp.pos
  rcases ex with h|h|h|h|h
  · exact notPrime (by rw [h]; decide)
  · exact notPrime (by rw [h]; decide)
  · have cert : (List.range 415).all (fun i => decide (i ∣ 172031 → i ≤ 1)) = true := by decide +kernel
    rw [h] at pd le
    have ub : p < 415 := by
      by_contra! bad
      have z := Nat.mul_le_mul bad bad
      omega
    exact pp.one_lt.not_ge ((of_decide_eq_true (List.all_eq_true.mp cert p
      (List.mem_range.mpr ub))) pd)
  · rw [h] at pd hit le
    rcases pp.dvd_mul.mp (show p ∣ 11*61 from pd) with u|u
    · have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 11)).mp u
      rw [eq] at hit; exact (by decide : ¬ 11^21 ≡ 1 [MOD 671*671+671+1]) hit
    · have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 61)).mp u
      rw [eq] at le; exact (by decide : ¬ 61*61 < 671) le
  · rw [h] at pd hit le
    rcases pp.dvd_mul.mp (show p ∣ 17*79 from pd) with u|u
    · have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp u
      rw [eq] at hit; exact (by decide : ¬ 17^21 ≡ 1 [MOD 1343*1343+1343+1]) hit
    · have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 79)).mp u
      rw [eq] at le; exact (by decide : ¬ 79*79 < 1343) le

theorem window21 {n p r e : ℕ} (pp : p.Prime) (rp : r.Prime) (lt : p < r)
    (hn : n=p*r) (prime : (n*n+n+1).Prime) (form : n+1=21*2^e) (bound : e ≤ 457) :
    ¬ p^21 ≡ 1 [MOD n*n+n+1] := by
  intro hit
  have pos : e ≠ 0 := by
    intro he
    rw [he,pow_zero,mul_one] at form
    have w : 2 ∣ p*r := hn ▸ (show 2 ∣ n by omega)
    have a := pp.two_le
    rcases (by decide : Nat.Prime 2).dvd_mul.mp w with d|d
    · have u := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) pp).mp d
      rw [← u] at hn
      have h : r=10 := by omega
      rw [h] at rp
      exact (by decide : ¬ Nat.Prime 10) rp
    · have u := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) rp).mp d
      omega
  have f := of_decide_eq_true (List.all_eq_true.mp certificate e
    (List.mem_range.mpr (by omega)))
  unfold entry at f
  dsimp only at f
  rw [← form,Nat.add_sub_cancel] at f
  rcases f with ⟨lo,hi,dv⟩|⟨lo,dv,cap⟩|ex
  · rcases prime.eq_one_or_self_of_dvd _ dv with h|h <;> omega
  · have odd : n%2 = 1 := by
      cases e with
      | zero => contradiction
      | succ e => rw [pow_succ] at form; omega
    have l := semiprime21 pp rp lt hn odd prime hit
    let b := witness[e]?.getD 0
    have pb : p ≤ b := by
      have pr := Nat.minFac_prime (show b ≠ 1 by omega)
      have div := (Nat.minFac_dvd b).trans dv
      rw [hn] at div
      have ub := Nat.minFac_le (show 0 < b by omega)
      rcases pr.dvd_mul.mp div with h|h
      · exact ((Nat.prime_dvd_prime_iff_eq pr pp).mp h).symm.le.trans ub
      · exact lt.le.trans (((Nat.prime_dvd_prime_iff_eq pr rp).mp h).symm.le.trans ub)
    exact l.not_ge ((Nat.pow_le_pow_left pb 6).trans cap)
  · exact small pp rp lt hn hit ex

#print axioms window21
end Bridge
