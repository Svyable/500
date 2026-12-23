import Gap

namespace Bridge

private theorem eliminate (q j : ℕ) (hq : 2 ≤ q)
    (pr : (q^j*q^j+q^j+1).Prime)
    (casesJ : j = 2 ∨ j = 4 ∨ j = 5) : False := by
  let w := q*q+q+1
  have e : w ∣ q^j*q^j+q^j+1 := by
    rcases casesJ with rfl|rfl|rfl
    · exact ⟨(q-1)*q+1,by
        unfold w
        obtain ⟨b,rfl⟩ : ∃ b, q = b+1 := ⟨q-1,by omega⟩
        rw [Nat.add_sub_cancel]; ring⟩
    · exact ⟨((q-1)*q+1)*((q^2-1)*q^2+1),by
        unfold w
        obtain ⟨b,rfl⟩ : ∃ b, q = b+1 := ⟨q-1,by omega⟩
        rw [Nat.add_sub_cancel,show (b+1)^2-1 = b^2+2*b by
          rw [show (b+1)^2 = b^2+2*b+1 by ring]; omega]
        ring⟩
    · exact ⟨(q^8-q^7)+q^4*(q-1)+(q^3-q)+1,by
        unfold w
        obtain ⟨b,rfl⟩ : ∃ b, q = b+1 := ⟨q-1,by omega⟩
        rw [Nat.add_sub_cancel,show (b+1)^8-(b+1)^7 = (b+1)^7*b by
              rw [pow_succ, mul_add, mul_one,Nat.add_sub_cancel],
            show (b+1)^3-(b+1) = b^3+3*b^2+2*b by
              rw [show (b+1)^3 = b^3+3*b^2+2*b+(b+1) by ring, Nat.add_sub_cancel]]
        ring⟩
  have lt : q < q^j := by
    have a := Nat.pow_le_pow_right (by omega : 0 < q) (show 2 ≤ j by omega)
    rw [pow_two] at a
    have b := Nat.mul_le_mul_left q hq
    omega
  have le := Nat.mul_le_mul lt.le lt.le
  unfold w at *
  rcases pr.eq_one_or_self_of_dvd _ e with h|h <;> omega

private theorem cubeCase {q t e k : ℕ} (p : q.Prime) (side : t=q^3 ∨ t=q^3+1)
    (three : 3 ∣ t) (cover : t ∣ 3*k*2^e) (hk : 0 < k) (cap : k ≤ 5) :
    q^3 = 8 := by
  have oddPart (m : ℕ) (dv : m ∣ t) (odd : m % 2 = 1) : m ≤ 15 := by
    have cp : m.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
    have h : m ∣ 3*k := (cp.pow_right e).dvd_of_dvd_mul_right (dv.trans cover)
    exact (Nat.le_of_dvd (by omega) h).trans (by omega)
  rcases side with rfl|rfl
  · have h := (by decide : Nat.Prime 3).dvd_of_dvd_pow three
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) p).mp h
    subst q
    have := oddPart 27 (dvd_refl _) (by decide)
    omega
  · have hq := p.two_le
    let m := q*(q-1)+1
    have dv : m ∣ q^3+1 := by
      refine ⟨q+1,?_⟩
      unfold m
      obtain ⟨a,rfl⟩ : ∃ a, q = a+1 := ⟨q-1,by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    have odd : m%2 = 1 := by
      unfold m
      rw [Nat.add_mod,Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h|h
      · rw [h,zero_mul]; rfl
      · rw [h,show (q-1)%2=0 by omega]
    have small := oddPart m dv odd
    have bound : q ≤ 4 := by
      by_contra! h
      have l := Nat.mul_le_mul h (show 4 ≤ q-1 by omega)
      unfold m at small
      omega
    have eq : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases eq with rfl|rfl|rfl
    · rfl
    · exact False.elim ((by decide : ¬ 3 ∣ 3^3+1) three)
    · exact False.elim ((by decide : ¬ Nat.Prime 4) p)

/-- For prime group order, let t be the multiple of 3 among n and n+1.
If the odd part of t is at most 15, n is prime or exactly 8. -/
theorem smallOddPart {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    {d : I → G} {n t u e : ℕ} (P : Perfect d) (size : Fintype.card I = n+1)
    (order : Fintype.card G = n*n+n+1) (prime : (n*n+n+1).Prime)
    (hn : 2 ≤ n) (side : t=n ∨ t=n+1) (three : 3 ∣ t)
    (form : t = u*2^e) (bound : u ≤ 15) : n.Prime ∨ n = 8 := by
  have cu : 3 ∣ u := by
    rw [form] at three
    exact ((by decide : Nat.Prime 3).dvd_mul.mp three).resolve_right
      (fun h => (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h))
  obtain ⟨k,rfl⟩ := cu
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,mul_zero,zero_mul] at form
    omega
  have cover : t ∣ 3*k*2^e := dvd_of_eq form
  obtain ⟨p,j,hp,cap,eq⟩ := shortPower P size order prime hn side three cover hk (by omega)
  subst n
  rcases (show j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 2 ∨ j = 4 ∨ j = 5 by omega)
    with rfl|rfl|rfl|other
  · simp at hn
  · left; simpa using hp
  · exact .inr (cubeCase hp side three cover hk (by omega))
  · exact False.elim (eliminate p j hp.two_le prime other)

#print axioms smallOddPart
end Bridge
