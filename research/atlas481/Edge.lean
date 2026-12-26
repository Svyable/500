import Least

namespace Bridge
variable {n v p k : ℕ}

private theorem edgeLift {x r : ℕ} (hn : n%2 = 1) (hp : 2 ≤ p)
    (op : p%2 = 1) (ox : x%2 = 1) (dv : p ∣ n) (dx : p ∣ x)
    (formula : v = n*n+n+1) (small : x ≤ 2*p*v)
    (hr : 0 < r) (lt : r < v) (kind : r = 1 ∨ r = n ∨ r = n^2)
    (eq : x ≡ r [MOD v]) : n ∣ x ∨ x = 1 + v*(p-1) := by
  have h : x % v = r := Eq.trans eq (Nat.mod_eq_of_lt lt)
  let c := x / v
  have ec : r + v*c = x := by simpa only [h] using Nat.mod_add_div x v
  clear_value c
  have low : c < 2*p := by
    by_contra! ge
    have u := Nat.mul_le_mul_right v ge
    rw [Nat.mul_comm c v] at u
    omega
  have even : c%2 = 0 := by
    have odd : r%2 = 1 := by
      rcases kind with rfl|rfl|rfl
      · decide
      · exact hn
      · rw [pow_two,Nat.mul_mod,hn]
    have ov : v%2 = 1 := by
      rw [formula,Nat.add_mod,Nat.add_mod (n*n),Nat.mul_mod,hn]
    rw [← ec,Nat.add_mod,Nat.mul_mod,ov,odd] at ox
    omega
  have wc : p ∣ r+c := by
    have h' : p ∣ (n*n+n)*c := dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_of_dvd_left dv _) dv) _
    rw [← ec,formula,add_mul,one_mul,← add_assoc,add_right_comm] at dx
    exact (Nat.dvd_add_iff_left h').mpr dx
  have range (b : ℕ) (u : p ∣ b) (l : b ≤ 2*p) : b=0 ∨ b=p ∨ b=2*p := by
    obtain ⟨j,rfl⟩ := u
    rw [mul_comm] at l
    have j2 : j ≤ 2 := by
      by_contra! bad
      exact (Nat.mul_lt_mul_of_pos_right bad (by omega : 0 < p)).not_ge l
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp [mul_comm]
  rcases kind with rfl|d
  · have u := range _ wc (by omega)
    right
    rw [← ec,show c = p-1 by omega]
  have rd : n ∣ r := by rcases d with rfl|rfl; exact dvd_refl _; exact dvd_pow_self _ (by decide)
  have u := range _ ((Nat.dvd_add_iff_right (dv.trans rd)).mpr wc) low.le
  rw [← ec,show c=0 by omega,mul_zero,add_zero]
  exact .inl rd

theorem oddEdge (hn : n%2 = 1) (hp : 2 ≤ p) (op : p%2 = 1)
    (dv : p ∣ n) (hk : 0 < k) (prime : (n*n+n+1).Prime)
    (small : p^k ≤ 2*p*(n*n+n+1)) (hit : p^(3*k) ≡ 1 [MOD n*n+n+1]) :
    n ∣ p^k ∨ p^k = 1 + (n*n+n+1)*(p-1) := by
  let v := n*n+n+1
  have : Fact v.Prime := ⟨prime⟩
  have c : ((p^k : ℕ) : ZMod v)^3 = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod v),ZMod.natCast_eq_natCast_iff,← pow_mul,mul_comm k]
    exact hit
  have ox : p^k%2=1 := by rw [Nat.pow_mod,op,one_pow]; decide
  have dx := dvd_pow_self p (show k ≠ 0 by omega)
  have pos : 0 < n := by omega
  have big := Nat.mul_pos pos pos
  rcases cubeRoots (n := n) rfl c with h|h|h
  · rw [← Nat.cast_one (R := ZMod v),ZMod.natCast_eq_natCast_iff] at h
    exact edgeLift hn hp op ox dv dx rfl small (by decide) (by omega) (.inl rfl) h
  · rw [ZMod.natCast_eq_natCast_iff] at h
    exact edgeLift hn hp op ox dv dx rfl small pos (by omega) (.inr (.inl rfl)) h
  · rw [pow_two,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff] at h
    exact edgeLift hn hp op ox dv dx rfl small big (by omega) (.inr (.inr (pow_two _).symm)) h

/-- If a length-seven repunit equals n²+n+1 and p divides n, then
n is p modulo p². The two adjacent candidates straddle the target. -/
theorem noSeven (hp : 3 ≤ p) (dv : p ∣ n)
    (eq : p^7 = 1+(n*n+n+1)*(p-1)) : False := by
  let R := p^6+p^5+p^4+p^3+p^2+p+1
  have e : n*n+n+1 = R := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < p-1)
    apply Nat.add_left_cancel (n := 1)
    rw [← eq]
    unfold R
    obtain ⟨b,rfl⟩ : ∃ b, p=b+1 := ⟨p-1,by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have lo : p^3+p < n := by
    by_contra! bad
    have l := Nat.mul_le_mul bad bad
    have u : (p^3+p)*(p^3+p)+(p^3+p)+1 < R := by
      unfold R
      obtain ⟨b,rfl⟩ : ∃ b, p=b+3 := ⟨p-3,by omega⟩
      ring_nf
      omega
    omega
  have hi : n < p^3+p^2 := by
    by_contra! bad
    have l := Nat.mul_le_mul bad bad
    have u : R < (p^3+p^2)*(p^3+p^2)+(p^3+p^2)+1 := by
      unfold R
      obtain ⟨b,rfl⟩ : ∃ b, p=b+3 := ⟨p-3,by omega⟩
      ring_nf
      omega
    omega
  have d : p^2 ∣ n-(p^3+p) := by
    have r : p^2 ∣ R - (p^3+p+1) := by
      refine ⟨p^4+p^3+p^2+1,?_⟩
      exact Nat.sub_eq_of_eq_add (by unfold R; ring)
    rw [← e,show n*n+n+1-(p^3+p+1) = n*n+(n-(p^3+p)) by omega] at r
    exact (Nat.dvd_add_iff_right (by rw [pow_two]; exact Nat.mul_dvd_mul dv dv : p^2 ∣ n*n)).mpr r
  have l := Nat.le_of_dvd (by omega : 0 < n-(p^3+p)) d
  omega

theorem semiprime21 {r : ℕ} (pp : p.Prime) (rp : r.Prime) (lt : p < r)
    (hn : n = p*r) (odd : n%2=1) (prime : (n*n+n+1).Prime)
    (hit : p^21 ≡ 1 [MOD n*n+n+1]) :
    2*(n*n+n+1) < p^6 := by
  have dv : p ∣ n := hn.symm ▸ Nat.dvd_mul_right p r
  have op := pp.eq_two_or_odd.resolve_left (fun e => by rw [e] at dv; omega)
  have hp := pp.two_le
  by_contra! bad
  have small : p^7 ≤ 2*p*(n*n+n+1) := by
    rw [show p^7 = p*(p^6) by ring,show 2*p*(n*n+n+1) = p*(2*(n*n+n+1)) by ring]
    exact Nat.mul_le_mul_left _ bad
  rcases oddEdge odd hp op dv (by decide : 0 < 7) prime small hit with d|e
  · have rd : r ∣ n := hn.symm ▸ Nat.dvd_mul_left r p
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq rp pp).mp (rp.dvd_of_dvd_pow (rd.trans d))).symm
  · exact noSeven (by omega) dv e

#print axioms oddEdge
#print axioms noSeven
#print axioms semiprime21
end Bridge
