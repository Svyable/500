import Std

namespace Markov

def Triple (a b m : Nat) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a + b*b + m*m = 3*m*a*b

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem bounds {a x m q : Nat} (hm : 3 ≤ m) (hq : q + 2 = 3*m)
    (h : Triple a (a+x) m) :
    x*x + m*m = q*(a*(a+x)) ∧ 5*(a*x) + 2 < 2*m := by
  obtain ⟨ha, _, hb, he⟩ := h
  have e : x*x + m*m = q*(a*(a+x)) := by
    have := congrArg (fun t => t*(a*(a+x))) hq
    grind
  refine ⟨e, ?_⟩
  have short : 5*x < 2*m := by
    have h₁ := Nat.mul_le_mul_left q (Nat.mul_le_mul ha (Nat.add_le_add_right ha x))
    have h₃ := congrArg (fun t => t*(1+x)) hq
    apply Nat.lt_of_not_ge; intro hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    have hk₁ := congrArg (fun t => t*x) hk
    have hk₂ := congrArg (fun t => t*m) hk
    have := Nat.mul_le_mul_left k (show 5*x ≤ 13*m by omega)
    grind
  have sq := Nat.mul_le_mul (Nat.le_of_lt short) (Nat.le_of_lt short)
  have aa := Nat.mul_le_mul_left q (Nat.mul_le_mul ha ha)
  apply Nat.lt_of_not_ge
  intro hn
  have bad := Nat.mul_le_mul_left q hn
  have qm := congrArg (fun t => t*m) hq
  grind

private theorem cancel {p n r s : Nat} (hp : Prime p) (h : p^n ∣ r*s)
    (hr : ¬p ∣ r) : p^n ∣ s := by
  have hc : Nat.Coprime p r := by
    rcases hp.2 _ (Nat.gcd_dvd_left p r) with h' | h'
    · exact h'
    · exact False.elim (hr (h' ▸ Nat.gcd_dvd_right p r))
  exact (hc.pow_left n).dvd_of_dvd_mul_left h

private theorem splitPrime {p r s : Nat} (hp : Prime p) (h : p ∣ r*s) :
    p ∣ r ∨ p ∣ s := by
  by_cases hr : p ∣ r
  · exact .inl hr
  · exact .inr (by simpa using cancel (n := 1) hp (by simpa using h : p^1 ∣ r*s) hr)

private theorem separate {p n x y m q u v : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hq : q + 2 = 3*m) (hd : p^n ∣ q)
    (hx : x*x + m*m = q*u) (hy : y*y + m*m = q*v)
    (small : x+y < p^n) (lt : x < y) : False := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have hprod : p^n ∣ z*(x+y) := by
    have e : z*(x+y) + q*u = q*v := by grind
    exact (Nat.dvd_add_left (Nat.dvd_trans hd (Nat.dvd_mul_right q u))).mp
      (e.symm ▸ Nat.dvd_trans hd (Nat.dvd_mul_right q v))
  have pq : p ∣ q := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn)) hd
  by_cases h : p ∣ z
  · have h' : ¬p ∣ x+y := by
      intro hs
      have h2x : p ∣ 2*x := by
        apply (Nat.dvd_add_left h).mp
        rwa [show 2*x+z = x+y by omega]
      have np : ¬p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide) d; omega
      have px := (splitPrime hp h2x).resolve_left np
      have hmm : p ∣ m*m := by
        apply (Nat.dvd_add_right (Nat.dvd_trans px (Nat.dvd_mul_right x x))).mp
        rw [hx]
        exact Nat.dvd_trans pq (Nat.dvd_mul_right q u)
      have pm := (splitPrime hp hmm).elim id id
      apply np
      apply (Nat.dvd_add_right pq).mp
      rw [hq]
      exact Nat.dvd_trans pm (Nat.dvd_mul_left m 3)
    have := Nat.le_of_dvd (show 0 < z by omega) (cancel hp (by rwa [Nat.mul_comm]) h' : p^n ∣ z)
    omega
  · have := Nat.le_of_dvd (show 0 < x+y by omega) (cancel hp hprod h)
    omega

private theorem sameLeft {a b d m : Nat} (h : Triple a b m) (g : Triple a d m) : b = d := by
  obtain ⟨ha, _, hb, he⟩ := h
  obtain ⟨_, _, hd, hf⟩ := g
  have hs : (3*m*a)*(b) + (b+d)*d = (3*m*a)*d + (b+d)*b := by grind
  have hlt := Nat.mul_le_mul_left (3*m) ha
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show b+d ≤ 3*m*a by omega)
  have hkb := congrArg (fun t => t*b) hk
  have hkd := congrArg (fun t => t*d) hk
  exact Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) (by grind)

private theorem ordered {a b c d m q p n : Nat} (hm : 3 ≤ m)
    (hq : q + 2 = 3*m) (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : p^n ∣ q) (large : q ≤ 5*p^n ∨ 4*q ≤ 15*a*p^n)
    (h : Triple a b m) (g : Triple c d m) (ac : a < c) : False := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h.2.1
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le g.2.1
  obtain ⟨hx,bx⟩ := bounds hm hq h
  obtain ⟨hy,byy⟩ := bounds hm hq g
  have ha := h.1
  have small : x+y < p^n := by
    rcases large with l | l
    · have := Nat.mul_le_mul_right x ha
      have := Nat.mul_le_mul_right y (show 2 ≤ c by omega)
      omega
    · apply Nat.lt_of_not_ge
      intro bad
      have := Nat.mul_le_mul_left a bad
      have := Nat.mul_le_mul_right y (Nat.le_of_lt ac)
      grind
  have xy : x = y := by
    rcases Nat.lt_trichotomy x y with lt | eq | gt
    · exact False.elim (separate hp hp2 hn hq hd hx hy small lt)
    · exact eq
    · exact False.elim (separate hp hp2 hn hq hd hy hx (by omega) gt)
  subst y
  have eq := Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) (hx.symm.trans hy)
  have := Nat.mul_lt_mul_of_pos_right ac (show 0 < a+x by omega)
  have := Nat.mul_le_mul_left c (show a+x ≤ c+x by omega)
  omega

theorem unique_scaled {a b c d m p n : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : p^n ∣ 3*m-2) (large : 3*m-2 ≤ 5*p^n ∨ 4*(3*m-2) ≤ 15*min a c*p^n)
    (h : Triple a b m) (g : Triple c d m) : a = c ∧ b = d := by
  have ha := h.1
  have hab := h.2.1
  have hb := h.2.2.1
  have hc := g.1
  have hcd := g.2.1
  have hd' := g.2.2.1
  have hm : 3 ≤ m := by
    have pp : p ∣ 3*m-2 := Nat.dvd_trans (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn)) hd
    have := Nat.le_of_dvd (show 0 < 3*m-2 by omega) pp
    by_cases he : m = 2
    · subst m
      have pp4 : p ∣ 4 := pp
      have pp2 := (splitPrime hp (show p ∣ 2*2 from pp4)).elim id id
      have := Nat.le_of_dvd (by decide) pp2
      omega
    · omega
  rcases Nat.lt_trichotomy a c with lt | eq | gt
  · rw [Nat.min_eq_left (Nat.le_of_lt lt)] at large
    exact False.elim (ordered hm (by omega) hp hp2 hn hd large h g lt)
  · subst c
    exact ⟨rfl, sameLeft h g⟩
  · rw [Nat.min_eq_right (Nat.le_of_lt gt)] at large
    exact False.elim (ordered hm (by omega) hp hp2 hn hd large g h gt)

theorem unique {a b c d m p n : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : p^n ∣ 3*m-2) (large : 3*m-2 ≤ 5*p^n)
    (h : Triple a b m) (g : Triple c d m) : a = c ∧ b = d :=
  unique_scaled hp hp2 hn hd (.inl large) h g

end Markov
