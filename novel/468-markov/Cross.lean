import Coupled

namespace Markov

private theorem reverseOrder {a b c d m : Int} (ha : 1 ≤ a) (ac : a < c)
    (cd : c ≤ d) (bm : b ≤ m) (dm : d ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : c*c+d*d+m*m = 3*m*c*d) :
    d < b := by
  apply Int.lt_of_not_ge
  intro bad
  have := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ m by omega)
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ m by omega)
  have h₁ := Int.mul_pos (show 0 < c-a by omega) (show 0 < 3*m*d-c-a by grind)
  have h₂ := Int.mul_nonneg (show 0 ≤ d-b by omega) (show 0 ≤ 3*m*a-b-d by grind)
  grind

private theorem crossed {a b c d m : Int} {p n : Nat}
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : c*c+d*d+m*m = 3*m*c*d)
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (pm : (↑(p^n) : Int) ∣ m)
    (pa : ¬(p:Int) ∣ a) (pc : ¬(p:Int) ∣ c) :
    (↑(p^(n+n)) : Int) ∣ b*c-a*d ∨ (↑(p^(n+n)) : Int) ∣ b*d-a*c := by
  have iden : (b*c-a*d)*(b*d-a*c) = m*m*(a*b-c*d) := by
    have := congrArg (fun x => c*d*x) he
    have := congrArg (fun x => a*b*x) hf
    grind
  have div : (↑(p^(n+n)) : Int) ∣ (b*c-a*d)*(b*d-a*c) := by
    rw [iden, Nat.pow_add, Int.natCast_mul]
    exact Int.dvd_mul_of_dvd_left (Int.mul_dvd_mul pm pm)
  by_cases h : (p:Int) ∣ b*c-a*d
  · left
    apply factor hp _ _ (by rw [Int.mul_comm]; exact div)
    intro h'
    have pm' : (p:Int) ∣ m :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn))) pm
    have dif := Int.dvd_add (show (p:Int) ∣ (b*c-a*d)*b from Int.dvd_mul_of_dvd_left h)
      (show (p:Int) ∣ (b*d-a*c)*a from Int.dvd_mul_of_dvd_left h')
    rw [show (b*c-a*d)*b+(b*d-a*c)*a=c*(b*b-a*a) by grind] at dif
    have minus := (primeFactor hp dif).resolve_left pc
    have plus : (p:Int) ∣ a*a+b*b := by
      rw [show a*a+b*b=3*m*a*b-m*m by omega]
      exact Int.dvd_sub (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left
        (Int.dvd_trans pm' (Int.dvd_mul_left 3 m)))) (Int.dvd_mul_of_dvd_left pm')
    have bad := Int.dvd_sub plus minus
    rw [show a*a+b*b-(b*b-a*a)=2*(a*a) by omega] at bad
    have p2 : ¬(p:Int) ∣ 2 := fun h => by have := Int.le_of_dvd (by decide) h; omega
    exact pa ((primeFactor hp ((primeFactor hp bad).resolve_left p2)).elim id id)
  · exact .inr (factor hp _ _ div h)

private theorem budget {a b c d m : Int} {p n h : Nat}
    (ha : 1 ≤ a) (hab : a ≤ b) (ac : a < c) (cd : c ≤ d) (bm : b ≤ m) (dm : d ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : c*c+d*d+m*m = 3*m*c*d)
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n) (hm : m = ↑(p^n)*(h:Int)) :
    4*c < (h:Int)*h := by
  have db := reverseOrder ha ac cd bm dm he hf
  have pm : (↑(p^n) : Int) ∣ m := ⟨h,hm⟩
  have pm' : (p:Int) ∣ m :=
    Int.dvd_trans (Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn))) pm
  have pa := (units ha hab bm he hp pm').1
  have pc := (units (by omega) cd dm hf hp pm').1
  have lt : (↑(p^(n+n)) : Int) < b*d := by
    have l := Int.mul_lt_mul_of_pos_left ac (show 0 < d by omega)
    have r := Int.mul_lt_mul_of_pos_right db (show 0 < c by omega)
    have pos := Int.mul_pos (show 0 < a by omega) (show 0 < c by omega)
    have pos' := Int.mul_pos (show 0 < a by omega) (show 0 < d by omega)
    have := Int.mul_le_mul_of_nonneg_left cd (show 0 ≤ a by omega)
    have le := Int.mul_le_mul_of_nonneg_left cd (show 0 ≤ b by omega)
    rcases crossed he hf hp hp2 hn pm pa pc with h₁|h₂
    · have := Int.le_of_dvd (show 0 < b*c-a*d by grind) h₁
      omega
    · have := Int.le_of_dvd (show 0 < b*d-a*c by grind) h₂
      omega
  have ab := half (by omega) ha hab bm he
  have dc := half (by omega) (by omega) cd dm hf
  have bb := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  have dc0 := Int.mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ d by omega)
  have size := Int.mul_le_mul (show 2*b ≤ m by grind) dc (by omega) (by omega)
  rw [Nat.pow_add, Int.natCast_mul] at lt
  have lower := Int.mul_lt_mul_of_pos_left lt (show 0 < 4*c by omega)
  have sq := congrArg (fun x => x*x) hm
  apply Int.lt_of_not_ge
  intro bad
  have pp : (0:Int) < ↑(p^n) := Int.ofNat_lt.mpr (Nat.pow_pos (by omega))
  have := Int.mul_le_mul_of_nonneg_left bad (Int.le_of_lt (Int.mul_pos pp pp))
  grind

private theorem ordered_budget {a b c d m s e h : Nat}
    (hs : Prime s) (hs2 : 2 < s) (he : 0 < e) (sm : m = s^e*h)
    (left : Triple a b m) (right : Triple c d m) (ac : a < c) : 4*c < h^2 := by
  obtain ⟨ha,hab,bm,eq⟩ := left
  obtain ⟨_,cd,dm,eq'⟩ := right
  have x := congrArg Int.ofNat eq
  have y := congrArg Int.ofNat eq'
  have z := congrArg Int.ofNat sm
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at x y z
  have lim := budget (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) x y hs hs2 he z
  apply Int.ofNat_lt.mp
  rw [Nat.pow_two]
  simp only [Int.natCast_mul]
  exact lim

theorem cross_bound {a b c d m s e h : Nat}
    (hs : Prime s) (hs2 : 2 < s) (he : 0 < e) (sm : m = s^e*h)
    (left : Triple a b m) (right : Triple c d m) (ne : ¬(a = c ∧ b = d)) :
    4*max a c < h^2 := by
  rcases Nat.lt_trichotomy a c with lt|eq|gt
  · rw [Nat.max_eq_right (Nat.le_of_lt lt)]
    exact ordered_budget hs hs2 he sm left right lt
  · subst c; exact False.elim (ne ⟨rfl, sameLeft left right⟩)
  · rw [Nat.max_eq_left (Nat.le_of_lt gt)]
    exact ordered_budget hs hs2 he sm right left gt

theorem unique_cross {a b c d m s e h : Nat}
    (hs : Prime s) (hs2 : 2 < s) (he : 0 < e) (sm : m = s^e*h)
    (small : h^2 ≤ 4*max a c)
    (left : Triple a b m) (right : Triple c d m) : a = c ∧ b = d := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge small (cross_bound hs hs2 he sm left right ne)

/-- The three cofactors must jointly pay for the common maximum. -/
theorem collision_cofactors {a b c d m p r n k f g s e h : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (hs : Prime s) (hs2 : 2 < s) (he : 0 < e) (sm : m = s^e*h)
    (left : Triple a b m) (right : Triple c d m) (ne : ¬(a = c ∧ b = d)) :
    m < (Nat.lcm f g)^2*h^4 := by
  have lower : m ≤ 16*(Nat.lcm f g)^2*(max a c)^2 := by
    rcases Nat.lt_trichotomy a c with lt|eq|gt
    · rw [Nat.max_eq_right (Nat.le_of_lt lt)]
      exact (collision_ordered hp hp2 hn hr hr2 hk hm ht left right lt).2.2
    · subst c; exact False.elim (ne ⟨rfl, sameLeft left right⟩)
    · rw [Nat.max_eq_left (Nat.le_of_lt gt)]
      exact (collision_ordered hp hp2 hn hr hr2 hk hm ht right left gt).2.2
  have cap := cross_bound hs hs2 he sm left right ne
  have ha := left.1
  have hab := left.2.1
  have hb := left.2.2.1
  have pos : 0 < (Nat.lcm f g)^2 := by
    by_cases bad : (Nat.lcm f g)^2 = 0
    · rw [bad, Nat.mul_zero, Nat.zero_mul] at lower; omega
    · omega
  have cap2 := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_self_lt_mul_self cap) pos
  grind

theorem unique_cofactors {a b c d m p r n k f g s e h : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (hs : Prime s) (hs2 : 2 < s) (he : 0 < e) (sm : m = s^e*h)
    (large : (Nat.lcm f g)^2*h^4 ≤ m)
    (left : Triple a b m) (right : Triple c d m) : a = c ∧ b = d := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge large
    (collision_cofactors hp hp2 hn hr hr2 hk hm ht hs hs2 he sm left right ne)

end Markov
