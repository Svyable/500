import Markov

namespace Markov

private theorem half {a b m : Int} (hm : 2 ≤ m) (ha : 1 ≤ a) (hb : a ≤ b) (ht : b ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) : 2*(a*b) ≤ m := by
  have aa := Int.mul_le_mul ha ha (by omega) (by omega)
  have bb := Int.mul_le_mul (show 1 ≤ b by omega) (show 1 ≤ b by omega) (by omega) (by omega)
  have bm := Int.mul_le_mul ht ht (by omega) (by omega)
  have am := Int.mul_le_mul (show a ≤ m by omega) (show a ≤ m by omega) (by omega) (by omega)
  have ab : a*b ≤ m := by
    apply Int.le_of_not_gt
    intro bad
    have := Int.mul_lt_mul_of_pos_left bad (show 0 < m by omega)
    grind
  have sq := Int.mul_le_mul_of_nonneg_left ab (show 0 ≤ a*b by
    exact Int.mul_nonneg (by omega) (by omega))
  have aux := Int.mul_nonneg (show 0 ≤ a*a-1 by grind) (show 0 ≤ b*b-1 by grind)
  apply Int.le_of_not_gt
  intro bad
  have := Int.mul_le_mul_of_nonneg_left (show m+1 ≤ 2*(a*b) by omega) (show 0 ≤ m by omega)
  grind

private theorem factor {p n : Nat} (hp : Prime p) (x y : Int)
    (h : (↑(p^n) : Int) ∣ x*y) (hx : ¬(↑p : Int) ∣ x) : (↑(p^n) : Int) ∣ y := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs] at hx ⊢
  exact cancel hp h hx

private theorem primeFactor {p : Nat} (hp : Prime p) {x y : Int}
    (h : (↑p : Int) ∣ x*y) : (↑p : Int) ∣ x ∨ (↑p : Int) ∣ y := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
  exact splitPrime hp h

private theorem signChoice {p n : Nat} {m x y q u v : Int}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : (↑(p^n) : Int) ∣ q) (hq : q = 3*m-2 ∨ q = 3*m+2)
    (hx : x*x+m*m=q*u) (hy : y*y+m*m=q*v) :
    (↑(p^n) : Int) ∣ x-y ∨ (↑(p^n) : Int) ∣ x+y := by
  have prod : (↑(p^n) : Int) ∣ (x-y)*(x+y) := by
    rw [show (x-y)*(x+y) = q*(u-v) by grind]
    exact Int.dvd_trans hd (Int.dvd_mul_right _ _)
  by_cases hs : (↑p : Int) ∣ x-y
  · left
    apply factor hp (x+y) (x-y) (by rwa [Int.mul_comm])
    intro ht
    have pq : (↑p : Int) ∣ q :=
      Int.dvd_trans (Int.ofNat_dvd.mpr (by simpa using Nat.pow_dvd_pow p (show 1 ≤ n from hn))) hd
    have np : ¬(↑p : Int) ∣ 2 := fun h => by have := Int.le_of_dvd (by decide) h; omega
    have px := (primeFactor hp (show (↑p : Int) ∣ 2*x by
      rw [show 2*x = (x-y)+(x+y) by omega]; exact Int.dvd_add hs ht)).resolve_left np
    have pm := (primeFactor hp (show (↑p : Int) ∣ m*m by
      rw [show m*m = q*u-x*x by omega]
      exact Int.dvd_sub (Int.dvd_trans pq (Int.dvd_mul_right _ _))
        (Int.dvd_trans px (Int.dvd_mul_right _ _)))).elim id id
    have p3 := Int.dvd_trans pm (Int.dvd_mul_left 3 m)
    apply np
    rcases hq with e | e
    · rw [show (2 : Int) = 3*m-q by omega]; exact Int.dvd_sub p3 pq
    · rw [show (2 : Int) = q-3*m by omega]; exact Int.dvd_sub pq p3
  · exact .inr (factor hp _ _ prod hs)

-- Common denominator L. J and K are the two signed shadow numerators.
private theorem squeeze {L J K m W Z t : Int}
    (hl : 1 ≤ L) (hm : 4 ≤ m) (hw : 2 ≤ W) (hz : 1 ≤ Z)
    (prod : 2*(W*Z) ≤ m) (tj : -L < 2*J ∧ J < L)
    (tr : -(2*W-1) ≤ t ∧ t ≤ 2*W-1) (gap : t ≤ -1 ∨ 2 ≤ t)
    (eq : (3*m+2)*(K-J) = 2*L*t - 4*J) :
    Z < L ∧ -L < K-J ∧ K-J < L := by
  have lo := Int.mul_le_mul_of_nonneg_left tr.1 (show 0 ≤ L by omega)
  have hi := Int.mul_le_mul_of_nonneg_left tr.2 (show 0 ≤ L by omega)
  have lw := Int.mul_le_mul_of_nonneg_left hw (show 0 ≤ L by omega)
  have mw := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ W by omega)
  have wm := Int.mul_le_mul_of_nonneg_left (show 2*W ≤ m by grind) (show 0 ≤ L by omega)
  have lm := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ L by omega)
  have nz : K-J ≠ 0 := by
    intro e
    rw [e, Int.mul_zero] at eq
    rcases gap with h|h
    · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ L by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ L by omega)
      grind
  have lim : 3*m+2 < 5*L*W := by
    rcases Int.lt_or_gt_of_ne nz with h|h
    · have := Int.mul_le_mul_of_nonneg_left (show K-J ≤ -1 by omega) (show 0 ≤ 3*m+2 by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ K-J by omega) (show 0 ≤ 3*m+2 by omega)
      grind
  refine ⟨?_, ?_, ?_⟩
  · apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ W by omega)
    grind
  · apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m+2 by omega)
    grind
  · apply Int.lt_of_not_ge
    intro bad
    have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m+2 by omega)
    grind

private theorem normBound {L a b m z Z D B : Int}
    (hl : 1 ≤ L) (ha : 1 ≤ a) (az : a ≤ Z) (hz : Z < L)
    (sz : -Z ≤ z ∧ z ≤ Z) (sd : -L < D ∧ D < L)
    (eq : 2*L*(b+z) = 3*m*B + 2*D)
    (he : a*a+b*b+m*m = 3*m*a*b) :
    m ≤ 8*L*L*L*L := by
  let r := 2*D-2*L*z
  have div : m ∣ (2*L*a)*(2*L*a)+r*r := by
    refine ⟨4*L*L*(3*a*b-m) - 3*B*(2*L*b+r), ?_⟩
    have e : 2*L*b-r = 3*m*B := by unfold r; grind
    have := congrArg (fun t => t*(2*L*b+r)) e
    have := congrArg (fun t => 4*L*L*t) he
    grind
  have apos := Int.mul_pos (show 0 < 2*L by omega) (show 0 < a by omega)
  have rr : 0 ≤ r*r := by
    by_cases h : 0 ≤ r
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -r by omega) (show 0 ≤ -r by omega)
      grind
  have := Int.mul_pos apos apos
  have low := Int.le_of_dvd (by omega) div
  have high : 2*L*a ≤ 2*L*L :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have s := Int.mul_le_mul high high (by omega) (by omega)
  have p := Int.mul_le_mul_of_nonneg_left (show z ≤ L-1 by omega) (show 0 ≤ L by omega)
  have q := Int.mul_le_mul_of_nonneg_left (show 1-L ≤ z by omega) (show 0 ≤ L by omega)
  have r1 : 0 ≤ 2*L*L-r := by unfold r; grind
  have r2 : 0 ≤ 2*L*L+r := by unfold r; grind
  have := Int.mul_nonneg r1 r2
  grind

private theorem combine {a b m L W Z z t : Int}
    (ha : 1 ≤ a) (hm : 4 ≤ m) (hl : 1 ≤ L)
    (he : a*a+b*b+m*m = 3*m*a*b)
    (hw : 2 ≤ W) (az : a ≤ Z) (prod : 2*(W*Z) ≤ m)
    (sz : -Z ≤ z ∧ z ≤ Z)
    (tr : -(2*W-1) ≤ t ∧ t ≤ 2*W-1) (gap : t ≤ -1 ∨ 2 ≤ t)
    (xs : -m ≤ 2*(b+z-t) ∧ b+z-t ≤ m)
    (minus : 3*m-2 ∣ L*(b+z-t)) (plus : 3*m+2 ∣ L*(b+z+t)) :
    m ≤ 8*L*L*L*L := by
  obtain ⟨J,hj⟩ := minus
  obtain ⟨K,hk⟩ := plus
  have tj : -L < 2*J ∧ J < L := by
    have := Int.mul_le_mul_of_nonneg_left xs.1 (show 0 ≤ L by omega)
    have := Int.mul_le_mul_of_nonneg_left xs.2 (show 0 ≤ L by omega)
    have := Int.mul_le_mul_of_nonneg_left hm (show 0 ≤ L by omega)
    constructor
    · apply Int.lt_of_not_ge
      intro bad
      have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m-2 by omega)
      grind
    · apply Int.lt_of_not_ge
      intro bad
      have := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*m-2 by omega)
      grind
  have eq : (3*m+2)*(K-J) = 2*L*t - 4*J := by grind
  obtain ⟨hz,sd⟩ := squeeze hl hm hw (by omega) prod tj tr gap eq
  exact normBound (B := K+J) hl ha az hz sz sd (by grind) he

private theorem paired {a b c d m L : Int}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ m)
    (ac : a < c) (cd : c ≤ d) (hd : d ≤ m)
    (he : a*a+b*b+m*m = 3*m*a*b) (hf : c*c+d*d+m*m = 3*m*c*d)
    (hl : 1 ≤ L)
    (minus : 3*m-2 ∣ L*((b-a)-(d-c)) ∨ 3*m-2 ∣ L*((b-a)+(d-c)))
    (plus : 3*m+2 ∣ L*((b+a)-(d+c)) ∨ 3*m+2 ∣ L*((b+a)+(d+c))) :
    m ≤ 8*L*L*L*L := by
  have ba := half (by omega) ha hab hb he
  have dc := half (by omega) (by omega) cd hd hf
  have bm := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by omega)
  have dm := Int.mul_le_mul_of_nonneg_right (show 2 ≤ c by omega) (show 0 ≤ d by omega)
  have bm' : 2*b ≤ m := by grind
  have dm' : 4*d ≤ m := by grind
  have hm : 4 ≤ m := by omega
  have dc' : 2*(d*c) ≤ m := by rwa [Int.mul_comm d c]
  rcases minus with x|x <;> rcases plus with y|y
  · exact combine (z := -d) (t := a-c) ha hm hl he (by omega) (by omega) dc
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [show b+ -d-(a-c) = b-a-(d-c) by omega])
      (by rwa [show b+ -d+(a-c) = b+a-(d+c) by omega])
  · exact combine (z := c) (t := a+d) ha hm hl he (by omega) (by omega) dc'
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [show b+c-(a+d) = b-a-(d-c) by omega])
      (by rwa [show b+c+(a+d) = b+a+(d+c) by omega])
  · exact combine (z := -c) (t := a-d) ha hm hl he (by omega) (by omega) dc'
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [show b+ -c-(a-d) = b-a+(d-c) by omega])
      (by rwa [show b+ -c+(a-d) = b+a-(d+c) by omega])
  · exact combine (z := d) (t := a+c) ha hm hl he (by omega) (by omega) dc
      (by omega) (by omega) (by omega) (by omega)
      (by rwa [show b+d-(a+c) = b-a+(d-c) by omega])
      (by rwa [show b+d+(a+c) = b+a+(d+c) by omega])

private theorem clear {p n f L : Nat} (mult : f ∣ L) {m x y q u v : Int}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : q = ↑(p^n)*↑f) (hq : q = 3*m-2 ∨ q = 3*m+2)
    (hx : x*x+m*m=q*u) (hy : y*y+m*m=q*v) :
    q ∣ ↑L*(x-y) ∨ q ∣ ↑L*(x+y) := by
  obtain ⟨g,rfl⟩ := mult
  have aux : ∀ z : Int, (↑(p^n) : Int) ∣ z → q ∣ ↑(f*g)*z := by
    rintro z ⟨k,rfl⟩
    exact ⟨↑g*k, by rw [hd, Int.natCast_mul]; grind⟩
  exact (signChoice hp hp2 hn (show (↑(p^n) : Int) ∣ q from ⟨↑f, hd⟩) hq hx hy).imp
    (aux _) (aux _)

private theorem collision {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (h : Triple a b m) (j : Triple c d m) (ac : a < c) :
    m ≤ 8*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g) := by
  obtain ⟨ha,hab,hb,he⟩ := h
  obtain ⟨_,cd,hd,hj⟩ := j
  have pf : 0 < f := by by_cases e : f = 0 <;> first | omega | simp [e] at hm; omega
  have pg : 0 < g := by by_cases e : g = 0 <;> first | omega | simp [e] at ht
  have hl : (1 : Int) ≤ ↑(Nat.lcm f g) := Int.ofNat_le.mpr (Nat.lcm_pos pf pg)
  have e := congrArg Int.ofNat he
  have e' := congrArg Int.ofNat hj
  have em := congrArg Int.ofNat hm
  have ep := congrArg Int.ofNat ht
  simp only [Int.ofNat_eq_natCast, Int.ofNat_sub (show 2 ≤ 3*m by omega),
    Int.natCast_add, Int.natCast_mul] at e e' em ep
  have s := clear (Nat.dvd_lcm_left f g) hp hp2 hn em (Or.inl rfl)
    (x := (b:Int)-a) (y := (d:Int)-c) (u := (a:Int)*b) (v := (c:Int)*d)
    (by grind) (by grind)
  have t := clear (Nat.dvd_lcm_right f g) hr hr2 hk ep (Or.inr rfl)
    (x := (b:Int)+a) (y := (d:Int)+c) (u := (a:Int)*b) (v := (c:Int)*d)
    (by grind) (by grind)
  have bound := paired (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) e e' hl s t
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul]; exact bound

/-- Every distinct pair forces a lower bound on the least common multiple of the cofactors. -/
theorem collision_bound {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (h : Triple a b m) (j : Triple c d m) (ne : ¬(a = c ∧ b = d)) :
    m ≤ 8*(Nat.lcm f g)^4 := by
  have aux : m ≤ 8*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g)*(Nat.lcm f g) := by
    rcases Nat.lt_trichotomy a c with lt|eq|gt
    · exact collision hp hp2 hn hr hr2 hk hm ht h j lt
    · subst c; exact False.elim (ne ⟨rfl, sameLeft h j⟩)
    · exact collision hp hp2 hn hr hr2 hk hm ht j h gt
  grind

theorem unique_coupled {a b c d m p r n k f g : Nat}
    (hp : Prime p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : Prime r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (small : 8*(Nat.lcm f g)^4 < m) (h : Triple a b m) (j : Triple c d m) :
    a = c ∧ b = d := by
  apply Classical.byContradiction
  intro ne
  exact Nat.not_lt_of_ge (collision_bound hp hp2 hn hr hr2 hk hm ht h j ne) small

end Markov
