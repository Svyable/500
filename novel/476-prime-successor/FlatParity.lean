import FlatVeto

/-! Four sign-pattern fibers exclude the exceptional cross-ratio regime
in prime-successor dimension congruent to two modulo four. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ}
variable {K : Type*} [Field K] [CharP K p]

/-- In characteristic p ≡ 1 (mod 4), any natural fiber of size at most p+1
whose fourfold count is 1 must occupy strictly more than half the index set. -/
theorem quarter_fiber_large (h : 5 ≤ p) (hp4 : p % 4 = 1) (c : ℕ)
    (hc : c ≤ p+1) (hf : (4:K) * (c:K) = 1) : p+1 < 2*c := by
  have castEq : ((4*c : ℕ) : K) = ((1 : ℕ) : K) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hf
  have hm := (CharP.cast_eq_iff_mod_eq K p).mp castEq
  rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at hm
  let q := (4*c)/p
  have eq := Nat.mod_add_div (4*c) p
  rw [hm] at eq
  change 1 + p*q = 4*c at eq
  have hq : q ≤ 4 := by
    by_contra! bad
    have mul := Nat.mul_le_mul_left p (show 5 ≤ q by omega)
    omega
  clear_value q
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases cases with e|e|e|e|e <;> rw [e] at eq <;> omega

variable [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

lemma sign_fiber_count (h : 2 < p) (f g : D → K)
    (sf : ∀ r, f r = 1 ∨ f r = -1) (sg : ∀ r, g r = 1 ∨ g r = -1)
    (hf : ∑ r, f r = 0) (hg : ∑ r, g r = 0)
    (hfg : ∑ r, f r * g r = 0)
    (x y : K) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (4:K) * ((univ.filter fun r => f r = x ∧ g r = y).card : K) = 1 := by
  have ne : (1:K) ≠ -1 := by have := odd_ne K h; grind
  have e (r : D) : (1+x*f r)*(1+y*g r) =
      if f r = x ∧ g r = y then 4 else 0 := by
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      rcases sf r with fx|fx <;> rcases sg r with gy|gy <;>
      simp [hx,hy,fx,gy,ne,Ne.symm ne] <;> ring
  have expand (r : D) : (1+x*f r)*(1+y*g r) =
      1+x*f r+y*g r+(x*y)*(f r*g r) := by ring
  have sz : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  have q : ∑ r, (1+x*f r)*(1+y*g r) = 1 := by
    simp only [expand,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sz,← mul_sum,
      hf,hg,hfg,mul_zero,add_zero,mul_one]
  simp_rw [e] at q
  rw [← sum_filter] at q
  simp only [sum_const,nsmul_eq_mul] at q
  simpa only [mul_comm] using q

/-- No flat sign-ratio transition exists when p≡1 mod 4.
The proof uses two disjoint sign-pattern fibers rather than a real-field
Hadamard theorem, so it applies over every field of characteristic p. -/
theorem flat_sign_impossible_mod4 (h : 5 ≤ p) (hp4 : p % 4 = 1)
    {B Y : Matrix D D K} (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ x y j k : D, ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1) : False := by
  have odd : 2 < p := by omega
  let a : D := none
  let b : D := some 0
  have ab : a ≠ b := by simp [a,b]
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [ab]; omega)
  have ac : a ≠ c := fun e => hc (by simp [e])
  have bc : b ≠ c := fun e => hc (by simp [e])
  let f := fun r : D => ratio B Y a b r a
  let g := fun r : D => ratio B Y a c r a
  have hf : ∑ r, f r = 0 := ratio_zero B Y by' a b a ab
  have hg : ∑ r, g r = 0 := ratio_zero B Y by' a c a ac
  have e (r : D) : f r * g r = ratio B Y b c r a := by
    dsimp [f,g]
    rw [← reverse_ratio B Y flat sign a b r a,ratio_mul _ _ flat]
  have hfg : ∑ r, f r * g r = 0 := by
    simp only [e]
    exact ratio_zero B Y by' b c a bc
  let P := univ.filter fun r => f r = 1 ∧ g r = 1
  let Q := univ.filter fun r => f r = 1 ∧ g r = -1
  have pl : P.card ≤ p+1 := by simpa [sz] using (card_le_card (subset_univ P))
  have ql : Q.card ≤ p+1 := by simpa [sz] using (card_le_card (subset_univ Q))
  have pc : (4:K) * (P.card:K) = 1 :=
    sign_fiber_count odd f g (fun r => sign a b r a) (fun r => sign a c r a)
      hf hg hfg 1 1 (.inl rfl) (.inl rfl)
  have qc : (4:K) * (Q.card:K) = 1 :=
    sign_fiber_count odd f g (fun r => sign a b r a) (fun r => sign a c r a)
      hf hg hfg 1 (-1) (.inl rfl) (.inr rfl)
  have pbig := quarter_fiber_large h hp4 P.card pl pc
  have qbig := quarter_fiber_large h hp4 Q.card ql qc
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro r hr hq
    exact ne (((mem_filter.mp hr).2.2).symm.trans (mem_filter.mp hq).2.2)
  have bound := card_le_card (subset_univ (P ∪ Q))
  rw [card_union_of_disjoint dis,sz] at bound
  omega

/-- In the flat sector the sign exception is removed throughout p≡1 mod 4. -/
theorem flat_mod4_scores (h : 5 ≤ p) (hp4 : p % 4 = 1) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    2*(p+1) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  by_contra! few
  exact flat_sign_impossible_mod4 h hp4 by' flat
    (small_flat_support_rigidity h ab nb by' flat few).2

/- Transport a certified score lower bound to the actual online game. -/
omit [CharP K p] in
lemma veto_from_score_bound (h : 2 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0)
    (ban : Finset (Perm D))
    (small : ban.card < (univ.filter
      (fun r : Perm D => placed (couple a b 1 (B*A⁻¹) r) ≠ 0)).card) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  obtain ⟨r,hr,avoid⟩ := exists_mem_notMem_of_card_lt_card small
  have q := transport _ _ ab _ _ _ ha (mem_filter.mp hr).2
  refine ⟨r,avoid,play (p-1) ?_ ?_⟩
  · simp [ab,ZMod.card]
    omega
  · unfold ready
    convert q using 2
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple,ab]
    by_cases ib : i = b
    · subst i; simp [couple,ab.symm]
    simp [couple,ia,ib]

/-- Flat prime-successor transition: at most 2p−2 entire second permutations
can be vetoed, while all later row choices remain adaptive. -/
theorem no_lookahead_flat_vetoes (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : ban.card ≤ 2*p-2) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := flat_many_scores h ab ne inv flat
  apply veto_from_score_bound (by omega) ab A B ha ban
  omega

/-- In dimensions p+1 ≡2 mod 4, flat transitions tolerate 2p+1 bans. -/
theorem no_lookahead_flat_mod4_vetoes (h : 5 ≤ p) (hp4 : p % 4 = 1)
    {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : ban.card ≤ 2*p+1) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := flat_mod4_scores h hp4 ab ne inv flat
  apply veto_from_score_bound (by omega) ab A B ha ban
  omega

end PrimeRota.Two

#print axioms PrimeRota.Two.quarter_fiber_large
#print axioms PrimeRota.Two.sign_fiber_count
#print axioms PrimeRota.Two.flat_sign_impossible_mod4
#print axioms PrimeRota.Two.flat_mod4_scores
#print axioms PrimeRota.Two.veto_from_score_bound
#print axioms PrimeRota.Two.no_lookahead_flat_vetoes
#print axioms PrimeRota.Two.no_lookahead_flat_mod4_vetoes
