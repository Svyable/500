module

public import Fresh

@[expose] public section

/-! Adversarial extension and packing of whole matchings at a chosen root. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {B Q L R : Finset (W n)} {x : W n}

def Flex (B Q : Finset (W n)) : Prop :=
  (∀ q ∈ Q, (1219/1000:ℚ)^n ≤ (endpoints B Q q).card) ∧
  ∀ x ∈ B, ∀ L ⊆ B.erase x, (L.card:ℚ) ≤ (10009/10000:ℚ)^n →
    ∀ R : Finset (W n), (R.card:ℚ) ≤ (10107/10000:ℚ)^n →
    6 * (1404/1000:ℚ)^n ≤ (options B Q L R x).card

def Mobile (n : ℕ) (B : Finset (W n)) : Prop := Rich n B ∧ ∃ Q, Flex B Q

theorem mobile (hc : Trifferent B) (rich : Rich n B) (big : 1000000*rho^n ≤ density B) :
    Mobile n B := by
  refine ⟨rich,?_⟩
  obtain ⟨reg,Q,deg,sz⟩ := rich
  exact ⟨Q,sz,fun x mx _ sub ls _ rs => many_options hc reg.1 mx sub ls rs (deg x mx).2 big⟩

/-- An unused mask has no middle edge in common with ANY listed mask.
There is no assumption that the listed masks are themselves in Q. -/
theorem Unused.disjoint {q : W n} (free : Unused R q) {r : W n} (mr : r ∈ R)
    {u v : W n} (m : Middle n (agreements u v).card) (e : q ∈ partners u v) :
    r ∉ partners u v := MaskTail.incompatible (free r mr) m e

theorem extension (flex : Flex B Q) (far : ProofAtlas500.Trifference.far n B)
    (mx : x ∈ B) (sub : L ⊆ B.erase x) (ls : (L.card:ℚ) ≤ (10009/10000:ℚ)^n)
    (rs : (R.card:ℚ) ≤ (10107/10000:ℚ)^n) :
    ∃ Y ⊆ neighbors B Q x, 6 * (1404/1000:ℚ)^n ≤ Y.card ∧
      ∀ y ∈ Y, (∀ u ∈ L, 100 * (agreements u y).card < 49*n) ∧
        ∀ I ⊆ agreements x y, 12000 * (I.card + 1) ≤ n → ∀ z : W n,
          ∃ q ∈ Q, q ∈ partners x y ∧ Agree I q z ∧ Unused R q ∧
            (1219/1000:ℚ)^n ≤ (endpoints B Q q).card := by
  refine ⟨options B Q L R x,filter_subset _ _,flex.2 x mx L sub ls R rs,?_⟩
  intro y my
  obtain ⟨hy,away,low⟩ := mem_filter.mp my
  have live := (mem_filter.mp hy).2
  constructor
  · intro u mu
    obtain ⟨ne,hu⟩ := mem_erase.mp (sub mu)
    exact Rival.escape (far x mx u hu ne.symm) live.middle (away u mu)
  intro I hi k z
  obtain ⟨q,mq,p,ag,free⟩ := unused_pin live low hi k z
  exact ⟨q,mq,p,ag,free,flex.1 q mq⟩

/-- No short list of reference masks covers the choices even at a single
specified vertex. The length assumption allows an empty prescription. -/
theorem rotate (flex : Flex B Q) (hn : 12000 ≤ n) (mx : x ∈ B)
    (rs : (R.card:ℚ) ≤ (10107/10000:ℚ)^n) :
    ∃ q ∈ Q, x ∈ endpoints B Q q ∧ Unused R q := by
  have sz := flex.2 x mx ∅ (empty_subset _) (by
    simpa using (pow_nonneg (by norm_num : (0:ℚ) ≤ 10009/10000) n)) R rs
  have pos : 0 < (options B Q ∅ R x).card := by
    exact_mod_cast (mul_pos (by norm_num : (0:ℚ) < 6)
      (pow_pos (by norm_num : (0:ℚ) < 1404/1000) n)).trans_le sz
  obtain ⟨y,my⟩ := card_pos.mp pos
  obtain ⟨hy,_,low⟩ := mem_filter.mp my
  obtain ⟨mb,live⟩ := mem_filter.mp hy
  obtain ⟨q,mq,p,_,free⟩ := unused_pin live low (empty_subset _) (by simpa using hn) x
  exact ⟨q,mq,mem_filter.mpr ⟨mx,y,mb,live,p⟩,free⟩

def Fan (B Q : Finset (W n)) (x : W n) (R : Finset (W n)) : Prop :=
  (∀ q ∈ R, q ∈ Q ∧ x ∈ endpoints B Q q ∧ (1219/1000:ℚ)^n ≤ (endpoints B Q q).card) ∧
  ∀ r ∈ R, ∀ q ∈ R, r ≠ q → 100*(agreements r q).card < 49*n

theorem fan (flex : Flex B Q) (hn : 12000 ≤ n) (mx : x ∈ B) :
    ∃ R, Fan B Q x R ∧ (10107/10000:ℚ)^n < R.card := by
  let pool := Q.powerset.filter (Fan B Q x)
  have zero : ∅ ∈ pool := by simp [pool,Fan]
  obtain ⟨R,mR,top⟩ := exists_max_image pool card ⟨∅,zero⟩
  obtain ⟨s,a,b⟩ := mem_filter.mp mR
  refine ⟨R,⟨a,b⟩,?_⟩
  by_contra! small
  obtain ⟨q,mq,xe,free⟩ := rotate flex hn mx small
  have fresh : q ∉ R := by
    intro old
    have h := free q old
    simp [MaskTail.Crowded,agreements] at h
    omega
  have step : insert q R ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset mq (mem_powerset.mp s)),?_,?_⟩
    · intro r mr
      rcases mem_insert.mp mr with rfl|m
      · exact ⟨mq,xe,flex.1 _ mq⟩
      exact a r m
    intro u mu v mv ne
    rcases mem_insert.mp mu with rfl|m <;> rcases mem_insert.mp mv with rfl|t
    · contradiction
    · rw [show agreements u v = agreements v u by ext; simp [agreements,eq_comm]]
      exact lt_of_not_ge (free v t)
    · exact lt_of_not_ge (free u m)
    · exact b u m v t ne
  have bad := top _ step
  rw [card_insert_of_notMem fresh] at bad
  omega

theorem Fan.no_repeat {r q u v : W n} (f : Fan B Q x R) (mr : r ∈ R)
    (mq : q ∈ R) (ne : r ≠ q) (md : Middle n (agreements u v).card)
    (e : q ∈ partners u v) : r ∉ partners u v :=
  MaskTail.incompatible (not_le.mpr (f.2 r mr q mq ne)) md e

/-- The same witness set of masks works for all words and all 81
patterns of every ordered four-coordinate projection. -/
theorem pattern_fans (m : Mobile n B) (hn : 12000 ≤ n) :
    ∃ Q, Flex B Q ∧ ∀ f : Fin 4 → Fin n, Function.Injective f → ∀ z : W 4,
      B.card ≤ 82 * (B.filter fun x => x ∘ f = z ∧
        ∃ R, Fan B Q x R ∧ (10107/10000:ℚ)^n < R.card).card := by
  obtain ⟨reg,Q,flex⟩ := m
  refine ⟨Q,flex,fun f inj z => (reg.1.2.1 f inj z).1.trans ?_⟩
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨mx,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mx,e,fan flex hn mx⟩

open ProofAtlas500.Trifference (BeatsElias Bound free)

/-- The avoidance and packing conditions cost no exponential base in
the range of the prior localization theorem. -/
theorem mobile_iff {a b : ℕ} (hb : 0 < b) (ab : 299997*b ≤ 200000*a) :
    Bound free a b ↔ Bound Mobile a b := by
  rw [rich_iff hb ab]
  constructor
  · rintro ⟨c,N,h⟩
    exact ⟨c,N,fun n hn C hc m => h n hn C hc m.1⟩
  rintro ⟨c,N,h⟩
  refine ⟨1000000+c,N,?_⟩
  intro n hn C hc rich
  by_cases big : 1000000*rho^n ≤ density C
  · exact (h n hn C hc (mobile hc rich big)).trans (Nat.mul_le_mul_right _ (by omega))
  have t := mul_le_mul_of_nonneg_right (le_of_not_ge big)
    (pow_nonneg (by norm_num : (0:ℚ) ≤ 300000) n)
  unfold density at t
  rw [mul_assoc,mul_assoc (1000000:ℚ),← mul_pow,← mul_pow,
    show (2/3:ℚ)*300000 = 200000 by norm_num,
    show rho*300000 = 299997 by unfold rho; norm_num] at t
  have low : C.card * 200000^n ≤ 1000000 * 299997^n := by exact_mod_cast t
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 200000) (n := n))
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right (b^n) low).trans
  rw [mul_assoc,← mul_pow,mul_assoc (1000000+c),← mul_pow,mul_comm a 200000]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ab _)

theorem mobile_strict : BeatsElias free ↔ BeatsElias Mobile := by
  constructor
  · rintro ⟨a,b,hb,hs,c,N,h⟩
    exact ⟨a,b,hb,hs,c,N,fun n hn C hc _ => h n hn C hc trivial⟩
  rintro ⟨a,b,hb,hs,bd⟩
  by_cases e : 299997*b ≤ 200000*a
  · exact ⟨a,b,hb,hs,(mobile_iff hb e).mpr bd⟩
  refine ⟨299997,200000,by decide,by decide,(mobile_iff (by decide) (by decide)).mpr ?_⟩
  obtain ⟨c,N,h⟩ := bd
  refine ⟨c,N,fun n hn C hc hh => ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb (n := n))
  rw [mul_right_comm,mul_assoc c,← mul_pow]
  apply (Nat.mul_le_mul_right _ (h n hn C hc hh)).trans
  rw [mul_assoc,← mul_pow,mul_comm a 200000]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Contact399
