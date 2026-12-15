/-! Earlier factor-48 signed bound retained beside the stronger result in Cubic. -/
import Quadratic

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

theorem packet_of_missing_triple (he : Even (Fintype.card I)) (size : (Fintype.card I : K) = 1)
    {a b i j k x y z : I} (ab : a ≠ b) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix I I K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (l m n : I) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (hx : ∀ r : Perm I, placed (couple a b 1 B r) ≠ 0 → r i = l → r j = m → r k ≠ n) :
    let H := mass3 a b i j k
    packet (table (H x y z) (H k x y) (H k x i) (H k x j) (H j k i))
      (code (ratio B Y l m j i) (ratio B Y l n j i) (ratio B Y m n j i)
        (ratio B Y l m k i) (ratio B Y l n k i) (ratio B Y m n k i)) = 0 := by
  let U := proj B Y l
  let V := proj B Y m
  let Z := proj B Y n
  let v := color B Y l m n i
  let H := mass3 a b i j k
  let w := table (H x y z) (H k x y) (H k x i) (H k x j) (H j k i)
  have nz : placed (net a b i j k U V Z) = 0 :=
    by
      by_contra bad
      obtain ⟨r,h,u⟩ := select_marks ab B Y nb by'
        (fun d => if d=i then some l else if d=j then some m else if d=k then some n else none)
        (fun d => if d=i then proj B Y l else if d=j then proj B Y m else
          if d=k then proj B Y n else 1)
        (by intro d; split_ifs <;> rfl) bad
      exact hx r h (u i l (by simp)) (u j m (by simp [ij.symm]))
        (u k n (by simp [ik.symm,jk.symm]))
  rw [split3 _ _ _ _ _ ab ij ik jk] at nz
  have eq (r s t : I) :
      (mass3 a b i j k r s t : K) * volume U V Z r s t =
      (w (tag i j k r) (tag i j k s) (tag i j k t) : K) * phi (v r) (v s) (v t) := by
    have q : volume U V Z r s t = phi (v r) (v s) (v t) :=
      vol_color B Y flat sign l m n i r s t
    rw [← q]
    by_cases d : r=s ∨ r=t ∨ s=t
    · rw [vol_dup _ _ _ _ _ _ d,mul_zero,mul_zero]
    have cl := classify he ab ij ik jk x0 y0 z0 xy xz yz r s t (by grind) (by grind) (by grind)
    rw [cl]
  simp only [eq] at nz
  rw [collect] at nz
  dsimp only
  rw [← compress B Y flat by' size l m n i j k lm ln mn ij ik jk]
  exact nz

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable [CharP K p]

lemma missing_orders (h : 5 ≤ p) {a b i j k x y z : D} (ab : a ≠ b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix D D K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (l m n : D) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (h0 : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = l → r j = m → r k ≠ n)
    (h1 : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = l → r j = n → r k ≠ m)
    (h2 : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = m → r j = n → r k ≠ l)
    (q : ratio B Y l m j i = 1) (r : ratio B Y l n j i = -1)
    (s : ratio B Y l m k i = -1) (t : ratio B Y l n k i = 1) :
    (W a b i j k x : K) = 0 := by
  have hp' : 2 < p := by omega
  have ready := packet_of_missing_triple (even_size hp') (by simp [ZMod.card] : (Fintype.card D : K) = 1)
    ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
  have e := ready l m n lm ln mn h0
  have f := ready l n m ln lm mn.symm h1
  have g := ready m n l mn lm.symm ln.symm h2
  have v : ratio B Y m n j i = -1 := by
    rw [← ratio_mul B Y flat m l n j i,reverse_ratio B Y flat sign l m,q,r,one_mul]
  have w : ratio B Y m n k i = -1 := by
    rw [← ratio_mul B Y flat m l n k i,reverse_ratio B Y flat sign l m,s,t,mul_one]
  simp only [reverse_ratio B Y flat sign m n,reverse_ratio B Y flat sign l n,
    reverse_ratio B Y flat sign l m,q,r,s,t,v,w] at e f g
  rw [total3 K hp' ab ij ik jk x0 y0 xy]
  exact independent h _ _ _ _ _ e f g


omit hp in
lemma quarter_lower (c : ℕ) (hc : (4:K) * (c:K) = 1) : p+1 ≤ 4*c := by
  have ce : ((4*c : ℕ) : K) = ((1 : ℕ) : K) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hc
  have hm := (CharP.cast_eq_iff_mod_eq K p).mp ce
  by_contra! bad
  have pos : c ≠ 0 := by intro e; simp [e] at hc
  rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at hm
  rcases lt_or_eq_of_le (show 4*c ≤ p by omega) with lt|eq
  · rw [Nat.mod_eq_of_lt lt] at hm
    omega
  · rw [eq,Nat.mod_self] at hm
    omega

set_option maxHeartbeats 2400000

theorem cubic_sign_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K)) :
    (p+1)^3 ≤ 48*(univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let C := fun x i => S.filter (fun r => r.symm x = i)
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [ab]; omega)
  have ac : a ≠ c := fun e => hc (by simp [e])
  have bc : b ≠ c := fun e => hc (by simp [e])
  have odd : 2 < p := by omega
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  have each (i : D) : (p+1)*(p+1) ≤ 16*((C a i).card + (C a i).card + (C b i).card) := by
    let f := fun r : D => ratio B Y a b r i
    let g := fun r : D => ratio B Y a c r i
    have hf : ∑ r, f r = 0 := ratio_zero B Y by' a b i ab
    have hg : ∑ r, g r = 0 := ratio_zero B Y by' a c i ac
    have e (r : D) : f r * g r = ratio B Y b c r i := by
      dsimp [f,g]
      rw [← reverse_ratio B Y flat sign a b r i,ratio_mul _ _ flat]
    have hfg : ∑ r, f r * g r = 0 := by
      simp only [e]
      exact ratio_zero B Y by' b c i bc
    let P := univ.filter fun r => f r = 1 ∧ g r = -1
    let Q := univ.filter fun r => f r = -1 ∧ g r = 1
    have count := sign_fiber_count odd f g (fun r => sign a b r i) (fun r => sign a c r i)
      hf hg hfg
    have pl : p+1 ≤ 4*P.card := quarter_lower _ (count 1 (-1) (.inl rfl) (.inr rfl))
    have ql : p+1 ≤ 4*Q.card := quarter_lower _ (count (-1) 1 (.inr rfl) (.inl rfl))
    let L := fun x y z : D => (C x i).image (fun r => (r.symm y,r.symm z))
    have sub : P ×ˢ Q ⊆ L a b c ∪ L a c b ∪ L b c a := by
      rintro ⟨j,k⟩ hjk
      obtain ⟨hj,hk⟩ := mem_product.mp hjk
      obtain ⟨q,r⟩ := (mem_filter.mp hj).2
      obtain ⟨s,t⟩ := (mem_filter.mp hk).2
      dsimp only [f,g] at q r s t
      have ij : i ≠ j := fun d => ne ((unit_ratio _ _ flat a c i).symm.trans (by rwa [← d] at r))
      have ik : i ≠ k := fun d => ne ((unit_ratio _ _ flat a b i).symm.trans (by rwa [← d] at s))
      have jk : j ≠ k := fun d => ne (q.symm.trans (by rwa [← d] at s))
      obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h i j k ij ik jk
      by_contra bad
      simp only [mem_union,not_or] at bad
      have miss (u v w : D) (no : (j,k) ∉ L u v w) (d : Perm D)
          (hd : placed (couple a b 1 B d) ≠ 0) (hu : d i = u) (hv : d j = v) (hw : d k = w) :
          False := no (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,
            d.symm_apply_eq.mpr hu.symm⟩,Prod.ext (d.symm_apply_eq.mpr hv.symm)
              (d.symm_apply_eq.mpr hw.symm)⟩)
      have zero := missing_orders h ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
        a b c ab ac bc (miss _ _ _ bad.1.1) (miss _ _ _ bad.1.2) (miss _ _ _ bad.2) q r s t
      have v := outside K odd a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
      rw [zero,uniform_W odd ab ij,uniform_M odd ab ij,coef] at v
      have two := odd_ne K odd
      apply mul_ne_zero (mul_ne_zero two two) (M_ne K odd a b a b ab ab)
      linear_combination v
    have le := (card_le_card sub).trans (card_union_le _ _)
    rw [card_product] at le
    have lc (x y z : D) : (L x y z).card ≤ (C x i).card := card_image_le
    have u := card_union_le (L a b c) (L a c b)
    have v := Nat.mul_le_mul pl ql
    rw [show 4*P.card*(4*Q.card) = 16*(P.card*Q.card) by ring] at v
    have l1 := lc a b c
    have l2 := lc a c b
    have l3 := lc b c a
    omega
  have tot (x : D) : ∑ i, (C x i).card = S.card := by
    unfold C
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have z := sum_le_sum (s := univ) (fun i _ => each i)
  rw [sum_const,sz,smul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib,tot,tot] at z
  change (p+1)^3 ≤ 48*S.card
  convert z using 1 <;> ring


theorem cubic_sign_veto (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    {Y : Matrix D D K} (inv : B*A⁻¹ * Y = 1) (flat : Flat (B*A⁻¹) Y)
    (sign : ∀ u v r l, ratio (B*A⁻¹) Y u v r l = 1 ∨ ratio (B*A⁻¹) Y u v r l = -1)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (ban : Finset (Perm D)) (small : 48*ban.card < (p+1)^3) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have count := cubic_sign_scores h ab ne inv flat sign coef
  apply veto_from_score_bound (by omega) ab A B ha ban
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.cubic_sign_veto
#print axioms PrimeRota.Two.cubic_sign_scores
