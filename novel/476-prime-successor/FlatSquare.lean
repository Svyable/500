import Quadratic
import DoubleSlice

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

set_option maxHeartbeats 1800000

theorem marked_packet (he : Even (Fintype.card I)) (size : (Fintype.card I : K) = 1)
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
      obtain ⟨r,hr,keep⟩ := select_marks ab B Y nb by'
        (fun t => if t = i then some l else if t = j then some m else if t = k then some n else none)
        (fun t => if t = i then U else if t = j then V else if t = k then Z else 1)
        (by intro t; split_ifs <;> rfl) bad
      exact hx r hr (keep i l (by simp)) (keep j m (by simp [ij.symm]))
        (keep k n (by simp [ik.symm,jk.symm]))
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

lemma packet_obstruction (h : 5 ≤ p) {a b i j k x y z : D} (ab : a ≠ b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix D D K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (l m n : D) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (hl : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = l → r j ≠ m)
    (hm : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = l → r k ≠ m)
    (hn : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = m → r k ≠ l)
    (q : ratio B Y l m j i = 1) (r : ratio B Y l n j i = -1)
    (s : ratio B Y l m k i = -1) (t : ratio B Y l n k i = 1) :
    (W a b i j k x : K) = 0 := by
  have hp' : 2 < p := by omega
  have ready := marked_packet (even_size hp') (by simp [ZMod.card] : (Fintype.card D : K) = 1)
    ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
  have e := ready l m n lm ln mn (fun r hr e f => (hl r hr e f).elim)
  have f := ready l n m ln lm mn.symm (fun r hr e _ => hm r hr e)
  have g := ready m n l mn lm.symm ln.symm (fun r hr e _ => hn r hr e)
  have v : ratio B Y m n j i = -1 := by
    rw [← ratio_mul B Y flat m l n j i,reverse_ratio B Y flat sign l m,q,r,one_mul]
  have w : ratio B Y m n k i = -1 := by
    rw [← ratio_mul B Y flat m l n k i,reverse_ratio B Y flat sign l m,s,t,mul_one]
  simp only [reverse_ratio B Y flat sign m n,reverse_ratio B Y flat sign l n,
    reverse_ratio B Y flat sign l m,q,r,s,t,v,w] at e f g
  rw [total3 K hp' ab ij ik jk x0 y0 xy]
  exact independent h _ _ _ _ _ e f g

omit hp in
lemma half_count (h : 2 < p) (f : I → K) (sign : ∀ i, f i = 1 ∨ f i = -1)
    (zero : ∑ i, f i = 0) (card : Fintype.card I = p+1) :
    2*(univ.filter (fun i => f i = -1)).card = p+1 := by
  let S := univ.filter (fun i => f i = -1)
  have e (i : I) : f i = if i ∈ S then -1 else 1 := by
    rcases sign i with g|g
    · simp [S,g]
    · simp [S,g]
  have q : (2:K) * (S.card:K) = 1 := by
    have g (i : I) : f i = 1 - (if i ∈ S then 2 else 0) := by
      rw [e]; split <;> ring
    conv_lhs at zero => arg 2; ext i; rw [g]
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_filter,
      show (univ.filter fun i => i ∈ S) = S by ext; simp,card,Nat.cast_add,Nat.cast_one,
      CharP.cast_eq_zero K p] at zero
    grind
  have pos : 1 ≤ 2*S.card := by
    by_contra! t
    rw [show S.card = 0 by omega,Nat.cast_zero,mul_zero] at q
    exact zero_ne_one q
  have d : p ∣ 2*S.card - 1 := by
    rw [← CharP.cast_eq_zero_iff K p,Nat.cast_sub pos,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one,q,sub_self]
  have bound := S.card_le_univ
  obtain ⟨k,hk⟩ := d
  have lim : k < 3 := by
    by_contra! a
    have t := Nat.mul_le_mul_left p a
    omega
  have eq : 2*S.card = p+1 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> omega
  exact eq

/-- If both orientations miss a negative slot, every other positive
slot must occur in the specified orientation. -/
lemma force_positive (h : 5 ≤ p) {a b i j k l m : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (sign : ∀ x y u v, ratio B Y x y u v = 1 ∨ ratio B Y x y u v = -1)
    (lm : l ≠ m) (ij : i ≠ j)
    (q : ratio B Y l m j i = 1) (s : ratio B Y l m k i = -1)
    (hm : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = l → r k ≠ m)
    (hn : ∀ r : Perm D, placed (couple a b 1 B r) ≠ 0 → r i = m → r k ≠ l) :
    ∃ r : Perm D, placed (couple a b 1 B r) ≠ 0 ∧ r i = l ∧ r j = m := by
  by_contra! hl
  have odd : 2 < p := by omega
  have two := odd_ne K odd
  have ne : (1:K) ≠ -1 := by grind
  have ik : i ≠ k := fun e => ne ((unit_ratio _ _ flat l m i).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  have tr : Bᵀ * Yᵀ = 1 := by
    have yb : Y * B = 1 := by
      have inv := nonsing_inv_mul B (isUnit_iff_ne_zero.mpr nb)
      have eq : Y = B⁻¹ := by rw [← one_mul Y,← inv,mul_assoc,by',mul_one]
      rwa [eq]
    rw [← Matrix.transpose_mul,yb,Matrix.transpose_one]
  have ft : Flat Bᵀ Yᵀ := by intro u v; exact flat v u
  have rt (u v e f : D) : ratio Bᵀ Yᵀ u v e f = ratio B Y f e v u := by
    unfold ratio
    simp only [transpose_apply]
    ring
  have st (u v e f : D) : ratio Bᵀ Yᵀ u v e f = 1 ∨ ratio Bᵀ Yᵀ u v e f = -1 := by
    rw [rt]
    exact sign _ _ _ _
  obtain ⟨n,r,t⟩ := occurs Bᵀ Yᵀ ft st tr (by simp [ZMod.card]) i j k l ij ik jk
    (-1) 1 (.inr rfl) (.inl rfl)
  rw [rt] at r t
  have ln : l ≠ n := by
    intro e
    rw [← e,ratio,flat,flat,one_mul] at r
    exact ne r
  have mn : m ≠ n := fun e => ne (q.symm.trans (by rwa [← e] at r))
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h i j k ij ik jk
  have zero := packet_obstruction h ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
    l m n lm ln mn hl hm hn q r s t
  have v := outside K odd a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
  rw [zero,uniform_W odd ab ij,uniform_M odd ab ij,coef] at v
  apply mul_ne_zero (mul_ne_zero two two) (M_ne K odd a b a b ab ab)
  linear_combination v

/-- Two labels together pay for at least n supported permutations at each slot. -/
theorem sign_square (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (sign : ∀ x y u v, ratio B Y x y u v = 1 ∨ ratio B Y x y u v = -1) :
    (p+1)*(p+1) ≤ 2*(univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  let w := fun r : Perm D => placed (couple a b 1 B r)
  let S := univ.filter fun r => w r ≠ 0
  let C := fun i l => S.filter (fun r => r.symm l = i)
  let P := fun i l m => (C i l).image (fun r => r.symm m)
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have odd : 2 < p := by omega
  have mem (i l m j : D) : j ∈ P i l m ↔ ∃ r : Perm D, w r ≠ 0 ∧ r i = l ∧ r j = m := by
    simp only [P,C,S,mem_image,mem_filter,mem_univ,true_and,Equiv.symm_apply_eq]
    constructor
    · rintro ⟨r,⟨hr,e⟩,f⟩
      exact ⟨r,hr,e.symm,f.symm⟩
    · rintro ⟨r,hr,e,f⟩
      exact ⟨r,⟨hr,e.symm⟩,f.symm⟩
  have twice (i l m : D) (lm : l ≠ m) : (P i l m).card * 2 ≤ (C i l).card := by
    have point (j : D) (hj : j ∈ P i l m) :
        2 ≤ ((C i l).filter fun r => r.symm m = j).card := by
      obtain ⟨r,hr,e,f⟩ := (mem i l m j).mp hj
      have ij : i ≠ j := by intro z; exact lm (e.symm.trans (by rwa [z]))
      obtain ⟨u,hu,ur,wu⟩ := Cancellation.exists_second_in_slice w _
        (flat_double_slice odd ab by' flat coef sign i j l m ij)
        (mem_filter.mpr ⟨mem_univ r,e,f⟩) hr
      obtain ⟨g,t⟩ := (mem_filter.mp hu).2
      exact one_lt_card.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wu⟩,
        u.symm_apply_eq.mpr g.symm⟩,u.symm_apply_eq.mpr t.symm⟩,
        r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,
        r.symm_apply_eq.mpr e.symm⟩,r.symm_apply_eq.mpr f.symm⟩,ur⟩
    have hh := sum_le_sum point
    rw [sum_card_fiberwise_eq_card_filter] at hh
    simpa using hh.trans (card_filter_le _ _)
  have pay (i : D) : p+1 ≤ (C i a).card + (C i b).card := by
    let N := univ.filter fun k => ratio B Y a b k i = -1
    have hn : 2*N.card = p+1 := half_count odd _ (fun k => sign a b k i)
      (ratio_zero _ _ by' a b i ab) sz
    have x := twice i a b ab
    have y := twice i b a ab.symm
    by_cases sub : N ⊆ P i a b ∪ P i b a
    · have := (card_le_card sub).trans (card_union_le _ _)
      omega
    obtain ⟨k,hk,miss⟩ := not_subset.mp sub
    rw [mem_union,not_or] at miss
    have neg := (mem_filter.mp hk).2
    rw [mem,mem] at miss
    push Not at miss
    let T := (univ.erase i) \ N
    have ht : p ≤ T.card + N.card := by
      have u := card_le_card (show univ.erase i ⊆ T ∪ N by
        intro j hj
        by_cases e : j ∈ N
        · exact mem_union_right _ e
        exact mem_union_left _ (mem_sdiff.mpr ⟨hj,e⟩))
      rw [card_erase_of_mem (mem_univ _),card_univ,sz] at u
      have vv := card_union_le T N
      omega
    have both (j : D) (hj : j ∈ T) : j ∈ P i a b ∧ j ∈ P i b a := by
      have ij := (mem_erase.mp (mem_sdiff.mp hj).1).1.symm
      have pos := (sign a b j i).resolve_right (fun e =>
        (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
      rw [mem,mem]
      exact ⟨force_positive h ab nb by' flat coef sign ab ij pos neg miss.1 miss.2,
        force_positive h ab nb by' flat coef sign ab.symm ij
          (by rw [reverse_ratio B Y flat sign a b,pos])
          (by rw [reverse_ratio B Y flat sign a b,neg]) miss.2 miss.1⟩
    have u := card_le_card (show T ⊆ P i a b from fun j hj => (both j hj).1)
    have v := card_le_card (show T ⊆ P i b a from fun j hj => (both j hj).2)
    omega
  have hh := sum_le_sum (s := univ) (fun i _ => pay i)
  unfold C at hh
  rw [sum_const,card_univ,sz,Nat.nsmul_eq_mul,sum_add_distrib,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at hh
  simpa [two_mul] using hh

theorem nonsign_square (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (bad : ¬ ∀ x y u v, ratio B Y x y u v = 1 ∨ ratio B Y x y u v = -1) :
    (p+1)*(p+1) ≤ 2*(univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  push Not at bad
  obtain ⟨l,m,i,j,one,neg⟩ := bad
  let S := univ.filter fun r : Perm D => placed (couple a b 1 B r) ≠ 0
  let C := fun x u => S.filter (fun r => r u = x)
  let ok := fun c : K => c = 1 ∨ c = -1
  have mul (u v : K) (hu : ok u) (hv : ok v) : ok (u*v) := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [ok]
  have partner (x : D) : ∃ y, ¬ ok (ratio B Y x y i j) := by
    by_contra! all
    have back : ok (ratio B Y l x i j) := by
      have e := ratio_mul B Y flat x l x i j
      rw [show ratio B Y x x i j = 1 by rw [ratio,flat,flat,one_mul]] at e
      rcases all l with t|t <;> rw [t] at e <;> unfold ok <;> grind
    have z := mul _ _ back (all m)
    rw [ratio_mul B Y flat] at z
    exact z.elim one neg
  have absent (x y u k : D) (miss : k ∉ (C x u).image (fun r => r.symm y)) :
      ok (ratio B Y x y u k) := by
    by_cases xy : x = y
    · subst y; left; rw [ratio,flat,flat,one_mul]
    by_cases uk : u = k
    · subst k; exact .inl (unit_ratio _ _ flat _ _ _)
    have z := blank_two (x := x) (y := y) ab uk nb by' (by
      intro r hr e f
      exact miss (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,e⟩,
        r.symm_apply_eq.mpr f.symm⟩))
    have t := two_slots h ab uk xy by'
    dsimp only at t
    rw [z,coef,flat,flat,flat,flat] at t
    have two := odd_ne K h
    apply ratio_sign B Y flat
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab))
    linear_combination t
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have pay (x : D) : p+1 ≤ (C x i).card + (C x j).card := by
    obtain ⟨y,hy⟩ := partner x
    let U := fun u => (C x u).image (fun r => r.symm y)
    have sub : univ ⊆ U i ∪ U j := by
      intro k _
      by_contra miss
      rw [mem_union,not_or] at miss
      have u := absent x y i k miss.1
      have v := absent x y j k miss.2
      have back : ok (ratio B Y x y k j) := by
        have eq : ratio B Y x y j k * ratio B Y x y k j = 1 := by
          rw [show ratio B Y x y k j = ratio B Y y x j k by unfold ratio; ring,
            ratio_mul B Y flat,ratio,flat,flat,one_mul]
        rcases v with e|e <;> rw [e] at eq <;> unfold ok <;> grind
      have eq : ratio B Y x y i k * ratio B Y x y k j = ratio B Y x y i j := by
        calc
          _ = (B x k * Y k x) * (B y k * Y k y) * ratio B Y x y i j := by unfold ratio; ring
          _ = _ := by rw [flat,flat,one_mul,one_mul]
      exact hy (eq ▸ mul _ _ u back)
    have hh := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ,sz] at hh
    exact hh.trans (Nat.add_le_add card_image_le card_image_le)
  have hh := sum_le_sum (s := univ) (fun x _ => pay x)
  unfold C at hh
  rw [sum_const,card_univ,sz,Nat.nsmul_eq_mul,sum_add_distrib,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at hh
  simpa [two_mul] using hh

theorem flat_quadratic_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y) :
    p*(p+1) ≤ 2*(univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  have odd : 2 < p := by omega
  by_cases coef : (W a b a b b a : K) = -2 * (M a b a b : K)
  · refine (Nat.mul_le_mul_right (p+1) (Nat.le_succ p)).trans ?_
    by_cases sign : ∀ x y u v, ratio B Y x y u v = 1 ∨ ratio B Y x y u v = -1
    · exact sign_square h ab nb by' flat coef sign
    exact nonsign_square odd ab nb by' flat coef sign
  exact balanced_pair_scores odd ab nb by' (fun x => by rw [flat,flat,one_add_one_eq_two]) coef

theorem flat_quadratic_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (flat : Flat (B*A⁻¹) (B*A⁻¹)⁻¹)
    (ban : Finset (Perm D)) (small : 2*ban.card < p*(p+1)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  by_cases lo : p = 3
  · exact four_veto lo ab A B ha hb ban (by
      have hv : p*(p+1) = 12 := by rw [lo]
      omega)
  have odd := hp.out.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := flat_quadratic_scores (by omega) ab ne inv flat
  apply veto_from_score_bound (by omega) ab A B ha ban
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.force_positive
#print axioms PrimeRota.Two.sign_square
#print axioms PrimeRota.Two.nonsign_square
#print axioms PrimeRota.Two.flat_quadratic_scores
#print axioms PrimeRota.Two.flat_quadratic_veto
