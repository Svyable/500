import SparseMarks

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)

variable {K : Type*} [Field K] [CharP K p]
lemma forced_local (h : 5 ≤ p) {a b i j k x y z : D} (ab : a ≠ b)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x0 : out i j k x) (y0 : out i j k y) (z0 : out i j k z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (B Y : Matrix D D K) (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (sign : ∀ u v r l, ratio B Y u v r l = 1 ∨ ratio B Y u v r l = -1)
    (l m n : D) (el : Absent a b B l i) (em : Absent a b B m i) (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (q : ratio B Y l m j i = 1) (r : ratio B Y l n j i = -1)
    (s : ratio B Y l m k i = -1) (t : ratio B Y l n k i = 1) :
    (W a b i j k x : K) = 0 := by
  have hp' : 2 < p := by omega
  have ready := packet_absent (even_size hp') (by simp [ZMod.card] : (Fintype.card D : K) = 1)
    ab ij ik jk x0 y0 z0 xy xz yz B Y nb by' flat sign
  have e := ready l m n el lm ln mn
  have f := ready l n m el ln lm mn.symm
  have g := ready m n l em mn lm.symm ln.symm
  have v : ratio B Y m n j i = -1 := by
    rw [← ratio_mul B Y flat m l n j i,reverse_ratio B Y flat sign l m,q,r,one_mul]
  have w : ratio B Y m n k i = -1 := by
    rw [← ratio_mul B Y flat m l n k i,reverse_ratio B Y flat sign l m,s,t,mul_one]
  simp only [reverse_ratio B Y flat sign m n,reverse_ratio B Y flat sign l n,
    reverse_ratio B Y flat sign l m,q,r,s,t,v,w] at e f g
  rw [total3 K hp' ab ij ik jk x0 y0 xy]
  exact independent h _ _ _ _ _ e f g


/-- Either one slot admits all but at most one label, or one label
can go into all but at most two slots. -/
theorem sparse_impossible (h : 5 ≤ p) (a b : D) (ab : a ≠ b)
    (B : Matrix D D K) (nb : B.det ≠ 0)
    (two : ∀ i, ∃ x z, x ≠ z ∧ Absent a b B x i ∧ Absent a b B z i)
    (three : ∀ x i, ∃ j k, j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ Absent a b B x j ∧ Absent a b B x k) :
    False := by
  have odd : 2 < p := by omega
  have inv := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  have flat := sparse_flat odd ab nb inv two three
  have sign := sparse_sign odd ab nb inv flat (fun u => by
    obtain ⟨v,w,_,_,wv,hv,hw⟩ := three u a
    exact ⟨w,v,wv,hw,hv⟩)
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  obtain ⟨l,m,lm,el,em⟩ := two a
  obtain ⟨n,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,m} : Finset D).card < (univ : Finset D).card by simp [lm,ZMod.card]; omega)
  simp at hn
  have ln : l ≠ n := hn.1.symm
  have mn : m ≠ n := hn.2.symm
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  obtain ⟨j,q,r⟩ := occurs B B⁻¹ flat sign inv size l m n a lm ln mn 1 (-1)
    (.inl rfl) (.inr rfl)
  obtain ⟨k,s,t⟩ := occurs B B⁻¹ flat sign inv size l m n a lm ln mn (-1) 1
    (.inr rfl) (.inl rfl)
  have aj : a ≠ j := fun e => ne ((unit_ratio _ _ flat l n a).symm.trans (by rwa [← e] at r))
  have ak : a ≠ k := fun e => ne ((unit_ratio _ _ flat l m a).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h a j k aj ak jk
  have zero := forced_local h ab aj ak jk x0 y0 z0 xy xz yz B B⁻¹ nb inv flat sign
    l m n el em lm ln mn q r s t
  obtain ⟨v,_,va,_,_,ev,_⟩ := three l a
  have sw := count_swap odd ab nb inv flat lm aj va.symm el ev
  have out' := outside K odd a b a j k x ab aj ak.symm jk.symm x0.1 x0.2.1 x0.2.2
  rw [zero,sw] at out'
  have nz := mul_ne_zero (odd_ne K odd) (mul_ne_zero (odd_ne K odd) (M_ne K odd a b a j ab aj))
  apply nz
  grind

lemma spare (S : Finset D) (hs : S.card < p) : ∃ x z, x ≠ z ∧ x ∉ S ∧ z ∉ S := by
  have size : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset D).card by omega)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x S).card < (univ : Finset D).card by rw [card_insert_of_notMem hx]; omega)
  simp at hz
  exact ⟨x,z,hz.1.symm,hx,hz.2⟩

theorem linear_veto (h : 2 < p) (a b : D) (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < p-1) :
    ∃ r, r ∉ ban ∧ placed (couple a b A B r) ≠ 0 := by
  by_cases big : 5 ≤ p
  · have ne : (B * A⁻¹).det ≠ 0 := by
      rw [det_mul]
      refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
      rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
      exact one_ne_zero
    by_contra! fail
    have miss (x i : D) (u : ∀ r ∈ ban, r i ≠ x) : Absent a b (B * A⁻¹) x i := by
      intro r er
      by_contra good
      exact transport _ _ ab _ _ _ ha good (fail r (fun hr => u r hr er))
    apply sparse_impossible big a b ab _ ne
    · intro i
      obtain ⟨x,z,xz,hx,hz⟩ := spare (ban.image (fun r => r i))
        (lt_of_le_of_lt card_image_le (by omega))
      exact ⟨x,z,xz,miss x i (fun r hr er => hx (mem_image.mpr ⟨r,hr,er⟩)),
        miss z i (fun r hr er => hz (mem_image.mpr ⟨r,hr,er⟩))⟩
    · intro x i
      let S := ban.image (fun r => r.symm x)
      have hs : S.card ≤ ban.card := card_image_le
      have hi := card_insert_le i S
      obtain ⟨j,k,jk,hj,hk⟩ := spare (insert i S) (by omega)
      simp only [mem_insert,not_or] at hj hk
      have f (l : D) (hl : l ∉ S) : Absent a b (B * A⁻¹) x l :=
        miss x l (fun r hr er => hl (mem_image.mpr ⟨r,hr,by simp [← er]⟩))
      exact ⟨j,k,hj.1,hk.1,jk.symm,f j hj.2,f k hk.2⟩
  · have ne : p ≠ 4 := by
      intro z
      have q := hp.out
      rw [z] at q
      exact (by decide : ¬ Nat.Prime 4) q
    by_cases empty : ban = ∅
    · obtain ⟨r,_,hr⟩ := choose_second_avoiding h a b ab A B ha hb 1
      exact ⟨r,by simp [empty],hr⟩
    have one : ban.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp one
    simpa using choose_second_avoiding h a b ab A B ha hb s
theorem no_lookahead_linear_veto {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [CharP K p] (h : 2 < p) :
    ∀ (a : Option (ZMod p)) (A : Matrix (Option (ZMod p)) (Option (ZMod p)) K),
      A.det ≠ 0 →
      ∀ b : Option (ZMod p), b ≠ a →
      ∀ B : Matrix (Option (ZMod p)) (Option (ZMod p)) K, B.det ≠ 0 →
      ∀ ban : Finset (Perm (Option (ZMod p))), ban.card < p-1 → ∃ r : Perm (Option (ZMod p)),
        r ∉ ban ∧ Wins (p - 1) {a, b}
          (Function.update (Function.update (fun _ => 1) a A) b B)
          (Function.update (fun _ => 1) b r) := by
  intro a A ha b ba B hb ban small
  obtain ⟨r, hr, q⟩ := linear_veto h a b ba.symm A B ha hb ban small
  refine ⟨r, hr, play (p - 1) ?_ ?_⟩
  · simp [ba.symm, ZMod.card]
    omega
  · unfold ready
    convert q using 2
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple, ba.symm]
    by_cases ib : i = b
    · subst i; simp [couple, ba]
    simp [couple, ia, ib]


/-- After the first two bases are revealed at distinct row indices, at
least p−1 different replies retain an adaptive winning strategy. -/
theorem safe_second_card (h : 2 < p) (a b : D) (ba : b ≠ a)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    p - 1 ≤ (univ.filter (fun r : Perm D => Wins (p - 1) {a, b}
      (Function.update (Function.update (fun _ => 1) a A) b B)
      (Function.update (fun _ => 1) b r))).card := by
  by_contra! few
  obtain ⟨r,notin,win⟩ := no_lookahead_linear_veto K h a A ha b ba B hb _ few
  exact notin (mem_filter.mpr ⟨mem_univ _,win⟩)

end PrimeRota.Two
#print axioms PrimeRota.Two.sparse_impossible
#print axioms PrimeRota.Two.no_lookahead_linear_veto
#print axioms PrimeRota.Two.safe_second_card
