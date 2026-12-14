import PatchCount

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
local notation "D" => Option (ZMod p)
set_option maxHeartbeats 3000000

/-- All tests here use just the transition and its inverse. -/
def SignBreak (B Y : Matrix D D K) (T : Finset D) : Prop :=
  ∃ (L R : D → K) (l m n c : D) (d : K),
    (∀ u, L u * R u = 1) ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ c ∉ T ∧ d ≠ 0 ∧ d ≠ 1 ∧
    (∀ r ∈ ({l,m,n} : Finset D), ∀ t ∈ T, localRow B Y L R l m n r t = (d,d,d)) ∧
    localRow B Y L R l m n l c = (d,-d,d) ∧
    localRow B Y L R l m n m c = (-d,d,-d) ∧
    localRow B Y L R l m n n c = (d,-d,d)

theorem sign_break_scores (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (T : Finset D) (big : 3 ≤ T.card) (test : SignBreak B Y T) :
    T.card * T.card - T.card ≤
      (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  obtain ⟨L,R,l,m,n,c,d,lr,lm,ln,mn,ct,d0,d1,rep,fl,fm,fn⟩ := test
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  change T.card * T.card - T.card ≤ S.card
  by_contra! few
  have small : (S.image (fun r => (r.symm l,r.symm m))).card < T.offDiag.card := by
    rw [offDiag_card]
    exact lt_of_le_of_lt card_image_le few
  obtain ⟨⟨i,j⟩,hij,miss⟩ := exists_mem_notMem_of_card_lt_card small
  obtain ⟨it,jt,ij⟩ := mem_offDiag.mp hij
  have ic : i ≠ c := fun e => ct (e ▸ it)
  have jc : j ≠ c := fun e => ct (e ▸ jt)
  have zero := blank_two (x := l) (y := m) ab ij nb by' (by
    intro r hr ri rj
    apply miss
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,
      Prod.ext (r.symm_apply_eq.mpr ri.symm) (r.symm_apply_eq.mpr rj.symm)⟩)
  have diagD (x : D) (hx : x = l ∨ x = m) (t : D) (ht : t ∈ T) :
      B x t * Y t x = d := by
    have aux : L x * (B x t * Y t x) * R x = d := by
      rcases hx with hx | hx
      · subst x; exact congrArg Prod.fst (rep l (by simp) t ht)
      subst x
      exact congrArg (fun z : K × K × K => z.2.1) (rep m (by simp) t ht)
    rw [show L x * (B x t * Y t x) * R x = L x * R x * (B x t * Y t x) by ring,
      lr,one_mul] at aux
    exact aux
  have minor (r s : D) (hr : r ∈ T) (hs : s ∈ T) : g B Y l m r s = 0 := by
    have e : L l * (B l r * Y r m) * R m = d :=
      congrArg (fun z : K × K × K => z.2.1) (rep l (by simp) r hr)
    have f : L m * (B m s * Y s l) * R l = d :=
      congrArg Prod.fst (rep m (by simp) s hs)
    calc
      _ = (B l r * Y r l) * (B m s * Y s m) -
          (L l * (B l r * Y r m) * R m) * (L m * (B m s * Y s l) * R l) := by
        rw [show (L l * (B l r * Y r m) * R m) * (L m * (B m s * Y s l) * R l) =
          L l * R l * (L m * R m) * (B l r * Y r m) * (B m s * Y s l) by ring,
          lr,lr]
        simp only [g,wedge,proj,of_apply]
        ring
      _ = 0 := by rw [e,f,diagD l (.inl rfl) r hr,diagD m (.inr rfl) s hs,sub_self]
  have odd : 2 < p := by omega
  have hd : (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*d = 0 := by
    have h2 := two_slots odd ab ij lm by'
    dsimp only at h2
    rw [zero,minor i j it jt,minor j i jt it,diagD l (.inl rfl) i it,
      diagD m (.inr rfl) j jt,diagD l (.inl rfl) j jt,diagD m (.inr rfl) i it] at h2
    linear_combination -h2
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 h i j c ij ic jc
  let o := (mass3 a b i j c x y z : K) / M a b a b
  have ho : (mass3 a b i j c x y z : K) = (M a b a b : K)*o := by
    unfold o
    rw [mul_comm,div_mul_cancel₀ _ (M_ne K odd a b a b ab ab)]
  have bound : S.card < T.card * ((T.card-1)*(T.card-1)-(T.card-1)) := by
    have w := Nat.mul_le_mul_left (T.card-1) (show 2 ≤ T.card-1 by omega)
    refine few.trans_le ?_
    have v := Nat.mul_le_mul_left T.card (show T.card-1 ≤ (T.card-1)*(T.card-1)-(T.card-1) by omega)
    rw [Nat.mul_sub,Nat.mul_one] at v
    exact v
  have eq := forced_base h ab ij ic jc x0 y0 z0 xy xz yz d o hd ho nb by'
    L R lr l m n lm ln mn T rep bound
  apply d1
  apply patch_sign (odd_ne K odd) d0
  · rw [patch_base,eq,sub_self]
  by_contra nz
  have le := patch_scores h ab ij ic jc x0 y0 z0 xy xz yz d o hd ho nb by' L R lr
    l m n lm ln mn 1 (-1) 1 d (-d) d c (by simpa using fl) (by simpa using fm)
    (by simpa using fn) T ct rep nz
  apply few.not_ge
  refine le.trans (card_le_card ?_)
  intro r hr
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.1⟩

theorem sign_break_veto (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (T : Finset D) (big : 3 ≤ T.card) (test : SignBreak (B*A⁻¹) (B*A⁻¹)⁻¹ T)
    (ban : Finset (Perm D)) (small : ban.card < T.card * T.card - T.card) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  apply veto_from_score_bound (by omega) ab A B ha ban
  exact small.trans_le (sign_break_scores h ab ne inv T big test)

end PrimeRota.Two
#print axioms PrimeRota.Two.sign_break_veto
#print axioms PrimeRota.Two.sign_break_scores
