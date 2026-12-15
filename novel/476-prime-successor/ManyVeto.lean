import Collapse
import Slices
import LocalPacket

/-! A growing adversarial second-round veto budget in online Rota. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

lemma sign_of_blank (h : 2 < p) {a b : D} (ab : a ≠ b) {B Y : Matrix D D K}
    (nb : B.det ≠ 0) (by' : B * Y = 1) (flat : Flat B Y)
    (coef : (W a b a b b a : K) = -2 * (M a b a b : K))
    (miss : ∀ x, ∃ i, Blank a b B i x) (x y j k : D) :
    ratio B Y x y j k = 1 ∨ ratio B Y x y j k = -1 := by
  by_cases xy : x = y
  · subst y; left; rw [ratio,flat,flat,one_mul]
  obtain ⟨i,hi⟩ := miss x
  have base (l : D) : ratio B Y x y i l = 1 ∨ ratio B Y x y i l = -1 := by
    by_cases il : i = l
    · subst l; exact .inl (unit_ratio _ _ flat _ _ _)
    have z := blank_two (x := x) (y := y) ab il nb by' (fun r hr e => (hi r hr e).elim)
    have t := two_slots h ab il xy by'
    dsimp only at t
    rw [z,coef,flat,flat,flat,flat] at t
    have two := odd_ne K h
    have ne := mul_ne_zero (mul_ne_zero two two) (M_ne K h a b a b ab ab)
    apply ratio_sign B Y flat
    apply mul_left_cancel₀ ne
    linear_combination t
  have rel : ratio B Y x y i j * ratio B Y x y j k = ratio B Y x y i k := by
    calc
      _ = (B x j * Y j x) * (B y j * Y j y) * ratio B Y x y i k := by unfold ratio; ring
      _ = _ := by rw [flat,flat,one_mul,one_mul]
  rcases base j with u|u <;> rcases base k with v|v <;> rw [u,v] at rel <;> grind

theorem many_scores (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    (B : Matrix D D K) (nb : B.det ≠ 0) :
    2*(p+1) ≤ (univ.filter (fun r => placed (couple a b 1 B r) ≠ 0)).card + 4 := by
  by_contra! few
  let w := fun r => placed (couple a b 1 B r)
  let S := univ.filter fun r => w r ≠ 0
  have by' := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  obtain ⟨flat,coef⟩ := collapse h ab nb by' S few (fun r hr => mem_filter.mpr ⟨mem_univ _,hr⟩)
  have odd : 2 < p := by omega
  have slice (i x : D) : ∑ r : Perm D with r i = x, w r = 0 := by
    obtain ⟨j,ji⟩ := exists_ne i
    unfold w
    rw [sum_marked ab B B⁻¹ by' i j x,one_mark odd _ _ _ _ ab ji.symm _ _ by',flat]
    simp
  have lt : S.card + 4 < 2 * Fintype.card D := by simpa [ZMod.card] using few
  have miss (x : D) : ∃ i, Blank a b B i x := by
    have inv (i : D) : ∑ r : Perm D with r.symm x = i, w r = 0 := by
      have eq (r : Perm D) : r.symm x = i ↔ r i = x := r.symm_apply_eq.trans eq_comm
      simp only [eq]
      exact slice i x
    obtain ⟨i,_,_,f,_⟩ := missing_two (fun r : Perm D => r.symm x) w inv lt
    exact ⟨i,fun r hr e => f r hr (r.symm_apply_eq.mpr e.symm)⟩
  have sign := sign_of_blank odd ab nb by' flat coef miss
  let i := a
  obtain ⟨l,m,lm,hl,hm⟩ := missing_two (fun r : Perm D => r i) w (slice i) lt
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  obtain ⟨n,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,m} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [lm]; omega)
  have ln : l ≠ n := fun e => hn (by simp [e])
  have mn : m ≠ n := fun e => hn (by simp [e])
  have size : (Fintype.card D : K) = 1 := by simp [ZMod.card]
  have ne : (1:K) ≠ -1 := by have := odd_ne K odd; grind
  obtain ⟨j,q,r⟩ := occurs B B⁻¹ flat sign by' size l m n i lm ln mn 1 (-1)
    (.inl rfl) (.inr rfl)
  obtain ⟨k,s,t⟩ := occurs B B⁻¹ flat sign by' size l m n i lm ln mn (-1) 1
    (.inr rfl) (.inl rfl)
  have ij : i ≠ j := fun e => ne ((unit_ratio _ _ flat l n i).symm.trans (by rwa [← e] at r))
  have ik : i ≠ k := fun e => ne ((unit_ratio _ _ flat l m i).symm.trans (by rwa [← e] at s))
  have jk : j ≠ k := fun e => ne (q.symm.trans (by rwa [← e] at s))
  have five : 5 ≤ p := by omega
  obtain ⟨x,y,z,x0,y0,z0,xy,xz,yz⟩ := fresh3 five i j k ij ik jk
  have zero := two_blanks five ab ij ik jk x0 y0 z0 xy xz yz B B⁻¹ nb by' flat sign
    l m n lm ln mn hl hm q r s t
  have v := outside K odd a b i j k x ab ij ik.symm jk.symm x0.1 x0.2.1 x0.2.2
  rw [zero,uniform_W odd ab ij,uniform_M odd ab ij,coef] at v
  have two := odd_ne K odd
  apply mul_ne_zero (mul_ne_zero two two) (M_ne K odd a b a b ab ab)
  linear_combination v

theorem choose_second_outside (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card ≤ 2*p-3) :
    ∃ r, r ∉ ban ∧ placed (couple a b A B r) ≠ 0 := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have score := many_scores h ab _ ne
  obtain ⟨r,hr,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show ban.card < (univ.filter (fun r => placed (couple a b 1 (B * A⁻¹) r) ≠ 0)).card by omega)
  exact ⟨r,avoid,transport _ _ ab _ _ _ ha (mem_filter.mp hr).2⟩

/-- After seeing the first two bases the opponent may ban up to 2p−3
entire permutations of the second basis. The continuation remains online. -/
theorem no_lookahead_many_vetoes (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [CharP K p] (h : 7 ≤ p) :
    ∀ (a : Option (ZMod p)) (A : Matrix (Option (ZMod p)) (Option (ZMod p)) K),
      A.det ≠ 0 →
      ∀ b : Option (ZMod p), b ≠ a →
      ∀ B : Matrix (Option (ZMod p)) (Option (ZMod p)) K, B.det ≠ 0 →
      ∀ ban : Finset (Perm (Option (ZMod p))), ban.card ≤ 2*p-3 →
      ∃ r : Perm (Option (ZMod p)), r ∉ ban ∧ Wins (p - 1) {a, b}
          (Function.update (Function.update (fun _ => 1) a A) b B)
          (Function.update (fun _ => 1) b r) := by
  intro a A ha b ba B hb ban small
  obtain ⟨r,hr,q⟩ := choose_second_outside h ba.symm A B ha hb ban small
  refine ⟨r,hr,play (p - 1) ?_ ?_⟩
  · simp [ba.symm,ZMod.card]
    omega
  · unfold ready
    convert q using 2
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple,ba.symm]
    by_cases ib : i = b
    · subst i; simp [couple,ba]
    simp [couple,ia,ib]

end PrimeRota.Two

#print axioms PrimeRota.Two.two_slots
#print axioms PrimeRota.Two.collapse
#print axioms PrimeRota.Two.many_scores
#print axioms PrimeRota.Two.no_lookahead_many_vetoes
