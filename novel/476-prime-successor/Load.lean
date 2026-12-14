import Split

/-! Uniform bounds for arbitrary transitions. A small score support forces
one common prescribed entry value off a set sparse in every row and column. -/
namespace PrimeRota.Sparse
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
set_option maxHeartbeats 1200000

def Mask (F : I → I → K) (S : Finset (Perm I)) : Prop :=
  ∀ i j x y, i ≠ j → x ≠ y →
    (∀ r ∈ S, r i = x → r j ≠ y) → (∀ r ∈ S, r i = y → r j ≠ x) →
    F x i + F x j + (F y i + F y j) = 0

lemma load (two : (2:K) ≠ 0) (hn : 3 ≤ Fintype.card I)
    {F : I → I → K} {S : Finset (Perm I)} (mask : Mask F S) (i : I) :
    let t := (univ.filter fun x => F x i ≠ 0).card
    4 * Fintype.card I * t ≤ 12*S.card + 2*t + 3*t*t := by
  have sz : (univ : Finset I).card = Fintype.card I := card_univ
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset I).card < (univ : Finset I).card by rw [card_singleton,sz];omega)
  have ij : i ≠ j := fun e => hj (by simp [e])
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < (univ : Finset I).card by rw [sz];simp [ij];omega)
  have ik : i ≠ k := fun e => hk (by simp [e])
  have jk : j ≠ k := fun e => hk (by simp [e])
  let pairs := fun u v : I =>
    S.image (fun r => (r u,r v)) ∪ S.image (fun r => (r v,r u))
  have cap (u v : I) : (pairs u v).card ≤ S.card + S.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let T := pairs i j ∪ pairs i k ∪ pairs j k
  have size : T.card ≤ 6*S.card := by
    have h := card_union_le (pairs i j ∪ pairs i k) (pairs j k)
    have e := card_union_le (pairs i j) (pairs i k)
    have := cap i j
    have := cap i k
    have := cap j k
    unfold T
    omega
  have cover (x y : I) (xy : x ≠ y) (ex : F x i + F y i ≠ 0) : (x,y) ∈ T := by
    by_contra miss
    have vanish (u v : I) (uv : u ≠ v) (sub : pairs u v ⊆ T) :
        F x u + F x v + (F y u + F y v) = 0 := by
      apply mask u v x y uv xy
      · intro r hr rx ry
        exact miss (sub (mem_union_left _ (mem_image.mpr ⟨r,hr,Prod.ext rx ry⟩)))
      · intro r hr ry rx
        exact miss (sub (mem_union_right _ (mem_image.mpr ⟨r,hr,Prod.ext rx ry⟩)))
    have a := vanish i j ij (fun _ h => mem_union_left _ (mem_union_left _ h))
    have b := vanish i k ik (fun _ h => mem_union_left _ (mem_union_right _ h))
    have c := vanish j k jk (fun _ h => mem_union_right _ h)
    apply mul_ne_zero two ex
    linear_combination a + b - c
  have bound := quantitative two (fun x => F x i) T cover
  dsimp only at bound ⊢
  omega

lemma linear_load (two : (2:K) ≠ 0) (hn : 3 ≤ Fintype.card I)
    {F : I → I → K} {S : Finset (Perm I)} (mask : Mask F S) (i : I) :
    (Fintype.card I-2)*(univ.filter fun x => F x i ≠ 0).card ≤ 12*S.card := by
  have bound := load two hn mask i
  dsimp only at bound
  have ht := card_le_univ (univ.filter fun x => F x i ≠ 0)
  have e := Nat.sub_add_cancel (show 2 ≤ Fintype.card I by omega)
  nlinarith only [bound, Nat.mul_le_mul_left (univ.filter fun x => F x i ≠ 0).card ht,
    congrArg (fun z : ℕ => z*(univ.filter fun x => F x i ≠ 0).card) e]


lemma row_load (two : (2:K) ≠ 0) (hn : 3 ≤ Fintype.card I)
    {F : I → I → K} {S : Finset (Perm I)} (mask : Mask F S) (x : I) :
    (Fintype.card I-2)*(univ.filter fun i => F x i ≠ 0).card ≤ 12*S.card := by
  let T := S.image (fun r => r.symm)
  have lt : T.card ≤ S.card := card_image_le
  have rev : Mask (flip F) T := by
    intro x y i j xy ij left right
    have eq := mask i j x y ij xy
      (fun r hr v w => left r.symm (mem_image_of_mem _ hr)
        (r.symm_apply_eq.mpr v.symm) (r.symm_apply_eq.mpr w.symm))
      (fun r hr v w => right r.symm (mem_image_of_mem _ hr)
        (r.symm_apply_eq.mpr w.symm) (r.symm_apply_eq.mpr v.symm))
    simp only [flip]
    rw [add_add_add_comm]
    exact eq
  exact (linear_load two hn rev x).trans (Nat.mul_le_mul_left 12 lt)

end PrimeRota.Sparse

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]


set_option maxHeartbeats 1500000

noncomputable def defect (a b : D) (B Y : Matrix D D K) (x i : D) : K :=
  (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*(B x i * Y i x)

def Spread (a b : D) (B Y : Matrix D D K) (t : ℕ) : Prop :=
  (∃ i, t ≤ (univ.filter fun x => defect a b B Y x i ≠ 0).card) ∨
  (∃ x, t ≤ (univ.filter fun i => defect a b B Y x i ≠ 0).card)

theorem load_scores (h : 2 < p) {a b : D} (ab : a ≠ b) {B Y : Matrix D D K}
    (nb : B.det ≠ 0) (by' : B * Y = 1) {t : ℕ} (wide : Spread a b B Y t) :
    (p-1)*t ≤ 12*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  let S := univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0
  have all (r) (hr : placed (couple a b 1 B r) ≠ 0) : r ∈ S := mem_filter.mpr ⟨mem_univ _,hr⟩
  have mask : Sparse.Mask (defect a b B Y) S := by
    intro i j x y ij xy f g
    have r := empty_pair h ab ij xy by'
      (blank_two ab ij nb by' (fun r hr => f r (all r hr)))
      (blank_two ab ij nb by' (fun r hr => g r (all r hr)))
    unfold defect
    linear_combination 4*r

  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  rw [show p-1 = Fintype.card D-2 by omega]
  rcases wide with ⟨i,hi⟩|⟨x,hx⟩
  · exact (Nat.mul_le_mul_left _ hi).trans (Sparse.linear_load (odd_ne K h) (by omega) mask i)
  exact (Nat.mul_le_mul_left _ hx).trans (Sparse.row_load (odd_ne K h) (by omega) mask x)

theorem load_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    {t : ℕ} (wide : Spread a b (B*A⁻¹) (B*A⁻¹)⁻¹ t)
    (ban : Finset (Perm D)) (small : 12*ban.card < (p-1)*t) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)

  have c := load_scores h ab ne inv wide
  apply veto_from_score_bound (by omega) ab A B ha ban
  omega

/-- A coefficient-free criterion on just the input transition.
Even a single row with a positive fraction of zeros suffices. -/
theorem zero_row_scores (h : 2 < p) {a b : D} (ab : a ≠ b) {B Y : Matrix D D K}
    (nb : B.det ≠ 0) (by' : B * Y = 1) (x : D) :
    (p-1)*(univ.filter fun i => B x i = 0).card ≤
      12*(univ.filter fun u : Perm D => placed (couple a b 1 B u) ≠ 0).card := by
  by_cases c : (W a b a b b a : K) = 2*(M a b a b : K)
  · have q := quadratic_scores h ab c nb by'
    have sz : Fintype.card D = p+1 := by simp [ZMod.card]
    have cap := card_le_univ (univ.filter fun i => B x i = 0)
    have e := Nat.mul_le_mul (show p-1 ≤ p by omega)
      (show (univ.filter fun i => B x i = 0).card ≤ 3*((p+1)/2) by omega)
    rw [← mul_assoc, mul_comm p 3, mul_assoc] at e
    omega
  apply load_scores h ab nb by'
  refine Or.inr ⟨x,card_le_card ?_⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  unfold defect
  rw [(mem_filter.mp hi).2,zero_mul,mul_zero,add_zero]
  exact sub_ne_zero.mpr c

theorem zero_row_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (x : D)
    (ban : Finset (Perm D)) (small : 12*ban.card < (p-1)*(univ.filter fun i => (B*A⁻¹) x i = 0).card) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)

  have c := zero_row_scores h ab ne inv x
  apply veto_from_score_bound (by omega) ab A B ha ban
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.load_scores
#print axioms PrimeRota.Two.load_veto
#print axioms PrimeRota.Two.zero_row_scores
#print axioms PrimeRota.Two.zero_row_veto
