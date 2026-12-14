import Split

/-! A sparse support forces the same signed-count value in almost every
cell of every row and column of the normalized transition. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
set_option maxHeartbeats 1200000

noncomputable def visits (S : Finset (Perm I)) (x i : I) : ℕ :=
  (S.filter fun r => r i = x).card

omit [DecidableEq I] in
private lemma heavy_count {p q m : ℕ}
    (f : I → ℕ) (few : m*q * (∑ i, f i) < p*p) :
    m * (univ.filter fun i => p < q*f i).card < p := by
  let H := univ.filter fun i => p < q*f i
  have t : H.card * p ≤ q * (∑ i, f i) := by
    calc
      _ = ∑ _i ∈ H, p := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ H, q * f i :=
        sum_le_sum fun i hi => le_of_lt (mem_filter.mp hi).2
      _ ≤ ∑ i, q * f i := sum_le_sum_of_subset (subset_univ _)
      _ = _ := (mul_sum _ _ _).symm
  change m * H.card < p
  by_contra! bad
  have q1 := Nat.mul_le_mul_right p bad
  rw [mul_assoc] at q1
  exact (not_lt_of_ge (q1.trans (Nat.mul_le_mul_left _ t))) (by rwa [← mul_assoc])

lemma light_lines {p q m : ℕ} (S : Finset (Perm I))
    (few : m*q*S.card < p*p) :
    (∀ x, m*(univ.filter fun i => p < q*visits S x i).card < p) ∧
    (∀ i, m*(univ.filter fun x => p < q*visits S x i).card < p) := by
  constructor
  · intro x
    refine heavy_count (fun i => visits S x i) ?_
    have e (r : Perm I) (i : I) : r i = x ↔ r.symm x = i :=
      (r.symm_apply_eq.trans eq_comm).symm
    have qx := sum_card_fiberwise_eq_card_filter S univ (fun r => r.symm x)
    simp only [visits,e]
    rw [qx]
    simpa using few
  · intro i
    refine heavy_count (fun x => visits S x i) ?_
    unfold visits
    rw [sum_card_fiberwise_eq_card_filter S univ (fun r => r i)]
    simpa using few

def SparseSize (p q m s : ℕ) : Prop :=
  (q = 4 ∧ m = 4 ∧ 16*s < p*p) ∨
  (q = 3 ∧ m = 6 ∧ 41 ≤ p ∧ 20*s < p*p)

/-- Opposite values forced by a light pair would form a clique. -/
lemma light_pair {p q m : ℕ} (hp : 7 ≤ p) (size : Fintype.card I = p+1)
    (two : (2:K) ≠ 0) (S : Finset (Perm I)) (few : SparseSize p q m S.card)
    (E : I → K) (i j : I)
    (cover : ∀ x y, x ≠ y → E x + E y ≠ 0 →
      (∃ r ∈ S, r i = x ∧ r j = y) ∨ (∃ r ∈ S, r j = x ∧ r i = y))
    (x : I) (hi : q*visits S x i ≤ p) (hj : q*visits S x j ≤ p) :
    E x = 0 := by
  by_contra bad
  let U := (S.filter fun r => r i = x).image fun r => r j
  let V := (S.filter fun r => r j = x).image fun r => r i
  let P := (univ.erase x) \ (U ∪ V)
  have uc : U.card ≤ visits S x i := card_image_le
  have vc : V.card ≤ visits S x j := card_image_le
  have big : p ≤ P.card + visits S x i + visits S x j := by
    have h : (univ.erase x).card ≤ P.card + (U ∪ V).card := by
      refine le_trans ?_ (card_union_le P (U ∪ V))
      apply card_le_card
      intro y hy
      by_cases h : y ∈ U ∪ V
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,h⟩)
    rw [card_erase_of_mem (mem_univ _),card_univ,size] at h
    have := card_union_le U V
    omega
  have opposite (y : I) (hy : y ∈ P) : E x + E y = 0 := by
    obtain ⟨hy,hout⟩ := mem_sdiff.mp hy
    by_contra neq
    rcases cover x y (mem_erase.mp hy).1.symm neq with ⟨r,hr,a,b⟩ | ⟨r,hr,a,b⟩
    · exact hout (mem_union_left _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,a⟩,b⟩))
    exact hout (mem_union_right _ (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,a⟩,b⟩))
  let L := S.image fun r => (r i,r j)
  let R := S.image fun r => (r j,r i)
  have incl : P.offDiag ⊆ L ∪ R := by
    rintro ⟨y,z⟩ h
    obtain ⟨hy,hz,yz⟩ := mem_offDiag.mp h
    have ne : E y + E z ≠ 0 := by
      intro he
      apply mul_ne_zero two bad
      linear_combination opposite y hy + opposite z hz - he
    rcases cover y z yz ne with ⟨r,hr,a,b⟩ | ⟨r,hr,a,b⟩
    · exact mem_union_left _ (mem_image.mpr ⟨r,hr,Prod.ext a b⟩)
    exact mem_union_right _ (mem_image.mpr ⟨r,hr,Prod.ext a b⟩)
  have c := (card_le_card incl).trans (card_union_le _ _)
  rw [offDiag_card] at c
  have l : L.card ≤ S.card := card_image_le
  have r : R.card ≤ S.card := card_image_le
  have h1 : P.card*P.card ≤ 2*S.card + P.card := by omega
  rcases few with ⟨rfl,rfl,a⟩|⟨rfl,rfl,large,a⟩
  · have b : p ≤ 2*P.card := by omega
    have h2 : 4 ≤ P.card := by omega
    nlinarith only [h1,Nat.mul_le_mul b b,a,Nat.mul_le_mul_right P.card h2,
      show 0 < P.card by omega]
  · have b : p ≤ 3*P.card := by omega
    have h2 : 14 ≤ P.card := by omega
    nlinarith only [h1,Nat.mul_le_mul b b,a,Nat.mul_le_mul_right P.card h2,
      show 0 < P.card by omega]

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "D" => Option (ZMod p)

/-- Below quadratic support every light cell has a prescribed value. -/
theorem light_rigidity {q m : ℕ} (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (S : Finset (Perm D)) (all : ∀ r, placed (couple a b 1 B r) ≠ 0 → r ∈ S)
    (few : SparseSize p q m S.card) (x i : D) (hi : q*visits S x i ≤ p) :
    (W a b a b b a : K) - 2*(M a b a b : K) + 4*(M a b a b : K)*(B x i * Y i x) = 0 := by
  let F := fun y j => (W a b a b b a : K) - 2*(M a b a b : K) +
    4*(M a b a b : K)*(B y j * Y j y)
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have odd : 2 < p := by omega
  have pair (r s : D) (rs : r ≠ s) (hr : q*visits S x r ≤ p) (hs : q*visits S x s ≤ p) :
      F x r + F x s = 0 := by
    refine light_pair h sz (odd_ne K odd) S few (fun y => F y r + F y s) r s ?_ x hr hs
    intro y z yz ne
    by_contra miss
    have e := empty_pair odd ab rs yz by'
      (blank_two ab rs nb by' (fun t ht u v => miss (.inl ⟨t,all t ht,u,v⟩)))
      (blank_two ab rs nb by' (fun t ht u v => miss (.inr ⟨t,all t ht,v,u⟩)))
    apply ne
    unfold F
    linear_combination 4 * e
  let H := univ.filter fun t => p < q*visits S x t
  have num : m*q*S.card < p*p ∧ 4 ≤ m := by
    rcases few with ⟨rfl,rfl,a⟩|⟨rfl,rfl,_,a⟩ <;> omega
  have small : 4*H.card < p :=
    lt_of_le_of_lt (Nat.mul_le_mul_right H.card num.2) ((light_lines S num.1).1 x)
  have can (U : Finset D) (hu : U.card ≤ 2) : ∃ j, j ∉ U ∧ q*visits S x j ≤ p := by
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show (U ∪ H).card < (univ : Finset D).card by
        rw [card_univ,sz]; have := card_union_le U H; omega)
    simpa [H] using (show ∃ j, j ∉ U ∪ H from ⟨j,hj⟩)
  obtain ⟨j,ji,hj⟩ := can {i} (by simp)
  obtain ⟨k,hk,hl⟩ := can {i,j} (by by_cases e : i=j <;> simp [e])
  simp at ji hk
  change F x i = 0
  apply mul_left_cancel₀ (odd_ne K odd)
  linear_combination pair j i ji hj hi + pair k i hk.1 hl hi - pair k j hk.2 hl hj

/-- A single row without a dominant value suffices, in every coefficient regime. -/
theorem spread_veto (h : 7 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (spread : ∃ x, ∀ d : K, p ≤ 4*(univ.filter fun i =>
      (B*A⁻¹) x i * (B*A⁻¹)⁻¹ i x ≠ d).card)
    (ban : Finset (Perm D)) (small : 16*ban.card < p*p) :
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
  let S := univ.filter fun r : Perm D => placed (couple a b 1 (B*A⁻¹) r) ≠ 0
  change ban.card < S.card
  by_contra! bad
  have few : 16*S.card < p*p := by omega
  obtain ⟨x,hx⟩ := spread
  let c := (W a b a b b a : K) - 2*(M a b a b : K)
  let m := 4*(M a b a b : K)
  have odd : 2 < p := by omega
  have nz : m ≠ 0 := by
    unfold m
    rw [show (4:K) = 2*2 by ring]
    exact mul_ne_zero (mul_ne_zero (odd_ne K odd) (odd_ne K odd)) (M_ne K odd a b a b ab ab)
  have sub : (univ.filter fun i => (B*A⁻¹) x i * (B*A⁻¹)⁻¹ i x ≠ -c/m) ⊆
      (univ.filter fun i => p < 4*visits S x i) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! light
    apply (mem_filter.mp hi).2
    apply (eq_div_iff nz).2
    have e := light_rigidity h ab ne inv S (fun r hr => mem_filter.mpr ⟨mem_univ _,hr⟩)
      (show SparseSize p 4 4 S.card from Or.inl ⟨rfl,rfl,few⟩) x i light
    unfold c m
    linear_combination e
  exact (not_lt_of_ge ((hx (-c/m)).trans (Nat.mul_le_mul_left 4 (card_le_card sub))))
    ((light_lines (m:=4) (q:=4) S few).1 x)

end PrimeRota.Two

#print axioms PrimeRota.Two.light_lines
#print axioms PrimeRota.Two.light_pair
#print axioms PrimeRota.Two.light_rigidity
#print axioms PrimeRota.Two.spread_veto
