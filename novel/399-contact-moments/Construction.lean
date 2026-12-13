module

public import LowerRate

@[expose] public section

/-! Unconditional distance-constrained lower bound via the nine-word
tetracode. Use the full product alphabet as the pool for alteration. -/
set_option autoImplicit false
namespace Contact399.Construction
open Finset
open scoped Classical
variable {m : ℕ}

abbrev L := Fin 9
abbrev Row (m : ℕ) := Fin m → L

-- Same inner map as Svyable/500 ef47383, novel/399-projection-rank/Lower.lean.
def digit (x : L) (j : Fin 4) : Fin 3 :=
  let a := x.val / 3
  let b := x.val % 3
  ⟨(match j.val with
    | 0 => a
    | 1 => b
    | 2 => a + b
    | _ => a + 2*b) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tetra : ∀ a b c : L, a ≠ b → a ≠ c → b ≠ c →
    ∃ j, digit a j ≠ digit b j ∧ digit a j ≠ digit c j ∧ digit b j ≠ digit c j := by
  decide +kernel

theorem matches_digit : ∀ a b : L, (∑ j, if digit a j = digit b j then 1 else 0) =
    (1:ℕ) + 3 * (if a = b then 1 else 0) := by decide +kernel

noncomputable def index (m : ℕ) : (Fin m × Fin 4) ≃ Fin (4*m) :=
  Fintype.equivOfCardEq (by simp [mul_comm])

noncomputable def encode (x : Row m) : W (4*m) :=
  fun j => digit (x ((index m).symm j).1) ((index m).symm j).2

@[simp] theorem at_digit (x : Row m) (i : Fin m) (j : Fin 4) :
    encode x (index m (i,j)) = digit (x i) j := by simp [encode]

theorem enc_inj : Function.Injective (encode (m := m)) := by
  intro x y e
  funext i
  have same : ∀ j, digit (x i) j = digit (y i) j :=
    fun j => by simpa using congrFun e (index m (i,j))
  have b := matches_digit (x i) (y i)
  by_contra hn
  simp [same,hn] at b

def equalCount (x y : Row m) := (univ.filter fun i => x i = y i).card

theorem agreement_formula (x y : Row m) :
    (agreements (encode x) (encode y)).card = m + 3 * equalCount x y := by
  rw [agreements,card_filter,← Equiv.sum_comp (index m),Fintype.sum_prod_type]
  simp only [at_digit,matches_digit,sum_add_distrib,← mul_sum]
  simp only [sum_boole]
  simp [equalCount]

noncomputable def pool (m : ℕ) : Finset (W (4*m)) := univ.image encode

theorem size : (pool m).card = 9^m := by
  rw [pool,card_image_of_injective _ enc_inj]
  simp [Row,L]

def cutoff (m : ℕ) := (3327*m+2499)/2500

def light (m : ℕ) : Finset (Fin m → L × L) :=
  univ.filter fun v => 1391*m ≤ 2500*equalCount (fun i => (v i).1) (fun i => (v i).2)

def tax (v : L × L) : ℕ := if v.1 = v.2 then 10 else 1

set_option exponentiation.threshold 2500 in
theorem light_count : (light m).card ≤ 45^m := by
  have e : (∑ v : L × L, tax v) = 162 := by decide +kernel
  have h : 162^m = ∑ v : Fin m → L × L, ∏ i, tax (v i) := by
    rw [← e,Fintype.sum_pow]
  have elt (v : Fin m → L × L) (mv : v ∈ light m) :
      162^m ≤ 45^m * (∏ i, tax (v i)) := by
    have low := (mem_filter.mp mv).2
    let a := equalCount (fun i => (v i).1) (fun i => (v i).2)
    have taxval : ∏ i, tax (v i) = 10^a := by
      simp only [tax,← prod_filter,prod_const]
      rfl
    rw [taxval]
    apply (Nat.pow_le_pow_iff_left (by decide : 2500 ≠ 0)).mp
    have exact_test : 162^2500 ≤ 45^2500 * 10^1391 := by decide +kernel
    calc
      _ = (162^2500)^m := by rw [← pow_mul,mul_comm m, pow_mul]
      _ ≤ (45^2500 * 10^1391)^m := Nat.pow_le_pow_left exact_test _
      _ ≤ _ := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm 2500 m,
          mul_comm a 2500]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) low)
  have bd := sum_le_sum (s := light m) elt
  rw [sum_const,nsmul_eq_mul,← mul_sum] at bd
  have total : (∑ v ∈ light m, ∏ i, tax (v i)) ≤ 162^m :=
    (sum_le_sum_of_subset (subset_univ _)).trans h.ge
  exact Nat.le_of_mul_le_mul_right (bd.trans (Nat.mul_le_mul_left _ total))
    (Nat.pow_pos (by decide))

theorem pair_count : (close (cutoff m) (pool m)).card ≤ 45^m := by
  let f := fun v : Fin m → L × L =>
    ({encode (fun i => (v i).1),encode (fun i => (v i).2)} : Finset (W (4*m)))
  apply le_trans _ light_count
  apply card_le_card_of_surjOn f
  intro T mt
  obtain ⟨hs,fail⟩ := mem_filter.mp mt
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  unfold Separated at fail
  push Not at fail
  obtain ⟨x,mx,y,my,ne,near⟩ := fail
  have eq : ({x,y} : Finset _) = T := eq_of_subset_of_card_le
    (insert_subset mx (singleton_subset_iff.mpr my)) (by simp [ne,sz])
  obtain ⟨a,_,rfl⟩ := mem_image.mp (sub mx)
  obtain ⟨b,_,rfl⟩ := mem_image.mp (sub my)
  rw [agreement_formula,cutoff] at near
  refine ⟨fun i => (a i,b i),mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  change 1391*m ≤ 2500*equalCount a b
  omega

abbrev Col := L × L × L
def missed : Finset Col := univ.filter fun v =>
  ¬(v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem missed_count : missed.card = 225 := by decide +kernel

theorem triple_count : (bad (cutoff m) (pool m)).card ≤ 225^m := by
  let cols : Finset (Fin m → Col) := Fintype.piFinset fun _ => missed
  have count : cols.card = 225^m := by simp [cols,Fintype.card_piFinset,missed_count]
  let f := fun v : Fin m → Col =>
    ({encode (fun i => (v i).1),encode (fun i => (v i).2.1),encode (fun i => (v i).2.2)}
      : Finset (W (4*m)))
  rw [← count]
  apply card_le_card_of_surjOn f
  intro T mt
  obtain ⟨hs,_,fail⟩ := mem_filter.mp mt
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  unfold Trifferent at fail
  push Not at fail
  obtain ⟨x,mx,y,my,z,mz,xy,xz,yz,miss⟩ := fail
  have eq : ({x,y,z} : Finset _) = T := eq_of_subset_of_card_le
    (insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz))) (by simp [xy,xz,yz,sz])
  obtain ⟨a,_,rfl⟩ := mem_image.mp (sub mx)
  obtain ⟨b,_,rfl⟩ := mem_image.mp (sub my)
  obtain ⟨c,_,rfl⟩ := mem_image.mp (sub mz)
  refine ⟨fun i => (a i,b i,c i), Fintype.mem_piFinset.mpr fun i =>
    mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  intro h
  obtain ⟨j,r⟩ := tetra (a i) (b i) (c i) h.1 h.2.1 h.2.2
  exact miss (index m (i,j)) (by simpa [Rainbow] using r)

theorem cutoff_spec (m d : ℕ) : cutoff m ≤ d ↔ 3327 * (4*m) ≤ 10000 * d := by
  unfold cutoff
  omega

/-- The Körner–Marton base with simultaneous relative distance at least 0.3327. -/
theorem separated_lower (m : ℕ) :
    ∃ B : Finset (W (4*m)), Trifferent B ∧ Separated (cutoff m) B ∧
      (5/27:ℚ) * (9/5:ℚ)^m ≤ B.card := by
  let p := (1/3:ℚ)*(1/5:ℚ)^m
  have p0 : 0 ≤ p := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have p1 : p ≤ 1 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/5) (by norm_num : (1/5:ℚ) ≤ 1) m
    rw [one_pow] at hh
    unfold p
    linarith
  obtain ⟨B,_,hb,hs,bd⟩ := alteration (cutoff m) (pool m) p0 p1
  refine ⟨B,hb,hs,le_trans ?_ bd⟩
  unfold yieldAt
  have pairs : ((close (cutoff m) (pool m)).card:ℚ) ≤ (45:ℚ)^m := by
    exact_mod_cast (pair_count (m:=m))
  have triples : ((bad (cutoff m) (pool m)).card:ℚ) ≤ (225:ℚ)^m := by
    exact_mod_cast (triple_count (m:=m))
  rw [size,Nat.cast_pow,Nat.cast_ofNat]
  have e1 : p*(9:ℚ)^m = 1/3 * (9/5:ℚ)^m := by
    unfold p
    rw [mul_assoc,← mul_pow]
    norm_num
  have e2 : p^2*(45:ℚ)^m = (1/3:ℚ)^2 * (9/5:ℚ)^m := by
    unfold p
    rw [mul_pow,← pow_mul (1/5:ℚ),mul_comm m 2,pow_mul,mul_assoc,← mul_pow ((1/5:ℚ)^2)]
    norm_num
  have e3 : p^3*(225:ℚ)^m = (1/3:ℚ)^3 * (9/5:ℚ)^m := by
    unfold p
    rw [mul_pow,← pow_mul (1/5:ℚ),mul_comm m 3,pow_mul,mul_assoc,← mul_pow ((1/5:ℚ)^3)]
    norm_num
  linarith only [e1,e2,e3,mul_le_mul_of_nonneg_left pairs (pow_nonneg p0 2),
    mul_le_mul_of_nonneg_left triples (pow_nonneg p0 3)]

end Contact399.Construction
