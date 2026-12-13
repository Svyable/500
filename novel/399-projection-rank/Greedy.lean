import Repeat

/-! Distance-constrained greedy extension for a supply of independent labels. -/
namespace ProofAtlas500.Trifference
open Finset
variable {n t : ℕ}

private def closeWords (x : Word n) (d : ℕ) :=
  univ.filter fun z => (supp x z).card ≤ d

private theorem close_bound (x : Word n) (d : ℕ) :
    (closeWords x d).card * 3^(n-d) ≤ 5^n := by
  let f := fun (i : Fin n) (a : Fin 3) => if x i = a then (3:ℕ) else 1
  have row : ∀ a : Fin 3, (∑ b : Fin 3, if a = b then (3:ℕ) else 1) = 5 := by decide
  have hh := Fintype.prod_sum f
  have e (i) : ∑ b, f i b = 5 := row (x i)
  simp only [e,prod_const,card_univ,Fintype.card_fin] at hh
  rw [hh,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (closeWords x d)))
  apply sum_le_sum
  intro z hz
  have h := (mem_filter.mp hz).2
  have he : (univ.filter fun i => x i = z i) = (supp x z)ᶜ := by ext; simp [supp]
  simp only [f,← prod_filter,prod_const,he,card_compl,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private def missed (x y : Word n) : Finset (Word n) :=
  Fintype.piFinset fun i => if x i = y i then univ else {x i,y i}

private theorem missed_size (x y : Word n) (d : ℕ) (hd : d ≤ (supp x y).card) :
    (missed x y).card * 3^d ≤ 3^n * 2^d := by
  have he (i : Fin n) :
      (if x i = y i then (univ : Finset (Fin 3)) else {x i,y i}).card =
      if x i ≠ y i then 2 else 3 := by
    by_cases h : x i = y i <;> simp [h]
  have e : (univ.filter fun i => ¬x i ≠ y i) = (supp x y)ᶜ := by ext; simp [supp]
  have h : (supp x y).card ≤ n := by simpa using card_le_univ (supp x y)
  rw [missed,Fintype.card_piFinset]
  simp only [he,prod_ite,prod_const,e,card_compl,Fintype.card_fin]
  change 2^(supp x y).card * 3^(n-(supp x y).card) * 3^d ≤ _
  calc
    _ = (2^((supp x y).card-d) * 2^d) * 3^(n-(supp x y).card) * 3^d := by
      rw [← pow_add,Nat.sub_add_cancel hd]
    _ ≤ (3^((supp x y).card-d) * 2^d) * 3^(n-(supp x y).card) * 3^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by decide) _)))
    _ = _ := by
      rw [mul_right_comm _ (2^d),mul_right_comm _ (2^d),← pow_add,← pow_add,
        show (supp x y).card-d + (n-(supp x y).card) + d = n by omega]

theorem greedy_supply {d k : ℕ}
    (ballCost : 2 * (k * 5^n) < 3^n * 3^(n-d))
    (pairCost : 2*k*k*2^d < 3^d) :
    ∃ A : Finset (Word n), Trifferent A ∧ Separated A d ∧ k ≤ A.card := by
  classical
  let F := (univ : Finset (Finset (Word n))).filter fun A =>
    Trifferent A ∧ Separated A (d)
  have h : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Trifferent,Separated]⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image F Finset.card h
  obtain ⟨hc,hd⟩ := (mem_filter.mp ha).2
  refine ⟨A,hc,hd,le_of_not_gt fun hs => ?_⟩
  let U := A.biUnion fun x => closeWords x (d)
  let V := A.biUnion fun x => (A.erase x).biUnion fun y => missed x y
  have hU : 2 * U.card < 3^n := by
    apply Nat.lt_of_mul_lt_mul_right (a := 3^(n-d))
    rw [mul_assoc]
    have h : U.card * 3^(n-d) ≤ A.card * 5^n := by
      apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul,← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x _ => close_bound x _
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ hs.le)))
    exact ballCost
  have hV : 2 * V.card < 3^n := by
    have h (x) (hx : x ∈ A) :
        ((A.erase x).biUnion fun y => missed x y).card * 3^(d) ≤
          A.card * (3^n * 2^(d)) := by
      apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul]
      apply le_trans _ (Nat.mul_le_mul_right _ (card_le_card (erase_subset x A)))
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy =>
        missed_size x y _ (hd x hx y (mem_erase.mp hy).2 (Ne.symm (mem_erase.mp hy).1)).le
    have g : V.card * 3^(d) ≤ A.card * (A.card * (3^n * 2^(d))) := by
      apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul,← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ h
    apply Nat.lt_of_mul_lt_mul_right (a := 3^(d))
    rw [mul_assoc]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ g)
    have e : 2*A.card*A.card*2^(d) < 3^(d) := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ hs.le) hs.le)) pairCost
    convert Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (by decide : 0 < 3) (n := n)) using 1
    ring
  have hu : (U ∪ V).card < (univ : Finset (Word n)).card := by
    have := card_union_le U V
    simp only [card_univ,Word,Fintype.card_fun,Fintype.card_fin]
    omega
  obtain ⟨z,_,hnot⟩ := exists_mem_notMem_of_card_lt_card hu
  have hz (x) (hx : x ∈ A) : d < (supp x z).card :=
    lt_of_not_ge fun h => hnot (mem_union_left _
      (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  have hg : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → z ∉ missed x y := by
    exact fun x hx y hy ne h => hnot (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,
      mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨Ne.symm ne,hy⟩,h⟩⟩))
  have nz : z ∉ A := fun he => by simpa [supp] using hz z he
  have hsep : Separated (insert z A) (d) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|kx <;> rcases mem_insert.mp hy with rfl|hy
    · contradiction
    · rw [show supp x y = supp y x by ext; simp [supp,ne_comm]]
      exact hz y hy
    · exact hz x kx
    exact hd x kx y hy ne
  have hit (a) (ha : a ∈ A) (b) (hb : b ∈ A) (ne : a ≠ b) :
      ∃ i, a i ≠ b i ∧ a i ≠ z i ∧ b i ≠ z i := by
    by_contra! he
    apply hg a ha b hb ne
    apply Fintype.mem_piFinset.mpr
    intro i
    split
    · exact mem_univ _
    next h =>
      simp only [mem_insert,mem_singleton]
      by_cases e : a i = z i
      · exact .inl e.symm
      exact .inr (he i h e).symm
  have good : Trifferent (insert z A) := by
    intro a ha b hb c hc' ab ac bc
    rcases mem_insert.mp ha with rfl|ka <;> rcases mem_insert.mp hb with rfl|kb <;>
      rcases mem_insert.mp hc' with rfl|hc' <;> try contradiction
    · obtain ⟨i,g,j,k⟩ := hit b kb c hc' bc
      exact ⟨i,Ne.symm j,Ne.symm k,g⟩
    · obtain ⟨i,g,j,k⟩ := hit a ka c hc' ac
      exact ⟨i,j,g,Ne.symm k⟩
    · exact hit a ka b kb ab
    exact hc a ka b kb c hc' ab ac bc
  have hv := hm (insert z A) (mem_filter.mpr ⟨mem_univ _,good,hsep⟩)
  rw [card_insert_of_notMem nz] at hv
  omega

set_option exponentiation.threshold 2000 in
theorem scaled_supply {m d k : ℕ} (ht : 0 < t)
    (ballCost : 2 * (2^k * 5^m) < 3^m * 3^(m-d))
    (pairCost : 2*2^k*2^k*2^d < 3^d) :
    ∃ A : Finset (Word (m*t)), Trifferent A ∧ Separated A (d*t) ∧ 2^(k*t) ≤ A.card := by
  have he : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  apply greedy_supply
  · rw [← Nat.sub_mul,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ he)
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left ballCost (by omega)
  · apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ he)))
    rw [pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left pairCost (by omega)

theorem supply (hn : n = 85*t) (ht : 0 < t) :
    ∃ A : Finset (Word n), Trifferent A ∧ Separated A (36*t) ∧ 2^(10*t) ≤ A.card := by
  subst n
  exact scaled_supply ht (by decide) (by decide)

#print axioms supply
end ProofAtlas500.Trifference
