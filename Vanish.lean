module

public import Layer

@[expose] public section
namespace Branching
open ThreeMarks Finset Equiv Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

private lemma rowBasis {x : I → K} {t : I} (ht : x t ≠ 0) :
    ((1 : Matrix I I K).updateRow t x).det ≠ 0 := by
  have e : ∑ i, x i • (1 : Matrix I I K) i = x := by
    ext j
    simp [Matrix.one_apply]
  have d := det_updateRow_sum (1 : Matrix I I K) t x
  rw [e, det_one, smul_eq_mul, mul_one] at d
  exact d ▸ ht

/-- In the next row, repeating one vector at more slots than the number
of rows now fixed forces the signed completion score to vanish. -/
theorem vanish (s : Finset I) (B : I → Matrix I I K) (p : Board I) (l : I)
    (hl : l ∉ s) (r : Perm I) (v : I → I → K) (U : Finset I)
    (big : s.card + 1 < U.card) (x : I → K) :
    placed (layer s B p l r (fun j => if j ∈ U then x else v j)) = 0 := by
  let G := layer s B p l r (fun j => if j ∈ U then x else v j)
  by_cases hx : ∃ t, x t ≠ 0
  · obtain ⟨t,ht⟩ := hx
    -- Install x as row t in every future basis.
    let T := (insert l s : Finset I)ᶜ
    let A : I → Matrix I I K := fun i =>
      if i ∈ T then (1 : Matrix I I K).updateRow t x else 1
    have ha : ∏ i, (A i).det ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : i ∈ T
      · simpa only [A, ite_eq_left hi] using rowBasis ht
      · simp [A, hi]
    let H : Cells I K := fun i j => A i * G i j
    by_contra hn
    have hh : placed H ≠ 0 := by
      unfold H
      rw [transfer]
      exact mul_ne_zero ha hn
    obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hh
    have hd (j : I) : (ThreeMarks.col H q j).det ≠ 0 :=
      prod_ne_zero_iff.mp (right_ne_zero_of_mul hq) j (mem_univ j)
    -- The newly frozen row must honor its prescribed labels.
    have curr (j : I) (hj : j ∈ U) (k : I) : ThreeMarks.col H q j k l = x k := by
      have he : q l j = r j := by
        by_contra ne
        apply hd j
        apply det_eq_zero_of_column_eq_zero l
        intro z
        simp [ThreeMarks.col, H, A, T, G, layer, ne]
      simp [ThreeMarks.col, H, A, T, G, layer, he, hj]
    -- Each future row has a slot containing x.
    let f : I → I := fun i => (q i).symm t
    have later (i : I) (hi : i ∈ T) (k : I) : ThreeMarks.col H q (f i) k i = x k := by
      have h : i ≠ l ∧ i ∉ s := by simpa [T] using hi
      simp [ThreeMarks.col, H, A, hi, G, layer, h.1, h.2, f]
    -- Repeated columns would kill a determinant. Hence f injects T into Uᶜ.
    have hc : T.card ≤ Uᶜ.card := by
      apply card_le_card_of_injOn f
      · intro i hi
        apply mem_compl.mpr
        intro h
        have ne : i ≠ l := (show i ≠ l ∧ i ∉ s by simpa [T, and_comm] using hi).1
        exact hd (f i) (det_zero_of_column_eq ne fun k => (later i hi k).trans (curr _ h k).symm)
      · intro i hi j hj eq
        by_contra ne
        apply hd (f i)
        apply det_zero_of_column_eq ne
        intro k
        rw [later i hi, eq, later j hj]
    have hU := card_le_univ U
    rw [show T = (insert l s : Finset I)ᶜ from rfl, card_compl,
      card_insert_of_notMem hl, card_compl] at hc
    omega
  · have zero (k : I) : x k = 0 := by by_contra h; exact hx ⟨k,h⟩
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < U.card by omega)
    change placed G = 0
    apply sum_eq_zero
    intro q _
    have z : (ThreeMarks.col G q j).det = 0 := by
      apply det_eq_zero_of_column_eq_zero l
      intro k
      simp [ThreeMarks.col, G, layer, hj, zero]
    rw [prod_eq_zero (mem_univ j) z, mul_zero]

end Branching
