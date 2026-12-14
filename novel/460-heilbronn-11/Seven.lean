import Profiles
import Mathlib.Data.Fin.Tuple.Sort

namespace ProofAtlas500.Heilbronn.Seven

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

private theorem errorTerm {a b u v : ℝ} (h : |a-b| ≤ 1/64800)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    |(a-b)*(u-v)| ≤ 1/64800 := by
  have e : |u-v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul]
  exact (mul_le_mul h e (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem project {a b : Fin 11 → ℝ} {x : Fin 11 → ℕ}
    (box : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (near : ∀ i, |a i - (x i : ℝ)/6| ≤ 1/64800)
    (i j k : Fin 11) (h : 1/27 ≤ area a b i j k) :
    39975 ≤ |D (x i) (90000*b i) (x j) (90000*b j) (x k) (90000*b k)| := by
  have e := errorTerm (near i) (box j) (box k)
  have f := errorTerm (near j) (box k) (box i)
  have l := errorTerm (near k) (box i) (box j)
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  obtain ⟨f₁,f₂⟩ := abs_le.mp f
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  have t : 2/27 ≤ |D (a i) (b i) (a j) (b j) (a k) (b k)| := by
    unfold area at h
    linarith only [h]
  apply le_abs.mpr
  rcases le_abs.mp t with t | t
  · left
    unfold D at *
    linarith only [t,e₂,f₂,l₂]
  · right
    unfold D at *
    linarith only [t,e₁,f₁,l₁]

private theorem reflected (a b : Fin 11 → ℝ) (i j k : Fin 11) :
    area a (fun t => 1-b t) i j k = area a b i j k := by
  unfold area
  rw [show D (a i) (1-b i) (a j) (1-b j) (a k) (1-b k) =
    -D (a i) (b i) (a j) (b j) (a k) (b k) by unfold D; ring, abs_neg]

/-- Every competitive placement in the seven strips is Goldberg's, up to
permuting the labels and possibly reflecting the heights. -/
theorem seven_strips (a b : Fin 11 → ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (competitor : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k)
    (strips : ∀ i, ∃ c : ℕ, c ≤ 6 ∧ |a i - (c : ℝ)/6| ≤ 1/64800) :
    ∃ σ : Equiv.Perm (Fin 11), (∀ i, a (σ i) = X i / 6 ∧ b (σ i) = Y i / 9) ∨
      (∀ i, a (σ i) = X i / 6 ∧ 1 - b (σ i) = Y i / 9) := by
  choose c hc hnear using strips
  let key := fun i => 2 * (c i : ℝ) + b i
  let π := Tuple.sort key
  let x := fun i => c (π i)
  let y := fun i => 90000 * b (π i)
  have hs (i j : Fin 11) (h : i ≤ j) :
      2 * (x i : ℝ) + b (π i) ≤ 2 * (x j : ℝ) + b (π j) :=
    Tuple.monotone_sort key h
  have hx : Monotone x := by
    intro i j hij
    by_contra! hn
    have e : (x j : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
    linarith only [e, hs i j hij, (box (π i)).2.1, (box (π j)).2.2]
  have g : Grid x y := by
    constructor
    · intro i
      dsimp only [y]
      constructor <;> linarith only [(box (π i)).2]
    · intro i j hij he
      have u := hs i j hij.le
      rw [he] at u
      dsimp only [y]
      linarith only [u]
    · intro i j k hij hjk
      exact project (fun t => (box t).2) hnear (π i) (π j) (π k)
        (competitor _ _ _ (π.injective.ne hij.ne) (π.injective.ne (hij.trans hjk).ne)
          (π.injective.ne hjk.ne))
  obtain ⟨eq, h | h⟩ := locate g hx (hc (π 10))
  · let f : Fin 11 → Fin 11 := fun i => match i.val with | 0 => 3 | 1 => 6 | 2 => 0 | 3 => 9 | 4 => 4 | 5 => 7 | 6 => 1 | 7 => 10 | 8 => 5 | 9 => 2 | _ => 8
    have bij : Function.Bijective f := by
      unfold Function.Bijective Function.Injective Function.Surjective
      dsimp only [f]
      decide +kernel
    let σ := (Equiv.ofBijective f bij).trans π
    refine ⟨σ, Or.inl ?_⟩
    apply unit_square_rigidity (fun i => a (σ i)) (fun i => b (σ i))
    · intro i
      exact box (σ i)
    · intro i j k hij hik hjk
      exact competitor _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)
    · intro i
      constructor
      · have hl : (c (σ i) : ℝ) = X i := by
          change (x (f i) : ℝ) = X i
          rw [eq]
          fin_cases i
          · change ((2 : ℕ) : ℝ) = 2
            norm_num
          · change ((4 : ℕ) : ℝ) = 4
            norm_num
          · change ((0 : ℕ) : ℝ) = 0
            norm_num
          · change ((6 : ℕ) : ℝ) = 6
            norm_num
          · change ((2 : ℕ) : ℝ) = 2
            norm_num
          · change ((4 : ℕ) : ℝ) = 4
            norm_num
          · change ((0 : ℕ) : ℝ) = 0
            norm_num
          · change ((6 : ℕ) : ℝ) = 6
            norm_num
          · change ((3 : ℕ) : ℝ) = 3
            norm_num
          · change ((1 : ℕ) : ℝ) = 1
            norm_num
          · change ((5 : ℕ) : ℝ) = 5
            norm_num
        have t := hnear (σ i)
        rw [hl] at t
        exact t.trans (by norm_num)
      · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
        fin_cases i
        · change |b (π 3) - 0/9| ≤ 1/90
          change |90000 * b (π 3) - (((0 : ℕ) : ℝ))| ≤ 1000 at b3
          push_cast at b3
          obtain ⟨l,u⟩ := abs_le.mp b3
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 6) - 0/9| ≤ 1/90
          change |90000 * b (π 6) - (((0 : ℕ) : ℝ))| ≤ 1000 at b6
          push_cast at b6
          obtain ⟨l,u⟩ := abs_le.mp b6
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 0) - 2/9| ≤ 1/90
          change |90000 * b (π 0) - (((20000 : ℕ) : ℝ))| ≤ 1000 at b0
          push_cast at b0
          obtain ⟨l,u⟩ := abs_le.mp b0
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 9) - 2/9| ≤ 1/90
          change |90000 * b (π 9) - (((20000 : ℕ) : ℝ))| ≤ 1000 at b9
          push_cast at b9
          obtain ⟨l,u⟩ := abs_le.mp b9
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 4) - 4/9| ≤ 1/90
          change |90000 * b (π 4) - (((40000 : ℕ) : ℝ))| ≤ 1000 at b4
          push_cast at b4
          obtain ⟨l,u⟩ := abs_le.mp b4
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 7) - 4/9| ≤ 1/90
          change |90000 * b (π 7) - (((40000 : ℕ) : ℝ))| ≤ 1000 at b7
          push_cast at b7
          obtain ⟨l,u⟩ := abs_le.mp b7
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 1) - 6/9| ≤ 1/90
          change |90000 * b (π 1) - (((60000 : ℕ) : ℝ))| ≤ 1000 at b1
          push_cast at b1
          obtain ⟨l,u⟩ := abs_le.mp b1
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 10) - 6/9| ≤ 1/90
          change |90000 * b (π 10) - (((60000 : ℕ) : ℝ))| ≤ 1000 at b10
          push_cast at b10
          obtain ⟨l,u⟩ := abs_le.mp b10
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 5) - 7/9| ≤ 1/90
          change |90000 * b (π 5) - (((70000 : ℕ) : ℝ))| ≤ 1000 at b5
          push_cast at b5
          obtain ⟨l,u⟩ := abs_le.mp b5
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 2) - 9/9| ≤ 1/90
          change |90000 * b (π 2) - (((90000 : ℕ) : ℝ))| ≤ 1000 at b2
          push_cast at b2
          obtain ⟨l,u⟩ := abs_le.mp b2
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |b (π 8) - 9/9| ≤ 1/90
          change |90000 * b (π 8) - (((90000 : ℕ) : ℝ))| ≤ 1000 at b8
          push_cast at b8
          obtain ⟨l,u⟩ := abs_le.mp b8
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
  · let f : Fin 11 → Fin 11 := fun i => match i.val with | 0 => 4 | 1 => 7 | 2 => 1 | 3 => 10 | 4 => 3 | 5 => 6 | 6 => 0 | 7 => 9 | 8 => 5 | 9 => 2 | _ => 8
    have bij : Function.Bijective f := by
      unfold Function.Bijective Function.Injective Function.Surjective
      dsimp only [f]
      decide +kernel
    let σ := (Equiv.ofBijective f bij).trans π
    refine ⟨σ, Or.inr ?_⟩
    apply unit_square_rigidity (fun i => a (σ i)) (fun i => 1 - b (σ i))
    · intro i
      refine ⟨(box (σ i)).1, ?_⟩
      constructor <;> linarith only [(box (σ i)).2]
    · intro i j k hij hik hjk
      rw [reflected]
      exact competitor _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)
    · intro i
      constructor
      · have hl : (c (σ i) : ℝ) = X i := by
          change (x (f i) : ℝ) = X i
          rw [eq]
          fin_cases i
          · change ((2 : ℕ) : ℝ) = 2
            norm_num
          · change ((4 : ℕ) : ℝ) = 4
            norm_num
          · change ((0 : ℕ) : ℝ) = 0
            norm_num
          · change ((6 : ℕ) : ℝ) = 6
            norm_num
          · change ((2 : ℕ) : ℝ) = 2
            norm_num
          · change ((4 : ℕ) : ℝ) = 4
            norm_num
          · change ((0 : ℕ) : ℝ) = 0
            norm_num
          · change ((6 : ℕ) : ℝ) = 6
            norm_num
          · change ((3 : ℕ) : ℝ) = 3
            norm_num
          · change ((1 : ℕ) : ℝ) = 1
            norm_num
          · change ((5 : ℕ) : ℝ) = 5
            norm_num
        have t := hnear (σ i)
        rw [hl] at t
        exact t.trans (by norm_num)
      · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
        fin_cases i
        · change |1 - b (π 4) - 0/9| ≤ 1/90
          change |90000 * b (π 4) - (((90000 : ℕ) : ℝ))| ≤ 1000 at b4
          push_cast at b4
          obtain ⟨l,u⟩ := abs_le.mp b4
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 7) - 0/9| ≤ 1/90
          change |90000 * b (π 7) - (((90000 : ℕ) : ℝ))| ≤ 1000 at b7
          push_cast at b7
          obtain ⟨l,u⟩ := abs_le.mp b7
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 1) - 2/9| ≤ 1/90
          change |90000 * b (π 1) - (((70000 : ℕ) : ℝ))| ≤ 1000 at b1
          push_cast at b1
          obtain ⟨l,u⟩ := abs_le.mp b1
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 10) - 2/9| ≤ 1/90
          change |90000 * b (π 10) - (((70000 : ℕ) : ℝ))| ≤ 1000 at b10
          push_cast at b10
          obtain ⟨l,u⟩ := abs_le.mp b10
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 3) - 4/9| ≤ 1/90
          change |90000 * b (π 3) - (((50000 : ℕ) : ℝ))| ≤ 1000 at b3
          push_cast at b3
          obtain ⟨l,u⟩ := abs_le.mp b3
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 6) - 4/9| ≤ 1/90
          change |90000 * b (π 6) - (((50000 : ℕ) : ℝ))| ≤ 1000 at b6
          push_cast at b6
          obtain ⟨l,u⟩ := abs_le.mp b6
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 0) - 6/9| ≤ 1/90
          change |90000 * b (π 0) - (((30000 : ℕ) : ℝ))| ≤ 1000 at b0
          push_cast at b0
          obtain ⟨l,u⟩ := abs_le.mp b0
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 9) - 6/9| ≤ 1/90
          change |90000 * b (π 9) - (((30000 : ℕ) : ℝ))| ≤ 1000 at b9
          push_cast at b9
          obtain ⟨l,u⟩ := abs_le.mp b9
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 5) - 7/9| ≤ 1/90
          change |90000 * b (π 5) - (((20000 : ℕ) : ℝ))| ≤ 1000 at b5
          push_cast at b5
          obtain ⟨l,u⟩ := abs_le.mp b5
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 2) - 9/9| ≤ 1/90
          change |90000 * b (π 2) - (((0 : ℕ) : ℝ))| ≤ 1000 at b2
          push_cast at b2
          obtain ⟨l,u⟩ := abs_le.mp b2
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩
        · change |1 - b (π 8) - 9/9| ≤ 1/90
          change |90000 * b (π 8) - (((0 : ℕ) : ℝ))| ≤ 1000 at b8
          push_cast at b8
          obtain ⟨l,u⟩ := abs_le.mp b8
          exact abs_le.mpr ⟨by linarith only [u,l], by linarith only [u,l]⟩

#print axioms seven_strips

/-- At least one of the 165 unordered triangles has area at most 1/27. -/
theorem seven_strips_upper (a b : Fin 11 → ℝ)
    (box : ∀ i, (0 ≤ a i ∧ a i ≤ 1) ∧ (0 ≤ b i ∧ b i ≤ 1))
    (strips : ∀ i, ∃ c : ℕ, c ≤ 6 ∧ |a i - (c : ℝ)/6| ≤ 1/64800) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ area a b i j k ≤ 1/27 := by
  by_contra! h
  have hc : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1/27 ≤ area a b i j k :=
    fun i j k u v w => (h i j k u v w).le
  obtain ⟨σ, hσ⟩ := seven_strips a b box hc strips
  have t := h (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases hσ with e | e
  · unfold area at t
    rw [(e 0).1, (e 0).2, (e 1).1, (e 1).2, (e 2).1, (e 2).2] at t
    change 1/27 < |D (2/6) (0/9) (4/6) (0/9) (0/6) (2/9)| / 2 at t
    norm_num [D] at t
  · rw [← reflected a b] at t
    unfold area at t
    rw [(e 0).1, (e 0).2, (e 1).1, (e 1).2, (e 2).1, (e 2).2] at t
    change 1/27 < |D (2/6) (0/9) (4/6) (0/9) (0/6) (2/9)| / 2 at t
    norm_num [D] at t

#print axioms seven_strips_upper

end ProofAtlas500.Heilbronn.Seven
