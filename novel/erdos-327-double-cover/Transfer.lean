import Mathlib

/-! Transfer a family of double-cover matching witnesses to a bound on a finite interval. -/
namespace SmoothTransfer
open Finset

def rough (D n : ℕ) := (Icc 1 n).filter (Nat.Coprime D)

theorem blocks (D n : ℕ) : n * D.totient ≤ (rough D (n * D)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    let t := (Ico (1+n*D) (1+n*D+D)).filter (Nat.Coprime D)
    have ht : t.card = D.totient := Nat.filter_coprime_Ico_eq_totient D _
    have hd : Disjoint (rough D (n*D)) t := by
      rw [disjoint_left]
      simp only [rough,t,mem_filter,mem_Icc,mem_Ico]
      intro x hx ht'
      omega
    have hs : rough D (n*D) ∪ t ⊆ rough D ((n+1)*D) := by
      intro x hx
      simp only [rough,t,mem_union,mem_filter,mem_Icc,mem_Ico,Nat.succ_mul] at hx ⊢
      rcases hx with h | h <;> exact ⟨by omega,h.2⟩
    have := card_le_card hs
    rw [card_union_of_disjoint hd, ht] at this
    rw [Nat.succ_mul]
    omega

def smooth (D x : ℕ) := ∃ r : ℕ, x ∣ D ^ r

theorem unique_part {D m n x y : ℕ} (hm : D.Coprime m)
    (hn : D.Coprime n) (hx : smooth D x) (hy : smooth D y)
    (he : m*x = n*y) : m = n := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  apply Nat.dvd_antisymm
  · have h := Nat.Coprime.of_dvd_right hj (hm.symm.pow_right j)
    exact h.dvd_of_dvd_mul_right (show m ∣ n*y by rw [← he]; exact dvd_mul_right _ _)
  · have h := Nat.Coprime.of_dvd_right hi (hn.symm.pow_right i)
    exact h.dvd_of_dvd_mul_right (show n ∣ m*x by rw [he]; exact dvd_mul_right _ _)

def IsMatching (k D T : ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (E : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (E : Set (ℕ × ℕ)) ∧
  ∀ e ∈ E, e.1 ∈ Icc 1 T ∧ e.2 ∈ Icc 1 T ∧ smooth D e.1 ∧ smooth D e.2 ∧
    e.1 ≠ e.2 ∧ e.1 + e.2 ∣ k * e.1 * e.2

open scoped Classical
noncomputable def gaps (D N m : ℕ) (A : Finset ℕ) :=
  (Icc 1 N \ A).filter fun z => ∃ s : ℕ, smooth D s ∧ z = m*s

theorem charge {k D N m : ℕ} {A : Finset ℕ} (hm : 0 < m)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y)
    {E : Finset (ℕ × ℕ)} (h : IsMatching k D (N/m) E) :
    E.card ≤ 2 * (gaps D N m A).card := by
  classical
  let f (e : ℕ × ℕ) := if m*e.1 ∈ A then (true,m*e.2) else (false,m*e.1)
  have mem {s : ℕ} (hs : s ∈ Icc 1 (N/m)) (hsm : smooth D s) (hn : m*s ∉ A) :
      m*s ∈ gaps D N m A := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hs
    have hle := (Nat.le_div_iff_mul_le hm).mp hu
    rw [mul_comm] at hle
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hl,hle⟩,hn⟩,
      s,hsm,rfl⟩
  have sub : E.image f ⊆ (univ : Finset Bool) ×ˢ gaps D N m A := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2,h3,h4,hne,t,ht⟩ := h.2.2 e he
    unfold f
    split
    · rename_i hx
      refine mem_product.mpr ⟨mem_univ _,mem h2 h4 ?_⟩
      intro hy
      apply ha _ hx _ hy (fun eq => hne (Nat.eq_of_mul_eq_mul_left hm eq))
      refine ⟨m*t,?_⟩
      rw [← Nat.left_distrib]
      calc
        _ = m*m*(k*e.1*e.2) := by ac_rfl
        _ = _ := by rw [ht]; ac_rfl
    · exact mem_product.mpr ⟨mem_univ _,mem h1 h3 (by assumption)⟩
  have inj : Set.InjOn f (E : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    unfold f at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he
    · exact h.2.1 hx hy (Nat.eq_of_mul_eq_mul_left hm he.2)
    · cases he.1
    · cases he.1
    · exact h.1 hx hy (Nat.eq_of_mul_eq_mul_left hm he.2)
  have hh := card_le_card sub
  rw [card_image_of_injOn inj, card_product] at hh
  simpa using hh

theorem transfer {f k D N : ℕ} {A : Finset ℕ} (hs : A ⊆ Icc 1 N)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y)
    {ι : Type} (I : Finset ι) (b : ι → ℕ) (hb : ∀ i ∈ I, 0 < b i)
    (cert : ∀ M (B : Finset ℕ), (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ x + y ∣ k*x*y) →
      ∀ m : ℕ, 0 < m → (I.filter fun i => b i ≤ M/m).card ≤ f * (gaps D M m B).card) :
    ∑ i ∈ I, (N / b i / D) * D.totient ≤ f * (N - A.card) := by
  classical
  let R := rough D N
  let G (m : ℕ) := gaps D N m A
  have dis : (R : Set ℕ).PairwiseDisjoint G := by
    intro m hm n hn hne
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,ex⟩ := (mem_filter.mp hz).2
    obtain ⟨y,hy,ey⟩ := (mem_filter.mp hw).2
    exact hne (unique_part (mem_filter.mp hm).2 (mem_filter.mp hn).2 hx hy (ex.symm.trans ey))
  have sub : R.biUnion G ⊆ Icc 1 N \ A := by
    intro z hz
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hm).1
  have bound := card_le_card sub
  rw [card_biUnion dis, card_sdiff_of_subset hs, Nat.card_Icc] at bound
  simp only [Nat.add_sub_cancel] at bound
  calc
    _ ≤ ∑ i ∈ I, (R.filter fun m => b i ≤ N / m).card := by
      refine sum_le_sum fun i hi => (blocks D (N / b i / D)).trans (card_le_card ?_)
      intro m hm
      obtain ⟨hmi,hcop⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp hmi
      have hmb := hu.trans (Nat.div_mul_le_self (N / b i) D)
      have hmul := (Nat.le_div_iff_mul_le (hb i hi)).mp hmb
      rw [mul_comm] at hmul
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨hl,hmb.trans (Nat.div_le_self _ _)⟩,hcop⟩,(Nat.le_div_iff_mul_le hl).mpr hmul⟩
    _ = ∑ m ∈ R, (I.filter fun i => b i ≤ N / m).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ m ∈ R, f * (G m).card := by
      refine sum_le_sum fun m hm => ?_
      exact cert N A ha m (mem_Icc.mp (mem_filter.mp hm).1).1
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ bound

/-- Integer rounding with an explicit, N-independent error term. -/
theorem weighted {f k D N : ℕ} {A : Finset ℕ} (hs : A ⊆ Icc 1 N)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y)
    {ι : Type} (I : Finset ι) (b : ι → ℕ) (hb : ∀ i ∈ I, 0 < b i)
    (cert : ∀ M (B : Finset ℕ), (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ x + y ∣ k*x*y) →
      ∀ m : ℕ, 0 < m → (I.filter fun i => b i ≤ M/m).card ≤ f * (gaps D M m B).card)
    (hd : 0 < D) (U : ℕ) (w : ι → ℕ) (hw : ∀ i ∈ I, b i * w i ≤ U) :
    N * (∑ i ∈ I, w i) * D.totient ≤
      (f * (N - A.card) + I.card * D.totient) * (D * U) := by
  have ht := transfer hs ha I b hb cert
  calc
    _ ≤ ∑ i ∈ I, ((N / b i / D) * D.totient + D.totient) * (D * U) := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [Nat.div_div_eq_div_mul]
      let q := N / (b i * D)
      calc
        _ ≤ b i * D * (q + 1) * w i * D.totient :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.lt_mul_div_succ N (Nat.mul_pos (hb i hi) hd)).le)
        _ = (q * D.totient + D.totient) * (D * (b i * w i)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D (hw i hi))
    _ ≤ _ := by
      rw [← sum_mul, sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ht _)

/-- If the weight beats the desired cutoff by even one integer unit,
the fixed rounding loss is absorbed for all sufficiently large N. -/
theorem eventualOfCharges {f k D : ℕ}
    {ι : Type} (I : Finset ι) (b : ι → ℕ) (hb : ∀ i ∈ I, 0 < b i)
    (cert : ∀ M (B : Finset ℕ), (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ x + y ∣ k*x*y) →
      ∀ m : ℕ, 0 < m → (I.filter fun i => b i ≤ M/m).card ≤ f * (gaps D M m B).card)
    (hd : 0 < D) (U : ℕ) (w : ι → ℕ) (hw : ∀ i ∈ I, b i * w i ≤ U)
    (p : ℕ) (hp : p ≤ 1000000)
    (margin : f * (1000000 - p) * (D * U) < 1000000 * D.totient * (∑ i ∈ I, w i)) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y) →
      1000000 * A.card < p * N := by
  refine ⟨1000000 * (I.card * D.totient) * (D * U) + 1, ?_⟩
  intro N hn A hs ha
  have h := weighted hs ha I b hb cert hd U w hw
  have hsize : A.card ≤ N := by simpa using card_le_card hs
  have hx : f * (1000000 - p) * (D * U) + 1 ≤
      1000000 * D.totient * (∑ i ∈ I, w i) := margin
  have hN : 1000000 * (I.card * D.totient) * (D * U) < N := hn
  by_contra! bad
  have h₁ := Nat.mul_le_mul_left N hx
  have h₂ := Nat.mul_le_mul_left 1000000 h
  have h₃ := Nat.mul_le_mul_right (f * (D * U)) bad
  have h₄ := congrArg (fun t : ℕ => t * (f * N * (D * U))) (Nat.sub_add_cancel hp)
  have h₅ := congrArg (fun t : ℕ => t * (1000000 * f * (D * U))) (Nat.sub_add_cancel hsize)
  linarith only [hN, h₁, h₂, h₃, h₄, h₅]

theorem eventual {k D : ℕ}
    {ι : Type} (I : Finset ι) (b : ι → ℕ) (hb : ∀ i ∈ I, 0 < b i)
    (cert : ∀ T, ∃ E, IsMatching k D T E ∧ (I.filter fun i => b i ≤ T).card ≤ E.card)
    (hd : 0 < D) (U : ℕ) (w : ι → ℕ) (hw : ∀ i ∈ I, b i * w i ≤ U)
    (p : ℕ) (hp : p ≤ 1000000)
    (margin : 2 * (1000000 - p) * (D * U) < 1000000 * D.totient * (∑ i ∈ I, w i)) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x + y ∣ k*x*y) →
      1000000 * A.card < p * N := by
  refine eventualOfCharges (f := 2) I b hb ?_ hd U w hw p hp margin
  intro M B ha m hm
  obtain ⟨E,hE,hc⟩ := cert (M/m)
  exact hc.trans (charge hm ha hE)

#print axioms eventual
#print axioms weighted
#print axioms transfer
end SmoothTransfer

