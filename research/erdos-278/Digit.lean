import Spectrum

/-! Prime digit recursion for maximum congruence coverage. -/
namespace Erdos278.Digit
open Finset CongruenceCovering
open scoped Classical
noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {p L : ℕ}

def lower (p : ℕ) (n : ι → ℕ) (i : ι) := if p ∣ n i then n i / p else n i

def split (p : ℕ) (n : ι → ℕ) (B : β → ι → Prop) (c : ι → Fin p)
    (z : β × Fin p) (i : ι) : Prop := B z.1 i ∧ (p ∣ n i → c i = z.2)

def score (L : ℕ) (n : ι → ℕ) (B : β → ι → Prop) (a : ι → Fin L) : ℕ :=
  ∑ b, ∑ x : Fin L, if ∃ i, B b i ∧ x.val ≡ (a i).val [MOD n i] then 1 else 0

def code (p q : ℕ) (z : Fin p × Fin L) := q * z.1.val + p * z.2.val

lemma first {q : ℕ} (hq : p.Coprime q) {z w : Fin p × Fin L}
    (h : code p q z ≡ code p q w [MOD p]) : z.1 = w.1 := by
  unfold code at h
  rw [Nat.add_modulus_mul_modEq_iff, Nat.modEq_add_modulus_mul_iff] at h
  have e := Nat.ModEq.cancel_left_of_coprime hq h
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt z.1.isLt, Nat.mod_eq_of_lt w.1.isLt] using e

lemma digit {q m : ℕ} (hp : p.Prime) (hq : p.Coprime q) (hd : ¬p ∣ m → m ∣ q)
    (z w : Fin p × Fin L) :
    code p q z ≡ code p q w [MOD m] ↔
      (p ∣ m → w.1 = z.1) ∧ z.2.val ≡ w.2.val [MOD if p ∣ m then m / p else m] := by
  by_cases h : p ∣ m
  · rw [if_pos h]
    constructor
    · intro e
      have f := first hq (e.of_dvd h)
      refine ⟨fun _ => f.symm, ?_⟩
      unfold code at e
      rw [f] at e
      have k := Nat.ModEq.add_left_cancel' _ e
      exact Nat.ModEq.mul_left_cancel' hp.ne_zero (by rwa [Nat.mul_div_cancel' h])
    · rintro ⟨f, e⟩
      have k := e.mul_left' p
      rw [Nat.mul_div_cancel' h] at k
      unfold code
      rw [f h]
      exact k.add_left _
  · rw [if_neg h]
    have aux (z : Fin p × Fin L) : code p q z ≡ p * z.2.val [MOD m] := by
      have e : q ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (hd h)
      simpa [code] using (e.mul_right z.1.val).add_right (p * z.2.val)
    exact ⟨fun e => ⟨fun he => False.elim (h he), Nat.ModEq.cancel_left_of_coprime
      (hp.coprime_iff_not_dvd.mpr h).symm ((aux z).symm.trans (e.trans (aux w)))⟩,
      fun e => (aux z).trans ((e.2.mul_left p).trans (aux w).symm)⟩

theorem coordinates (hp : p.Prime) (hL : 0 < L) (n : ι → ℕ)
    (hd : ∀ i, n i ∣ p * L) :
    ∃ E : Fin p × Fin L ≃ Fin (p * L), ∀ z w i,
      (E z).val ≡ (E w).val [MOD n i] ↔
      (p ∣ n i → w.1 = z.1) ∧ z.2.val ≡ w.2.val [MOD lower p n i] := by
  let t := univ.filter fun i => ¬p ∣ n i
  let q := ∏ i ∈ t, n i
  have hq : p.Coprime q := Nat.coprime_prod_right_iff.mpr fun i hi =>
    hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  let f : Fin p × Fin L → Fin (p * L) := fun z =>
    ⟨code p q z % (p * L), Nat.mod_lt _ (Nat.mul_pos hp.pos hL)⟩
  have inj : Function.Injective f := by
    intro z w e
    have k : code p q z ≡ code p q w [MOD p * L] := congrArg Fin.val e
    have u := (digit hp hq (m := p * L) (fun h => (h (dvd_mul_right p L)).elim) z w).mp k
    refine Prod.ext (u.1 (dvd_mul_right p L)).symm (Fin.ext ?_)
    have v := u.2
    rw [if_pos (dvd_mul_right p L), Nat.mul_div_cancel_left _ hp.pos] at v
    simpa [Nat.ModEq, Nat.mod_eq_of_lt z.2.isLt, Nat.mod_eq_of_lt w.2.isLt] using v
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp⟩), ?_⟩
  intro z w i
  have aux (z : Fin p × Fin L) : (f z).val ≡ code p q z [MOD n i] :=
    (Nat.mod_modEq _ _).of_dvd (hd i)
  apply Iff.trans _ (digit hp hq (m := n i) (fun h =>
    dvd_prod_of_mem n (show i ∈ t from mem_filter.mpr ⟨mem_univ _, h⟩)) z w)
  exact ⟨fun e => (aux z).symm.trans (e.trans (aux w)),
    fun e => (aux z).trans (e.trans (aux w).symm)⟩

theorem transition (hp : p.Prime) (hL : 0 < L) (n : ι → ℕ)
    (hd : ∀ i, n i ∣ p * L) (B : β → ι → Prop) :
    ∃ E : Fin p × Fin L ≃ Fin (p * L), ∀ (c : ι → Fin p) (a : ι → Fin L),
      score (p * L) n B (fun i => E (c i, a i)) =
      score L (lower p n) (split p n B c) a := by
  obtain ⟨E, he⟩ := coordinates hp hL n hd
  refine ⟨E, fun c a => ?_⟩
  unfold score
  rw [Fintype.sum_prod_type (f := fun z : β × Fin p =>
    ∑ x : Fin L, if ∃ i, split p n B c z i ∧ x.val ≡ (a i).val [MOD lower p n i] then 1 else 0)]
  refine sum_congr rfl fun b _ => ?_
  rw [← Fintype.sum_prod_type]
  symm
  apply Fintype.sum_equiv E
  intro z
  simp only [he, split, and_assoc]

end
end Erdos278.Digit
