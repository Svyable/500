module

public import Mathlib.Tactic
set_option warningAsError true

@[expose] public section

namespace TrifferenceShortening

abbrev Word (n : Nat) := Option (Fin n) → Fin 3

def rainbow (x y z : Fin 3) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z

def triffers {ι : Type} (a b c : ι → Fin 3) : Prop :=
  ∃ i : ι, rainbow (a i) (b i) (c i)

/-- The code property is genuinely 3-wise, not a pairwise-distance condition. -/
def trifferentFamily {ι : Type} (C : (ι → Fin 3) → Prop) : Prop :=
  ∀ a b c, C a → C b → C c →
    a ≠ b → a ≠ c → b ≠ c → triffers a b c

def project {n : Nat} (a : Word n) : Fin n → Fin 3 :=
  fun i => a (some i)

def shortened {n : Nat} (C : Word n → Prop) (forbidden : Fin 3) :
    (Fin n → Fin 3) → Prop :=
  fun v => ∃ a, C a ∧ a none ≠ forbidden ∧ project a = v

/-- Three values drawn from the other two symbols cannot be a rainbow. -/
private theorem no_rainbow_avoiding :
    ∀ forbidden x y z : Fin 3,
      x ≠ forbidden → y ≠ forbidden → z ≠ forbidden →
        ¬ rainbow x y z := by
  intro forbidden x y z hx hy hz h
  rcases h with ⟨hxy, hxz, hyz⟩
  omega

/-- A triple avoiding one symbol in the deleted coordinate
must have its rainbow witness in a retained coordinate. -/
theorem kept_triple_witness {n : Nat} (forbidden : Fin 3)
    (a b c : Word n)
    (ha : a none ≠ forbidden)
    (hb : b none ≠ forbidden)
    (hc : c none ≠ forbidden)
    (ht : triffers a b c) :
    triffers (project a) (project b) (project c) := by
  obtain ⟨i, hi⟩ := ht
  cases i with
  | none =>
      exact False.elim ((no_rainbow_avoiding forbidden _ _ _ ha hb hc) hi)
  | some j =>
      exact ⟨j, hi⟩

/-- The complete *set-theoretic* shortening bridge: remove the
forbidden symbol and then erase that coordinate. Every triple of
different projected words is still trifferent. -/
theorem shortened_trifferent {n : Nat}
    (C : Word n → Prop) (forbidden : Fin 3)
    (hC : trifferentFamily C) :
    trifferentFamily (shortened C forbidden) := by
  intro x y z hx hy hz hxy hxz hyz
  obtain ⟨a, ha, hka, hxa⟩ := hx
  obtain ⟨b, hb, hkb, hyb⟩ := hy
  obtain ⟨c, hc, hkc, hzc⟩ := hz
  have hab : a ≠ b := by
    intro eq
    apply hxy
    calc x = project a := hxa.symm
      _ = project b := by rw [eq]
      _ = y := hyb
  have hac : a ≠ c := by
    intro eq
    apply hxz
    calc x = project a := hxa.symm
      _ = project c := by rw [eq]
      _ = z := hzc
  have hbc : b ≠ c := by
    intro eq
    apply hyz
    calc y = project b := hyb.symm
      _ = project c := by rw [eq]
      _ = z := hzc
  obtain ⟨i, hi⟩ :=
    kept_triple_witness forbidden a b c hka hkb hkc
      (hC a b c ha hb hc hab hac hbc)
  exact ⟨i, by simpa only [← hxa, ← hyb, ← hzc] using hi⟩

/-- Three kept *distinct* words project to three distinct words.
This is the missing injection gate in the usual shortening count. -/
theorem kept_three_project_distinct {n : Nat}
    (C : Word n → Prop) (forbidden : Fin 3)
    (hC : trifferentFamily C)
    (a b c : Word n)
    (ha : C a) (hb : C b) (hc : C c)
    (hka : a none ≠ forbidden)
    (hkb : b none ≠ forbidden)
    (hkc : c none ≠ forbidden)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    project a ≠ project b ∧ project a ≠ project c ∧
      project b ≠ project c := by
  obtain ⟨i, h⟩ := kept_triple_witness forbidden a b c hka hkb hkc
    (hC a b c ha hb hc hab hac hbc)
  rcases h with ⟨hab', hac', hbc'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e
    exact hab' (congrFun e i)
  · intro e
    exact hac' (congrFun e i)
  · intro e
    exact hbc' (congrFun e i)

/-- For a kept family with at least three elements, the projection is
injective on the retained set. Without the third-word assumption this
statement is false. -/
theorem kept_projection_injective {n : Nat}
    (C : Word n → Prop) (forbidden : Fin 3)
    (hC : trifferentFamily C)
    (hthird : ∀ a b, C a → a none ≠ forbidden →
      C b → b none ≠ forbidden → a ≠ b →
      ∃ c, C c ∧ c none ≠ forbidden ∧ c ≠ a ∧ c ≠ b)
    (a b : Word n)
    (ha : C a) (hka : a none ≠ forbidden)
    (hb : C b) (hkb : b none ≠ forbidden)
    (he : project a = project b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · obtain ⟨c, hc, hkc, hca, hcb⟩ := hthird a b ha hka hb hkb hab
    exact False.elim ((kept_three_project_distinct C forbidden hC a b c
      ha hb hc hka hkb hkc hab hca.symm hcb.symm).1 he)


/-- A precise boundary case: after deleting one coordinate, two distinct
retained words may collapse. For two-word codes the trifference predicate
is vacuous, so no cardinality-preserving projection theorem can omit
the third-word hypothesis. -/
theorem two_kept_words_can_collapse :
    ∃ a b : Word 0,
      a ≠ b ∧ a none ≠ (2 : Fin 3) ∧ b none ≠ (2 : Fin 3) ∧
        project a = project b := by
  refine ⟨(fun _ => 0), (fun _ => 1), ?_, by decide, by decide, ?_⟩
  · intro h
    have h0 := congrFun h none
    exact (by decide : (0 : Fin 3) ≠ 1) h0
  · funext i
    exact Fin.elim0 i

#print axioms TrifferenceShortening.two_kept_words_can_collapse

end TrifferenceShortening

#print axioms TrifferenceShortening.shortened_trifferent
#print axioms TrifferenceShortening.kept_three_project_distinct
#print axioms TrifferenceShortening.kept_projection_injective

namespace TrifferenceShortening

open Finset BigOperators

/-- Each kept word contributes twice across the three symbol deletions.
A projection collision can occur only when at most two words are kept. -/
theorem finite_card_shortening {n M : Nat} (hM : 2 ≤ M)
    (C : Finset (Word n)) (hC : trifferentFamily (· ∈ C))
    (bound : ∀ D : Finset (Fin n → Fin 3), trifferentFamily (· ∈ D) → D.card ≤ M) :
    2 * C.card ≤ 3 * M := by
  classical
  let kept (v : Fin 3) := C.filter fun w => w none ≠ v
  have hcount (v : Fin 3) : (kept v).card ≤ M := by
    by_cases hsmall : (kept v).card ≤ 2
    · exact hsmall.trans hM
    have hthird : ∀ a b, a ∈ C → a none ≠ v →
        b ∈ C → b none ≠ v → a ≠ b →
        ∃ c, c ∈ C ∧ c none ≠ v ∧ c ≠ a ∧ c ≠ b := by
      intro a b _ _ _ _ hab
      have hlt : ({a, b} : Finset (Word n)).card < (kept v).card := by
        rw [Finset.card_pair hab]
        omega
      obtain ⟨c, hc, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hmem := Finset.mem_filter.mp hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact ⟨c, hmem.1, hmem.2, hn.1, hn.2⟩
    have hinj : Set.InjOn (@project n) (↑(kept v) : Set (Word n)) := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.mp (show a ∈ kept v from ha)
      have hb' := Finset.mem_filter.mp (show b ∈ kept v from hb)
      exact kept_projection_injective (· ∈ C) v hC hthird a b
        ha'.1 ha'.2 hb'.1 hb'.2 hab
    rw [← Finset.card_image_of_injOn hinj]
    apply bound
    have heq : (fun a => a ∈ (kept v).image project) = shortened (· ∈ C) v := by
      funext a
      apply propext
      simp only [Finset.mem_image, kept, Finset.mem_filter, shortened]
      constructor
      · rintro ⟨w, ⟨hw, hv⟩, rfl⟩
        exact ⟨w, hw, hv, rfl⟩
      · rintro ⟨w, hw, hv, rfl⟩
        exact ⟨w, ⟨hw, hv⟩, rfl⟩
    rw [heq]
    exact shortened_trifferent (· ∈ C) v hC
  have hsum : (∑ v : Fin 3, (kept v).card) = 2 * C.card := by
    unfold kept
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have each (w : Word n) : (∑ v : Fin 3, if w none ≠ v then 1 else 0 : ℕ) = 2 := by
      generalize w none = k
      fin_cases k <;> decide
    simp only [each, Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_comm _ _
  calc
    2 * C.card = ∑ v : Fin 3, (kept v).card := hsum.symm
    _ ≤ ∑ _ : Fin 3, M := Finset.sum_le_sum fun v _ => hcount v
    _ = 3 * M := by simp

end TrifferenceShortening

#print axioms TrifferenceShortening.finite_card_shortening
