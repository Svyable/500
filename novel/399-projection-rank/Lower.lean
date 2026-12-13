import Projection
import Mathlib.Tactic.Ring

/-! A finite random-deletion argument using the classical nine-word
Körner–Marton inner code. All averages are sums of natural numbers. -/
namespace ProofAtlas500.Trifference
open Finset

abbrev Letter := Fin 9
private def inner (x : Letter) (j : Fin 4) : Fin 3 :=
  let a := x.val / 3
  let b := x.val % 3
  ⟨(match j.val with
    | 0 => a
    | 1 => b
    | 2 => a + b
    | _ => a + 2*b) % 3, Nat.mod_lt _ (by decide)⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem tetra : ∀ a b c : Letter, a ≠ b → a ≠ c → b ≠ c →
    ∃ j : Fin 4, inner a j ≠ inner b j ∧ inner a j ≠ inner c j ∧ inner b j ≠ inner c j := by
  decide +kernel

abbrev Triple (k : ℕ) := Fin k × Fin k × Fin k
def distinct {k : ℕ} (t : Triple k) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

instance {k : ℕ} (t : Triple k) : Decidable (distinct t) := by
  unfold distinct
  infer_instance

private def bad := (univ : Finset (Triple 9)).filter fun t => ¬ distinct t
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem bad_count : bad.card = 225 := by decide +kernel

variable {k m n : ℕ}
private abbrev Col (k : ℕ) := Fin k → Letter
private def lost (t : Triple k) := (univ : Finset (Col k)).filter fun f =>
  ¬distinct (k := 9) (f t.1, f t.2.1, f t.2.2)

private theorem lost_count (t : Triple k) (ht : distinct t) :
    (lost t).card * 81 ≤ Fintype.card (Col k) * 25 := by
  let V : Finset (Fin k) := {t.1,t.2.1,t.2.2}
  let W := univ \ V
  let enc : ↥(lost t) → ↥bad × (↥W → Letter) := fun f =>
    (⟨(f.val t.1, f.val t.2.1, f.val t.2.2),
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp f.property).2⟩⟩,fun i => f.val i.val)
  have inj : Function.Injective enc := by
    intro f g he
    have e := congrArg (fun p : ↥bad × (↥W → Letter) => p.1.val) he
    change (f.val t.1, f.val t.2.1, f.val t.2.2) =
      (g.val t.1, g.val t.2.1, g.val t.2.2) at e
    simp only [Prod.mk.injEq] at e
    apply Subtype.ext
    funext i
    by_cases h : i ∈ V
    · simp only [V, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact e.1
      · exact e.2.1
      · exact e.2.2
    · exact congrFun (congrArg Prod.snd he) ⟨i,mem_sdiff.mpr ⟨mem_univ _, h⟩⟩
  have hv : V.card = 3 := by
    rcases ht with ⟨ha,hb,hc⟩
    simp [V, ha,hb,hc]
  have hw : W.card + 3 = k := by
    rw [← hv, card_sdiff_add_card_eq_card (subset_univ V), card_univ, Fintype.card_fin]
  have h := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, bad_count,
    Letter, Fintype.card_fin] at h
  simp only [Col, Letter, Fintype.card_fun, Fintype.card_fin]
  conv_rhs => lhs; rhs; rw [← hw]
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ h).trans (by apply le_of_eq; ring)

private abbrev Table (m k : ℕ) := Fin m → Col k
private def fails (t : Triple k) (m : ℕ) : Finset (Table m k) :=
  Fintype.piFinset fun _ => lost t

private def triples (k : ℕ) := (univ : Finset (Triple k)).filter distinct

private def defects (f : Table m k) := (triples k).filter fun t => f ∈ fails t m

private theorem sample (h : 2 * k^2 * 25^m ≤ 81^m) :
    ∃ f : Table m k, 2 * (defects f).card ≤ k := by
  let Ω : Finset (Table m k) := univ
  have h1 (t) (ht : t ∈ triples k) : (fails t m).card * 81^m ≤ Ω.card * 25^m := by
    have hb := Nat.pow_le_pow_left (lost_count t (mem_filter.mp ht).2) m
    simp only [fails, Fintype.card_piFinset, prod_const, Ω, card_univ, Fintype.card_fin]
    rw [mul_pow, mul_pow] at hb
    rw [show Fintype.card (Table m k) = Fintype.card (Col k) ^ m by
      simp [Table]]
    exact hb
  have h2 : (∑ f ∈ Ω, (defects f).card) = ∑ t ∈ triples k, (fails t m).card := by
    simp only [defects, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← card_filter]; simp [Ω]
  have h3 : (triples k).card ≤ k^3 := by
    apply (card_filter_le ..).trans
    simp [Triple, pow_succ, mul_assoc]
  have hav : (∑ f ∈ Ω, 2 * (defects f).card) ≤ ∑ _f ∈ Ω, k := by
    rw [← mul_sum, h2, sum_const, smul_eq_mul]
    apply Nat.le_of_mul_le_mul_right _ (by exact Nat.pow_pos (by decide : 0 < 81) (n := m))
    rw [mul_assoc, sum_mul]
    calc
      _ ≤ 2 * ((triples k).card * (Ω.card * 25^m)) :=
        Nat.mul_le_mul_left _ (by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h1)
      _ ≤ 2 * (k^3 * (Ω.card * 25^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = Ω.card * k * (2 * k^2 * 25^m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le (show Ω.Nonempty from ⟨fun _ _ => 0,mem_univ _⟩) hav
  exact ⟨f,hf⟩

private def writeWord (f : Table m k) (x : Fin k) : Word n :=
  fun i => if h : i.val / 4 < m then
    inner (f ⟨i.val / 4,h⟩ x) ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ else 0

private theorem readWord (f : Table m k) (x : Fin k) (i : Fin m) (j : Fin 4)
    (hm : 4*m ≤ n) :
    writeWord (n := n) f x ⟨4*i.val + j.val,by omega⟩ = inner (f i x) j := by
  unfold writeWord
  simp only [dite_eq_left (show (4*i.val + j.val)/4 < m by omega)]
  have hi : (⟨(4*i.val + j.val)/4,by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
  have hj : (⟨(4*i.val + j.val)%4,by omega⟩ : Fin 4) = j := Fin.ext (by simp)
  rw [hi,hj]

/-- Finite Körner–Marton alteration with an explicit factor in the sample size. -/
theorem lower (hm : 4*m ≤ n) (hk : 6 ≤ k) (h : 2*k^2*25^m ≤ 81^m) :
    ∃ C : Finset (Word n), Trifferent C ∧ k ≤ 2*C.card := by
  obtain ⟨f,hf⟩ := sample h
  let B := univ \ (defects f).image Prod.fst
  have size : k ≤ 2*B.card := by
    have b := card_image_le (s := defects f) (f := Prod.fst)
    simp only [B, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let w : Fin k → Word n := writeWord f
  have good (x : Fin k) (hx : x ∈ B) (y z : Fin k) (hxy : x ≠ y) (hxz : x ≠ z)
      (hyz : y ≠ z) : ∃ i, w x i ≠ w y i ∧ w x i ≠ w z i ∧ w y i ≠ w z i := by
    have hi : ∃ i, distinct (k := 9) (f i x, f i y, f i z) := by
      by_contra! he
      apply (mem_sdiff.mp hx).2
      refine mem_image.mpr ⟨(x,y,z), mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _, hxy,hxz,hyz⟩, ?_⟩, rfl⟩
      exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,he i⟩
    obtain ⟨i,hab,hac,hbc⟩ := hi
    obtain ⟨j,hj⟩ := tetra (f i x) (f i y) (f i z) hab hac hbc
    refine ⟨⟨4*i.val + j.val, by omega⟩, ?_⟩
    unfold w
    simp only [readWord f _ i j hm]
    exact hj
  have inj : Set.InjOn w B := by
    intro a ha b _ e
    by_contra ne
    have hz : ¬ B ⊆ {a,b} := fun hs => by
      have := (card_le_card hs).trans card_le_two
      omega
    obtain ⟨z,_,hz⟩ := not_subset.mp hz
    simp only [mem_insert,mem_singleton,not_or] at hz
    obtain ⟨i,hi,_⟩ := good a ha b z ne (Ne.symm hz.1) (Ne.symm hz.2)
    exact hi (congrFun e i)
  refine ⟨B.image w, ?_, by rwa [card_image_of_injOn inj]⟩
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  exact good a ha b c (mt (congrArg w) hxy) (mt (congrArg w) hxz) (mt (congrArg w) hyz)

#print axioms lower
end ProofAtlas500.Trifference
