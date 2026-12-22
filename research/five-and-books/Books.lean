import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! Vertex deletion for the extremal graphs in Erdős 600. Each edge is
represented in both directions. All counts are therefore ordered. -/
namespace Books
open Finset
variable {α : Type*} [DecidableEq α] (V : Finset α) (E : Finset (α × α))

def pages (x y : α) := V.filter fun z => (x,z) ∈ E ∧ (y,z) ∈ E

structure Valid (r : ℕ) : Prop where
  ends : ∀ x y, (x,y) ∈ E → x ∈ V ∧ y ∈ V ∧ x ≠ y
  symm : ∀ x y, (x,y) ∈ E → (y,x) ∈ E
  lower : ∀ x y, (x,y) ∈ E → (pages V E x y).Nonempty
  upper : ∀ x y, (x,y) ∈ E → (pages V E x y).card < r

def clean (v : α) := E.filter fun e =>
  e.1 ≠ v ∧ e.2 ≠ v ∧ ((pages V E e.1 e.2).erase v).Nonempty

def singles := E.filter fun e => (pages V E e.1 e.2).card = 1

variable {V E} {r : ℕ}

theorem survives (h : Valid V E r) (v : α) :
    Valid (V.erase v) (clean V E v) r := by
  constructor
  · intro x y hxy
    obtain ⟨he, hx, hy, _⟩ := mem_filter.mp hxy
    obtain ⟨ax, ay, ne⟩ := h.ends x y he
    exact ⟨mem_erase.mpr ⟨hx, ax⟩, mem_erase.mpr ⟨hy, ay⟩, ne⟩
  · intro x y hxy
    obtain ⟨he, hx, hy, z, hz⟩ := mem_filter.mp hxy
    obtain ⟨hn, hp⟩ := mem_erase.mp hz
    obtain ⟨az, xz, yz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h.symm _ _ he, hy, hx, z,
      mem_erase.mpr ⟨hn, mem_filter.mpr ⟨az, yz, xz⟩⟩⟩
  · intro x y hxy
    obtain ⟨he, hx, hy, z, hz⟩ := mem_filter.mp hxy
    obtain ⟨hn, hp⟩ := mem_erase.mp hz
    obtain ⟨az, xz, yz⟩ := mem_filter.mp hp
    obtain ⟨ax, ay, _⟩ := h.ends x y he
    refine ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hn, az⟩, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨xz, hx, hn, y, mem_erase.mpr ⟨hy,
        mem_filter.mpr ⟨ay, he, h.symm _ _ yz⟩⟩⟩
    · exact mem_filter.mpr ⟨yz, hy, hn, x, mem_erase.mpr ⟨hx,
        mem_filter.mpr ⟨ax, h.symm _ _ he, h.symm _ _ xz⟩⟩⟩
  · intro x y hxy
    refine lt_of_le_of_lt (card_le_card ?_) (h.upper x y (mem_filter.mp hxy).1)
    intro z hz
    obtain ⟨az, xz, yz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_erase.mp az).2, (mem_filter.mp xz).1, (mem_filter.mp yz).1⟩

private theorem count (h : Valid V E r) (x y : α) (he : (x,y) ∈ E) :
    (V.filter fun v => x ≠ v ∧ y ≠ v ∧ ((pages V E x y).erase v).Nonempty).card +
      2 + (if (pages V E x y).card = 1 then 1 else 0) = V.card := by
  obtain ⟨ax, ay, ne⟩ := h.ends x y he
  have a := card_erase_add_one ax
  have b := card_erase_add_one (mem_erase.mpr ⟨ne.symm, ay⟩ : y ∈ V.erase x)
  split
  next hs =>
    obtain ⟨z, hz⟩ := card_eq_one.mp hs
    have hp : z ∈ pages V E x y := by simp [hz]
    obtain ⟨az, xz, yz⟩ := mem_filter.mp hp
    have c := card_erase_add_one (show z ∈ (V.erase x).erase y from
      mem_erase.mpr ⟨(h.ends _ _ yz).2.2.symm, mem_erase.mpr ⟨(h.ends _ _ xz).2.2.symm, az⟩⟩)
    have eq : (V.filter fun v => x ≠ v ∧ y ≠ v ∧ ((pages V E x y).erase v).Nonempty) =
        ((V.erase x).erase y).erase z := by
      ext v
      rw [mem_filter]
      simp only [hz, Finset.Nonempty, mem_erase, mem_singleton]
      grind
    rw [eq]
    omega
  next hs =>
    have pos := card_pos.mpr (h.lower x y he)
    have good (v : α) : ((pages V E x y).erase v).Nonempty := by
      apply card_pos.mp
      have := pred_card_le_card_erase (s := pages V E x y) (a := v)
      omega
    have eq : (V.filter fun v => x ≠ v ∧ y ≠ v ∧ ((pages V E x y).erase v).Nonempty) =
        (V.erase x).erase y := by
      ext v
      simp only [mem_filter, good, mem_erase]
      grind
    rw [eq]
    omega

/-- Summed over deletions, only edges in one triangle pay the third loss. -/
theorem conservation (h : Valid V E r) :
    (∑ v ∈ V, (clean V E v).card) + 2 * E.card + (singles V E).card = V.card * E.card := by
  have t := sum_congr (s₁ := E) (s₂ := E) rfl (fun e he => count h e.1 e.2 he)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm E.card, card_filter] at t
  unfold clean singles
  simp only [card_filter]
  rw [sum_comm]
  exact t

#print axioms survives

/-- Any bound at the preceding order forces a minimum number of
single-triangle edges when the current graph has many edges. -/
theorem forced_singles (h : Valid V E r) (B : ℕ)
    (cap : ∀ W : Finset α, W.card + 1 = V.card →
      ∀ F, Valid W F r → F.card ≤ B) :
    V.card * E.card ≤ V.card * B + 2 * E.card + (singles V E).card := by
  have le : (∑ v ∈ V, (clean V E v).card) ≤ ∑ _v ∈ V, B :=
    sum_le_sum fun v hv => cap _ (card_erase_add_one hv) _ (survives h v)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at le
  rw [← conservation h]
  exact Nat.add_le_add_right (Nat.add_le_add_right le _) _

#print axioms forced_singles
#print axioms conservation
end Books
