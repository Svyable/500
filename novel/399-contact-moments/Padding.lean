module

public import Strength

@[expose] public section

/-! Embed the first space with a quarter of the coordinates identically
zero, then fill all four-coordinate patterns in the larger space. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open ProofAtlas500.Trifference (supp)
open scoped Classical
variable {n m t : ℕ}

def pad (n : ℕ) (x : W m) : W n :=
  fun j => if h : j.val < m then x ⟨j.val,h⟩ else 0

theorem at_pad (h : m ≤ n) (x : W m) (i : Fin m) :
    pad n x (Fin.castLE h i) = x i := by simp [pad]

theorem pad_inj (h : m ≤ n) : Function.Injective (pad (m := m) n) := by
  intro x y e
  exact funext fun i => by simpa only [at_pad] using congrFun e (Fin.castLE h i)

theorem pad_zero : pad n (0 : W m) = 0 := by funext i; simp [pad]
theorem pad_sub (x y : W m) : pad n (x-y) = pad n x - pad n y := by
  funext i
  simp only [Pi.sub_apply,pad]
  split <;> simp

theorem pad_weight (h : m ≤ n) (x : W m) :
    (supp (pad n x) 0).card = (supp x 0).card := by
  have e : supp (pad n x) 0 = (supp x 0).image (Fin.castLE h) := by
    ext j
    constructor
    · intro mj
      have ne := (mem_filter.mp mj).2
      by_cases k : j.val < m
      · refine mem_image.mpr ⟨⟨j.val,k⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        simpa only [pad,dite_eq_left k,Pi.zero_apply] using ne
      · simp [pad,k] at ne
    intro mj
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mj
    exact mem_filter.mpr ⟨mem_univ _,by rw [at_pad]; exact (mem_filter.mp mi).2⟩
  rw [e,card_image_of_injective _ (f := Fin.castLE h) (fun i j eq => Fin.ext (congrArg (fun x : Fin n => x.val) eq))]

theorem middle_space (ht : 9 ≤ t) (len : n = 8400*t) :
    ∃ H : Finset (W n), Space H ∧ Band (Middle n) H ∧ H.card = 3^t := by
  obtain ⟨D,s,b,c⟩ := initial ht (show 6300*t = 6300*t from rfl) t le_rfl
  have le : 6300*t ≤ n := by omega
  refine ⟨D.image (pad n),⟨mem_image.mpr ⟨0,s.zero,pad_zero⟩,?_⟩,?_,?_⟩
  · intro x y mx my
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mx
    obtain ⟨d,md,rfl⟩ := mem_image.mp my
    exact mem_image.mpr ⟨a-d,s.sub ma md,pad_sub a d⟩
  · intro x mx ne
    obtain ⟨a,ma,rfl⟩ := mem_image.mp mx
    have h := b _ ma (fun e => ne (e ▸ pad_zero))
    have := complementary (pad n a) 0
    have := complementary a 0
    have := pad_weight le a
    unfold Narrow zeros at h
    unfold Middle zeros
    omega
  rw [card_image_of_injective _ (pad_inj le),c]

theorem paired_spaces (ht : 40000 ≤ t) (len : n = 8400*t) :
    ∃ B H : Finset (W n), H ⊆ B ∧ Space H ∧ Band (Middle n) H ∧ H.card = 3^t ∧
      Space B ∧ Band (Wide n) B ∧ B.card = 9^t ∧ Full B := by
  obtain ⟨H,s,b,c⟩ := middle_space (by omega) len
  have w : Band (Wide n) H := by
    intro x m ne
    have h := b x m ne
    unfold Middle at h
    unfold Wide
    omega
  obtain ⟨B,sub,rest⟩ := complete ht len s w c
  exact ⟨B,H,sub,s,b,c,rest⟩

end Contact399.Linear
