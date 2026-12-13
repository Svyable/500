module

public import Regular
public import Construction

@[expose] public section

/-! A limitation of constructions using nine-word inner blocks.
The two-part private projection argument works for arbitrary alphabets. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical

variable {n : ℕ} {C : Finset (W n)}

/-- Every word is unique in at least one half. Each coordinate must be
determined by one of the two labels. -/
theorem split_cap {α β : Type} [Fintype α] [Fintype β]
    (hc : Trifferent C) (f : W n → α) (g : W n → β)
    (cover : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, f x = f y → g x = g z →
      ∀ i, x i = y i ∨ x i = z i) :
    C.card ≤ Fintype.card α + Fintype.card β := by
  let U := C.filter fun x => ∀ y ∈ C, f x = f y → x = y
  have sub := show U ⊆ C from filter_subset _ _
  have left : U.card ≤ Fintype.card α := by
    apply card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _)
    intro x hx y hy e
    exact (mem_filter.mp hx).2 y (sub hy) e
  have right : (C \ U).card ≤ Fintype.card β := by
    apply card_le_card_of_injOn g (t := univ) (fun _ _ => mem_univ _)
    intro x hx z hz e
    obtain ⟨mx,nu⟩ := mem_sdiff.mp hx
    have mz := (mem_sdiff.mp hz).1
    have miss : ¬ ∀ y ∈ C, f x = f y → x = y := fun h => nu (mem_filter.mpr ⟨mx,h⟩)
    push Not at miss
    obtain ⟨y,my,hf,xy⟩ := miss
    have c := cover x mx y my z mz hf e
    by_contra xz
    have yz : y ≠ z := by
      intro a
      exact xz (funext fun i => (c i).elim (fun b => b.trans (congrFun a i)) id)
    obtain ⟨i,r⟩ := hc x mx y my z mz xy xz yz
    exact (c i).elim r.1 r.2.1
  rw [card_sdiff_of_subset sub] at right
  omega

namespace Construction
variable {m : ℕ}

theorem pool_ceiling {B : Finset (W (4*m))} (h : Trifferent B) (sub : B ⊆ pool m) :
    B.card ≤ 9^(m/2) + 9^(m-m/2) := by
  let S := (univ : Finset (Fin m))
  obtain ⟨I,_,sz⟩ := exists_subset_card_eq (s := S) (n := m/2) (by simp [S]; omega)
  have lift (x : W (4*m)) : ∃ y : Row m, x ∈ B → encode y = x := by
    by_cases mx : x ∈ B
    · obtain ⟨y,_,hy⟩ := mem_image.mp (sub mx)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨fun _ => 0,by simp [mx]⟩
  choose row good using lift
  let f := fun x (i : I) => row x i.val
  let g := fun x (i : ↥Iᶜ) => row x i.val
  have e : Fintype.card (↥I → L) + Fintype.card (↥Iᶜ → L) = 9^(m/2) + 9^(m-m/2) := by
    simp [L,sz]
  rw [← e]
  apply split_cap h f g
  intro x mx y my z mz hf hg k
  obtain ⟨⟨i,j⟩,rfl⟩ := (index m).surjective k
  rw [← good x mx,← good y my,← good z mz,at_digit,at_digit,at_digit]
  by_cases hi : i ∈ I
  · exact Or.inl (congrArg (fun v => digit v j) (congrFun hf ⟨i,hi⟩))
  · exact Or.inr (congrArg (fun v => digit v j) (congrFun hg ⟨i,mem_compl.mpr hi⟩))

theorem pool_gap {B : Finset (W (4*m))} (h : Trifferent B) (sub : B ⊆ pool m) :
    B.card ≤ 4 * 3^m := by
  apply (pool_ceiling h sub).trans
  rw [show (9:ℕ) = 3^2 by decide,← pow_mul,← pow_mul]
  have a := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2*(m/2) ≤ m by omega)
  have b := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2*(m-m/2) ≤ m+1 by omega)
  rw [pow_succ] at b
  omega

theorem no_balance {B : Finset (W (4*m))} (pos : 0 < m) (ne : B.Nonempty) (sub : B ⊆ pool m) :
    ¬ Balanced B := by
  intro bal
  let i : Fin m := ⟨0,pos⟩
  let f := fun j => index m (i,j)
  have inj : Function.Injective f := fun _ _ e => (Prod.mk.inj ((index m).injective e)).2
  let z : W 4 := fun _ => 1
  have miss : ∀ a : L, ¬ ∀ j, digit a j = 1 := by decide +kernel
  have empty : countAt B f z = 0 := by
    rw [countAt,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨mx,hz⟩ := mem_filter.mp hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp (sub mx)
    exact miss (a i) fun j => by simpa [f,z] using congrFun hz j
  have e := (bal f inj z).1
  have := card_pos.mpr ne
  omega

end Construction
end Contact399
