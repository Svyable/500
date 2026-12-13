module

public import Reflections

@[expose] public section

/-! In the example, a second edge occurs on an exponentially small
fraction of the masks compatible with any fixed middle edge. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open ProofAtlas500.Trifference (supp)
open scoped Classical
variable {n t : ℕ} {B : Finset (W n)} {x y u v q : W n}

def extra (x y u v : W n) := agreements x y ∩ supp u v

theorem spread (s : Space B) (w : Band (Wide n) B)
    (mx : x ∈ B) (my : y ∈ B) (mu : u ∈ B) (mv : v ∈ B)
    (m : Middle n (agreements x y).card) (p : Middle n (agreements u v).card)
    (ux : u ≠ x) (vx : v ≠ x) (e : q ∈ partners x y) (f : q ∈ partners u v) :
    9*n < 100*(extra x y u v).card := by
  have ne : u ≠ v := by
    intro eq
    subst v
    simp [Middle,agreements] at p
    omega
  obtain ⟨i,j,k⟩ := isolate (tri s w) mu mv ne f mx ux.symm vx.symm
  have a : x i = y i := (mem_filter.mp j).2.symm.trans ((compatible.mp e i).mp (mem_filter.mp j).2)
  have b : u i ≠ v i := fun t => k (mem_filter.mpr ⟨mem_univ _,t⟩)
  let d := x-y
  let g := u-v
  have di : d i = 0 := sub_eq_zero.mpr a
  have gi : g i ≠ 0 := sub_ne_zero.mpr b
  have d1 : d+g ≠ 0 := by intro h; exact gi (by simpa [di] using congrFun h i)
  have d2 : d-g ≠ 0 := by intro h; exact gi (by simpa [di] using congrFun h i)
  have h := (spaced s w (s.add (s.sub mx my) (s.sub mu mv)) s.zero d1).1
  have l := (spaced s w (s.sub (s.sub mx my) (s.sub mu mv)) s.zero d2).1
  have count : (supp (d+g) 0).card + (supp (d-g) 0).card + (supp u v).card =
      2 * (supp x y).card + 3 * (extra x y u v).card := by
    have eq : extra x y u v = univ.filter fun j => x j = y j ∧ u j ≠ v j := by
      ext; simp [extra,agreements,supp]
    rw [eq]
    simp only [supp,card_filter,← sum_add_distrib,mul_sum,d,g,Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
    apply sum_congr rfl
    intro r _
    exact (show ∀ a b c d : Fin 3,
      (if a-b+(c-d) ≠ 0 then 1 else 0) + (if a-b-(c-d) ≠ 0 then 1 else 0) +
        (if c ≠ d then 1 else 0) =
      2*(if a ≠ b then 1 else 0) + 3*(if a=b ∧ c ≠ d then 1 else 0) by decide) _ _ _ _
  have := complementary x y
  have := complementary u v
  unfold d g at count
  unfold Middle at m p
  omega

/-- A mask with two different middle edges. -/
noncomputable def second (B : Finset (W n)) (x : W n) :=
  ((B ×ˢ B).filter fun p => p.1 ≠ x ∧ p.2 ≠ x ∧ Middle n (agreements p.1 p.2).card).biUnion
    fun p => partners p.1 p.2

theorem rare (s : Space B) (w : Band (Wide n) B)
    (mx : x ∈ B) (my : y ∈ B) (m : Middle n (agreements x y).card) :
    (partners x y ∩ second B x).card * 3^(9*n/100) ≤ B.card^2 * (partners x y).card := by
  let J := (B ×ˢ B).filter fun p => p.1 ≠ x ∧ p.2 ≠ x ∧ Middle n (agreements p.1 p.2).card
  let F := fun p : W n × W n => partners x y ∩ partners p.1 p.2
  have cap (p : W n × W n) (mp : p ∈ J) :
      (F p).card * 3^(9*n/100) ≤ (partners x y).card := by
    obtain ⟨⟨mu,mv⟩,ux,vx,mid⟩ := (show (p.1 ∈ B ∧ p.2 ∈ B) ∧ p.1 ≠ x ∧ p.2 ≠ x ∧
      Middle n (agreements p.1 p.2).card from
        ⟨mem_product.mp (mem_filter.mp mp).1,(mem_filter.mp mp).2⟩)
    by_cases ne : (F p).Nonempty
    · obtain ⟨r,mr⟩ := ne
      have sz := spread s w mx my mu mv m mid ux vx (mem_inter.mp mr).1 (mem_inter.mp mr).2
      let I := extra x y p.1 p.2
      have inc : I ⊆ agreements x y := inter_subset_left
      have sub : F p ⊆ pinned x y I r := by
        intro q mq
        refine mem_filter.mpr ⟨(mem_inter.mp mq).1,?_⟩
        intro i hi
        have t := (mem_filter.mp (mem_inter.mp hi).2).2
        have := compatible.mp (mem_inter.mp mr).2 i
        have := compatible.mp (mem_inter.mp mq).2 i
        omega
      rw [← pinned_count inc r]
      exact Nat.mul_le_mul (card_le_card sub) (Nat.pow_le_pow_right (by decide) (by unfold I; omega))
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have sub : partners x y ∩ second B x ⊆ J.biUnion F := by
    intro q mq
    obtain ⟨e,t⟩ := mem_inter.mp mq
    obtain ⟨p,mp,g⟩ := mem_biUnion.mp t
    exact mem_biUnion.mpr ⟨p,mp,mem_inter.mpr ⟨e,g⟩⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [sum_mul]
  have b := sum_le_sum cap
  rw [sum_const,smul_eq_mul] at b
  apply b.trans
  rw [sq,← card_product B B]
  exact Nat.mul_le_mul_right _ (card_le_card (show J ⊆ B ×ˢ B from filter_subset _ _))

theorem sparse (s : Space B) (w : Band (Wide n) B) (len : n = 8400*t)
    (sz : B.card = 9^t) (mx : x ∈ B) (my : y ∈ B) (m : Middle n (agreements x y).card) :
    (partners x y ∩ second B x).card * 3^(752*t) ≤ (partners x y).card := by
  have h := rare s w mx my m
  rw [show 9*n/100 = 752*t+4*t by omega,pow_add,← mul_assoc,sz,
    show (9:ℕ)=3^2 by decide,← pow_mul,← pow_mul,show 2*(t*2) = 4*t by omega,mul_comm (3^(4*t))] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))

end Contact399.Linear
