import Pack
open Finset
namespace Atlas213
variable {α : Type} [DecidableEq α]

theorem chargedTwo (s : Finset α) (hs : 6 ≤ s.card)
    (f : Finset α → ℤ) (v : α → ℤ) (hv : ∀ i, 0 ≤ v i)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + v i + v j + v k ≤ 1+1) :
    pairs s f + 2 * (∑ i ∈ s, v i) ≤ ((s.card:ℤ)*s.card)/4 := by
  let g := fun e => f e + shift v e
  let u := fun i => v i % 2
  have h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      g {i,j} + g {i,k} + g {j,k} + cut u i j k ≤ 1+1 := by
    intro i hi j hj k hk ij ik jk
    have p := cap i hi j hj k hk ij ik jk
    dsimp only [g,cut,u]
    rw [shift2 v ij,shift2 v ik,shift2 v jk]
    split <;> omega
  obtain ⟨plain,strict⟩ := triangleCap 1 (Or.inr rfl) g u s (by omega) h
  have eq : pairs s g = pairs s f + pairs s (shift v) := by simp [pairs,g,sum_add_distrib]
  have l : lim 1 (s.card:ℤ) = (s.card:ℤ)*s.card := by unfold lim; ring
  rw [l] at plain
  by_cases mix : mixed s u
  · have z := strict mix
    rw [l] at z
    have := shift_pay s (by omega) v hv
    by_cases sm : s.card = 6
    · rw [sm] at z ⊢
      norm_num at z ⊢
      omega
    omega
  by_cases nz : ∃ i ∈ s, 0 < v i
  · have := uniform s hs v hv nz mix
    omega
  have z : ∑ i ∈ s, v i = 0 :=
    sum_eq_zero (fun i hi => le_antisymm (le_of_not_gt (fun ht => nz ⟨i,hi,ht⟩)) (hv i))
  have t : 0 ≤ pairs s (shift v) := sum_nonneg (fun e _ =>
    Int.ediv_nonneg (sum_nonneg (fun i _ => hv i)) (by decide))
  omega

def cross (v : α → ℤ) (e : Finset α) :=
  shift (fun i => 2*v i) e - 2*shift v e

theorem balanced (s : Finset α) :
    ∃ M : MatrixCounts α, (∀ e ∈ s.powersetCard 2, 0 ≤ M e) ∧
      (∀ i j k : α, i ≠ j → i ≠ k → j ≠ k → M {i,j} + M {i,k} + M {j,k} ≤ 2) ∧
      pairs s M = (s.card:ℤ)*s.card/4 := by
  obtain ⟨t,sub,sz⟩ := exists_subset_card_eq (Nat.div_le_self s.card 2)
  let v := fun i => if i ∈ t then (1:ℤ) else 0
  have vv (i) : v i = 0 ∨ v i = 1 := by unfold v; split <;> simp
  have h {i j} (ne : i ≠ j) : cross v {i,j} = (v i + v j)%2 := by
    unfold cross
    rw [shift2 _ ne,shift2 _ ne]
    omega
  refine ⟨cross v,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    rw [h ne]
    omega
  · intro i j k ij ik jk
    rw [h ij,h ik,h jk]
    omega
  · have sum : (∑ i ∈ s, v i) = (s.card:ℤ)/2 := by
      unfold v
      have et : s.filter (· ∈ t) = t := by
        ext i; simp only [mem_filter]; exact ⟨And.right,fun hi => ⟨sub hi,hi⟩⟩
      rw [sum_boole,et,sz,Int.natCast_ediv]; rfl
    have a := shift_sum s v
    have b := shift_sum s (fun i => 2*v i)
    have q (i) : v i / 2 = 0 := by have := vv i; omega
    have r (i) : v i % 2 = v i := by have := vv i; omega
    have q' (i) : 2*v i / 2 = v i := by omega
    have r' (i) : 2*v i % 2 = 0 := by omega
    simp only [q,r,q',r',sum_const_zero,sum] at a b
    have e : pairs s (cross v) = pairs s (shift (fun i => 2*v i)) - 2*pairs s (shift v) := by
      unfold pairs cross; rw [sum_sub_distrib,mul_sum]
    have iden : (s.card:ℤ) = 2*((s.card:ℤ)/2) ∨ (s.card:ℤ) = 2*((s.card:ℤ)/2)+1 := by omega
    rcases iden with he|he
    · have : 4*pairs s (cross v) = (s.card:ℤ)*s.card := by
        nlinarith only [a,b,e,congrArg (fun z : ℤ => z*z) he,
          congrArg (fun z : ℤ => z*((s.card:ℤ)/2)) he]
      omega
    · have : 4*pairs s (cross v)+1 = (s.card:ℤ)*s.card := by
        nlinarith only [a,b,e,congrArg (fun z : ℤ => z*z) he,
          congrArg (fun z : ℤ => z*((s.card:ℤ)/2)) he]
      omega

end Atlas213
