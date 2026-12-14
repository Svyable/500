import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Integer triangle packing with vertex charges. Edge weights may be negative.
The cap is one after subtracting the same baseline from every pair.
-/
open Finset
namespace Atlas213

variable {α : Type} [DecidableEq α]

def pairs (s : Finset α) (f : Finset α → ℤ) : ℤ :=
  ∑ e ∈ s.powersetCard 2, f e

theorem pairs_insert {s : Finset α} {x : α} (hx : x ∉ s) (f : Finset α → ℤ) :
    pairs (insert x s) f = pairs s f + ∑ y ∈ s, f {x,y} := by
  have he (t : Finset α) (ht : t ∈ s.powersetCard 1) : x ∉ t :=
    fun h => hx ((mem_powersetCard.mp ht).1 h)
  have dis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
    apply disjoint_left.mpr
    intro t ht h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact hx ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert x) (↑(s.powersetCard 1) : Set (Finset α)) := by
    intro u hu v hv eq
    simpa [erase_insert (he u hu), erase_insert (he v hv)] using congrArg (fun t => t.erase x) eq
  unfold pairs
  rw [powersetCard_succ_insert hx 1, sum_union dis, sum_image inj, powersetCard_one, sum_map]
  rfl

theorem pair_pair (x y : α) (h : x ≠ y) (f : Finset α → ℤ) :
    pairs {x,y} f = f {x,y} := by
  rw [pairs_insert (by simpa using h)]
  have e : powersetCard 2 ({y} : Finset α) = ∅ := by rw [powersetCard_eq_empty]; simp
  simp [pairs,e]

theorem pair_three (x y z : α) (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) (f : Finset α → ℤ) :
    pairs {x,y,z} f = f {x,y} + f {x,z} + f {y,z} := by
  rw [pairs_insert (by simp [h,k]), pair_pair y z l, sum_insert (by simpa using l),sum_singleton]
  ring

theorem triangle (f : Finset α → ℤ) (v : α → ℤ) (hv : ∀ i, 0 ≤ v i)
    (s : Finset α) (hs : 3 ≤ s.card)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + v i + v j + v k ≤ 1) :
    2 * pairs s f ≤ s.card ∧ ((∃ i ∈ s, 0 < v i) → pairs s f ≤ 0) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h3 : s.card = 3
    · obtain ⟨x,y,z,h,k,l,rfl⟩ := card_eq_three.mp h3
      have p := cap x (by simp) y (by simp) z (by simp) h k l
      have vx := hv x
      have vy := hv y
      have vz := hv z
      rw [pair_three x y z h k l]
      constructor
      · linarith [hv x,hv y,hv z]
      · rintro ⟨i,hi,vi⟩
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl <;> omega
    by_cases h4 : s.card = 4
    · obtain ⟨x,y,z,w,h,k,l,r,t,u,rfl⟩ := card_eq_four.mp h4
      have p := cap x (by simp) y (by simp) z (by simp) h k r
      have q := cap x (by simp) y (by simp) w (by simp) h l t
      have a := cap x (by simp) z (by simp) w (by simp) k l u
      have b := cap y (by simp) z (by simp) w (by simp) r t u
      rw [pairs_insert (by simp [h,k,l]), pair_three y z w r t u,
        sum_insert (by simp [r,t]),sum_insert (by simpa using u),sum_singleton]
      have vx := hv x
      have vy := hv y
      have vz := hv z
      have vw := hv w
      constructor
      · omega
      · rintro ⟨i,hi,vi⟩
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> omega
    by_cases pos : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ 0 < f {x,y}
    · obtain ⟨x,hx,y,hy,ne,hp⟩ := pos
      let r := (s.erase x).erase y
      have hy' : y ∈ s.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
      have hr : r.card + 2 = s.card := by
        dsimp [r]
        rw [card_erase_of_mem hy',card_erase_of_mem hx]
        omega
      have sub : r ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
      have sm : r ⊂ s := ssubset_iff_of_subset sub |>.mpr ⟨x,hx,by simp [r]⟩
      obtain ⟨small,mark⟩ := ih r sm (by omega) (fun i hi j hj k hk =>
        cap i (sub hi) j (sub hj) k (sub hk))
      have bound : (∑ k ∈ r, (f {x,k} + f {y,k} + v k)) ≤
          ∑ _k ∈ r, (1 - f {x,y} - v x - v y) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨ky,kx,_⟩ := show k ≠ y ∧ k ≠ x ∧ k ∈ s by simpa [r] using hk
        linarith only [cap x hx y hy k (sub hk) ne kx.symm ky.symm]
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at bound
      have eq : pairs s f = pairs r f + f {x,y} + (∑ k ∈ r, f {x,k}) + ∑ k ∈ r, f {y,k} := by
        have se : s = insert x (insert y r) := by simp [r,insert_erase hy',insert_erase hx]
        rw [se, pairs_insert (by simp [ne,r]), pairs_insert (by simp [r]),
          sum_insert (by simp [r])]
        ring
      have vx := hv x
      have vy := hv y
      have vr : 0 ≤ ∑ k ∈ r, v k := sum_nonneg (fun k _ => hv k)
      have len : (3:ℤ) ≤ r.card := by omega
      have mult := mul_nonneg (show (0:ℤ) ≤ r.card - 1 by omega) (show 0 ≤ f {x,y}-1 by omega)
      have loss : pairs s f + (r.card:ℤ)*(v x + v y) + (∑ k ∈ r, v k) ≤ pairs r f + 1 := by
        linarith only [eq,bound,mult]
      constructor
      · have := mul_nonneg (show (0:ℤ) ≤ r.card by omega) (add_nonneg vx vy)
        omega
      · rintro ⟨i,hi,vi⟩
        by_cases hi' : i ∈ r
        · have m := mark ⟨i,hi',vi⟩
          have w := single_le_sum (f := v) (fun k _ => hv k) hi'
          have := mul_nonneg (show (0:ℤ) ≤ r.card by omega) (add_nonneg vx vy)
          omega
        · have ex : 1 ≤ v x + v y := by
            by_cases ix : i = x
            · rw [ix] at vi; omega
            by_cases iy : i = y
            · rw [iy] at vi; omega
            exact False.elim (hi' (mem_erase.mpr ⟨iy,mem_erase.mpr ⟨ix,hi⟩⟩))
          have := mul_le_mul_of_nonneg_left ex (show (0:ℤ) ≤ r.card by omega)
          linarith only [this,small,loss,vr,len]
    · have low : pairs s f ≤ 0 := by
        apply sum_nonpos
        intro e he
        obtain ⟨ss,sz⟩ := mem_powersetCard.mp he
        obtain ⟨x,y,nxy,rfl⟩ := card_eq_two.mp sz
        exact le_of_not_gt (fun h => pos ⟨x,ss (by simp),y,ss (by simp),nxy,h⟩)
      exact ⟨by omega,fun _ => low⟩

end Atlas213
