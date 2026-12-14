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

def mixed (s : Finset α) (v : α → ℤ) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, v i ≠ v j

def cut (v : α → ℤ) (i j k : α) : ℤ :=
  if v i = v j ∧ v i = v k then 0 else 1

omit [DecidableEq α] in
private theorem nonneg (v : α → ℤ) (i j k : α) : 0 ≤ cut v i j k := by
  unfold cut; split <;> decide

def lim (d m : ℤ) := 2*m + d*m*(m-2)

/-- Mixed triples lose one unit, giving a strict improvement on both caps. -/
theorem triangleCap (d : ℤ) (hd : d = 0 ∨ d = 1) (f : Finset α → ℤ) (v : α → ℤ)
    (s : Finset α) (hs : 3 ≤ s.card)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + cut v i j k ≤ 1+d) :
    4 * pairs s f ≤ lim d s.card ∧ (mixed s v → 4*pairs s f + 2*s.card - 2 ≤ lim d s.card) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h3 : s.card = 3
    · obtain ⟨x,y,z,h,k,l,rfl⟩ := card_eq_three.mp h3
      have p := cap x (by simp) y (by simp) z (by simp) h k l
      rw [pair_three x y z h k l]
      rw [h3]
      norm_num [lim]
      constructor
      · have := nonneg v x y z; omega
      · rintro ⟨i,hi,j,hj,ne⟩
        simp only [mem_insert,mem_singleton] at hi hj
        unfold cut at p
        grind
    by_cases h4 : s.card = 4
    · obtain ⟨x,y,z,w,h,k,l,r,t,u,rfl⟩ := card_eq_four.mp h4
      have p := cap x (by simp) y (by simp) z (by simp) h k r
      have q := cap x (by simp) y (by simp) w (by simp) h l t
      have a := cap x (by simp) z (by simp) w (by simp) k l u
      have b := cap y (by simp) z (by simp) w (by simp) r t u
      rw [pairs_insert (by simp [h,k,l]), pair_three y z w r t u,
        sum_insert (by simp [r,t]),sum_insert (by simpa using u),sum_singleton]
      have c1 := nonneg v x y z
      have c2 := nonneg v x y w
      have c3 := nonneg v x z w
      have c4 := nonneg v y z w
      rw [h4]
      norm_num [lim]
      constructor
      · omega
      · rintro ⟨i,hi,j,hj,ne⟩
        simp only [mem_insert,mem_singleton] at hi hj
        have aux : cut v x y z + cut v x y w + cut v x z w + cut v y z w ≥ 3 := by
          unfold cut
          grind
        omega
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
      have bound : (∑ k ∈ r, (f {x,k} + f {y,k} + cut v x y k)) ≤
          ∑ _k ∈ r, (1 + d - f {x,y}) := by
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
      have vr : 0 ≤ ∑ k ∈ r, cut v x y k := sum_nonneg (fun k _ => nonneg v x y k)
      have len : (3:ℤ) ≤ r.card := by omega
      have mult := mul_nonneg (show (0:ℤ) ≤ r.card - 1 by omega) (show 0 ≤ f {x,y}-1 by omega)
      have loss : pairs s f + (∑ k ∈ r, cut v x y k) ≤ pairs r f + 1 + d*r.card := by
        linarith only [eq,bound,mult]
      have step : lim d s.card = lim d r.card + 4*(1+d*r.card) := by
        rw [← hr]; unfold lim; push_cast; ring
      constructor
      · omega
      · intro ms
        have splitS (i) (hi : i ∈ s) : i = x ∨ i = y ∨ i ∈ r := by
          unfold r; simp only [mem_erase]; tauto
        by_cases mr : mixed r v
        · have m := mark mr
          obtain ⟨i,hi,j,hj,ne⟩ := mr
          have w (k) (hk : k ∈ r) := single_le_sum (f := cut v x y) (fun k _ => nonneg v x y k) hk
          have one : 1 ≤ cut v x y i ∨ 1 ≤ cut v x y j := by unfold cut; grind
          have := w i hi
          have := w j hj
          omega
        · have eqc (k) (hk : k ∈ r) : cut v x y k = 1 := by
            unfold cut
            split
            next e =>
              have allSame (u) (hu : u ∈ s) : v u = v x := by
                rcases splitS u hu with rfl|rfl|hu'
                · rfl
                · exact e.1.symm
                · exact (show v u = v k from Classical.byContradiction fun ne => mr ⟨u,hu',k,hk,ne⟩).trans e.2.symm
              obtain ⟨i,hi,j,hj,ne⟩ := ms
              exact (ne ((allSame i hi).trans (allSame j hj).symm)).elim
            next => rfl
          have z := sum_eq_card_nsmul eqc
          rw [nsmul_eq_mul,mul_one] at z
          omega
    · have low : pairs s f ≤ 0 := by
        apply sum_nonpos
        intro e he
        obtain ⟨ss,sz⟩ := mem_powersetCard.mp he
        obtain ⟨x,y,nxy,rfl⟩ := card_eq_two.mp sz
        exact le_of_not_gt (fun h => pos ⟨x,ss (by simp),y,ss (by simp),nxy,h⟩)
      have h : 2*(s.card:ℤ) ≤ lim d s.card := by
        unfold lim
        rcases hd with rfl|rfl <;> nlinarith [show (3:ℤ) ≤ s.card by omega]
      exact ⟨by omega,fun _ => by omega⟩

theorem triangle (f : Finset α → ℤ) (v : α → ℤ)
    (s : Finset α) (hs : 3 ≤ s.card)
    (cap : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
      f {i,j} + f {i,k} + f {j,k} + cut v i j k ≤ 1) :
    2 * pairs s f ≤ s.card ∧ (mixed s v → pairs s f ≤ 0) := by
  obtain ⟨p,q⟩ := triangleCap 0 (Or.inl rfl) f v s hs cap
  simp only [lim,zero_mul,add_zero] at p q
  exact ⟨by omega,fun h => by have := q h; omega⟩

end Atlas213
