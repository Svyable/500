import Anchor
import Six

/-! The first tile size with unbounded deletion-critical families for a prescribed
least period. The positive period is shared within each family and can vary
between families. No common size hypothesis is used in the lower bound. -/
namespace Atlas426.Newman.Threshold

variable {n : ℕ} {A : Fin n → Finset ℤ} {P : ℤ}

structure Critical (A : Fin n → Finset ℤ) (P : ℤ) : Prop where
  pos : 0 < P
  drop : ∀ i, ∃ C, Fundamental C P ∧ ∀ j, j ≠ i → Tiles (A j) C
  fail : ¬ ∃ C, Fundamental C P ∧ ∀ j, Tiles (A j) C

theorem distinct (h : Critical A P) : Function.Injective A := by
  intro i j e
  by_contra ne
  obtain ⟨C,hC,t⟩ := h.drop i
  apply h.fail
  refine ⟨C,hC,fun k => ?_⟩
  by_cases b : k = i
  · rw [b,e]
    exact t j (Ne.symm ne)
  exact t k b

theorem pair (h : Critical A P) (hn : 3 ≤ n) (i j : Fin n) :
    ∃ C, Tiles (A i) C ∧ Tiles (A j) C ∧ Fundamental C P := by
  have lt : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have b := Finset.card_insert_le i ({j} : Finset (Fin n))
    rw [Finset.card_singleton] at b
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨C,f,t⟩ := h.drop k
  exact ⟨C,t i (by rintro rfl; simp at hk),t j (by rintro rfl; simp at hk),f⟩

theorem rigid (h : Critical A P) (hn : 3 ≤ n) (i : Fin n) :
    (∀ j, (A j).card = (A i).card) ∧
    (∀ p k : ℕ, p.Prime → (A i).card ≠ p^(k+1)) ∧
    6 ≤ (A i).card := by
  have eq (j : Fin n) : (A j).card = (A i).card := by
    obtain ⟨_,a,b,_⟩ := pair h hn i j
    exact shared_card b a
  have np (p k : ℕ) (hp : p.Prime) (hc : (A i).card = p^(k+1)) : False := by
    obtain ⟨C,t,f⟩ := (anchor_period_iff hp (Set.mem_range_self (f := A) i) hc P).mpr
      (by rintro _ ⟨j,rfl⟩; exact pair h hn i j)
    exact h.fail ⟨C,f,fun j => t _ (Set.mem_range_self j)⟩
  refine ⟨eq,np,?_⟩
  obtain ⟨C,a,_,f⟩ := pair h hn i i
  obtain ⟨x,⟨hx,_⟩,_⟩ := a 0
  have pos := Finset.card_pos.mpr (show (A i).Nonempty from ⟨x,hx⟩)
  have one : (A i).card ≠ 1 := by
    intro hi
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hi
    have all (z : ℤ) : z ∈ C := by
      obtain ⟨w,⟨hw,hz⟩,_⟩ := a (z+u)
      rw [hu,Finset.mem_singleton] at hw
      simpa [hw] using hz
    apply h.fail
    refine ⟨C,f,fun j => ?_⟩
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp ((eq j).trans hi)
    rw [hv]
    exact fun z => ⟨v,⟨Finset.mem_singleton_self _,all _⟩,fun _ t => Finset.mem_singleton.mp t.1⟩
  have two : (A i).card ≠ 2 := np 2 0 (by decide)
  have three : (A i).card ≠ 3 := np 3 0 (by decide)
  have four : (A i).card ≠ 4 := np 2 1 (by decide)
  have five : (A i).card ≠ 5 := np 5 0 (by decide)
  omega

private theorem convertSix {B : ℤ → Prop} (h : Unbounded.SizeSix B) :
    ∃ F : Finset ℤ, F.card = 6 ∧ (∀ z, B z ↔ z ∈ F) := by
  obtain ⟨f,hf,ht⟩ := h
  refine ⟨Finset.univ.image f,?_,fun z => ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ => hf _ _),Finset.card_univ,Fintype.card_fin]
  · simp [ht,eq_comm]

theorem six (k : ℕ) :
    ∃ (A : Fin (k+3) → Finset ℤ) (P : ℤ),
      Critical A P ∧ Function.Injective A ∧ ∀ i, (A i).card = 6 := by
  obtain ⟨P,B,pos,size,drop,fail⟩ := Unbounded.unbounded k
  choose A card mem using fun i => convertSix (size i)
  have bridge (i) (C : Set ℤ) : Unbounded.Tiles (B i) (fun z => z ∈ C) ↔ Tiles (A i) C := by
    unfold Unbounded.Tiles Tiles
    simp only [mem]
    rfl
  have h : Critical A P := by
    refine ⟨pos,?_,?_⟩
    · intro i
      obtain ⟨C,f,t⟩ := drop i
      exact ⟨{z | C z},⟨pos,f⟩,fun j ne => (bridge j {z | C z}).mp (t j ne)⟩
    · rintro ⟨C,f,t⟩
      exact fail ⟨fun z => z ∈ C,f.2,fun i => (bridge i C).mpr (t i)⟩
  exact ⟨A,P,h,distinct h,card⟩

/-- Sharp separately for each family length, even minimizing the smallest member. -/
theorem threshold (k : ℕ) :
    IsLeast {m : ℕ | ∃ (A : Fin (k+3) → Finset ℤ) (P : ℤ) (i : Fin (k+3)),
      Critical A P ∧ (A i).card = m} 6 := by
  obtain ⟨A,P,h,_,card⟩ := six k
  refine ⟨⟨A,P,0,h,card 0⟩,?_⟩
  rintro _ ⟨B,Q,i,hB,rfl⟩
  exact (rigid hB (by omega) i).2.2

#print axioms rigid
#print axioms six
#print axioms threshold
end Atlas426.Newman.Threshold
