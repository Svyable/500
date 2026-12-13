import Recurrence

namespace ProofAtlas500.Trifference.Network
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (Word n)} {F : Family n} {x y z : Word n}

noncomputable def choices (C : Finset (Word n)) (F : Family n) (x y z : Word n) :=
  fiber C F x y (rain x y z)

noncomputable def pool (C : Finset (Word n)) (F : Family n) (x y z : Word n) :=
  choices C F x y z ∪ choices C F y z x ∪ choices C F z x y

theorem rotate (h : Realizes F x y z) : Realizes F y z x := by
  obtain ⟨a,b,c,D,hD,hx,hy,hz⟩ := h
  exact ⟨c,a.symm,b.symm,D,hD,hy,hz,hx⟩

theorem rotate_pool : pool C F x y z = pool C F y z x := by
  unfold pool
  rw [union_assoc,union_comm]

private theorem separate (h : (rain x y z).Nonempty) :
    Disjoint (choices C F x y z) (choices C F y z x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,b,c⟩ := (mem_filter.mp hi).2
  refine disjoint_left.mpr fun w hw hw' => ?_
  have h1 : i ∈ rain x y w := by rw [(mem_filter.mp hw).2.2]; exact hi
  have h2 : i ∈ rain y z w := by
    rw [(mem_filter.mp hw').2.2]
    exact mem_filter.mpr ⟨mem_univ _,c,a.symm,b.symm⟩
  have aux (p q r s : Fin 3) : p ≠ q → p ≠ r → q ≠ r →
      p ≠ s → q ≠ s → r ≠ s → False := by omega
  exact aux _ _ _ _ a b c (mem_filter.mp h1).2.2.1 (mem_filter.mp h1).2.2.2
    (mem_filter.mp h2).2.2.2

theorem pool_size (h : (rain x y z).Nonempty) :
    (pool C F x y z).card = (choices C F x y z).card + (choices C F y z x).card +
      (choices C F z x y).card := by
  have rot {u v w : Word n} (g : (rain u v w).Nonempty) : (rain v w u).Nonempty := by
    obtain ⟨i,hi⟩ := g
    obtain ⟨a,b,c⟩ := (mem_filter.mp hi).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,c,a.symm,b.symm⟩⟩
  rw [pool,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨(separate (rot (rot h))).symm,separate (rot h)⟩),card_union_of_disjoint (separate h)]

theorem forced_size (h : (rain x y z).Nonempty) (hr : Realizes F x y z)
    (many : ∀ a b c, Realizes F a b c → 2^(n/25) < (choices C F a b c).card) :
    3*(2^(n/25)+1) ≤ (pool C F x y z).card := by
  rw [pool_size h]
  have := many _ _ _ hr
  have := many _ _ _ (rotate hr)
  have := many _ _ _ (rotate (rotate hr))
  omega

open Model
variable {t : ℕ} (B : Body t)

theorem tight {a b c} (hr : Realizes (teams B) a b c) :
    (choices (code B) (teams B) a b c).card = R t := by
  obtain ⟨i,j,k,rfl,rfl,rfl,h⟩ := decode B hr
  rw [choices,exact_fiber B h,side_size]

theorem invariant {a b c} (hr : Realizes (teams B) a b c)
    {w} (hw : w ∈ choices (code B) (teams B) a b c) :
    pool (code B) (teams B) a b w = pool (code B) (teams B) a b c := by
  obtain ⟨i,j,k,rfl,rfl,rfl,h⟩ := decode B hr
  rw [choices,exact_fiber B h] at hw
  obtain ⟨r,_,rfl⟩ := mem_image.mp hw
  let l : Idx t := (k.1,k.2.1,r)
  have g : cross j.1 k.1 i.1 := ⟨h.2.2,h.1.symm,h.2.1.symm⟩
  have e : cross k.1 i.1 j.1 := ⟨h.2.1.symm,h.2.2.symm,h.1⟩
  unfold pool choices
  rw [exact_fiber B (k := l) h,exact_fiber B (j := l) g,exact_fiber B (i := l) e,
    exact_fiber B h,exact_fiber B g,exact_fiber B e]
  rfl

/-- The fixed-label expansion floor is attained, even with many labels,
distance and the outside-coordinate constraints. -/
theorem sustained (ht : 2 ≤ t) :
    ∃ (C : Finset (Word (N t))) (S : Block (N t)) (F : Family (N t)),
      Trifferent C ∧ far (N t) C ∧ S.card = N t/100 ∧ F.Nonempty ∧
      (∀ D ∈ F, Valid C S D) ∧
      (∀ a b, Joins F a b → 2^(N t/900) < (labels C F a b).card) ∧
      (∀ a b c, Realizes F a b c →
        (choices C F a b c).card = R t ∧ (pool C F a b c).card = 3*R t ∧
        ∀ w ∈ choices C F a b c, pool C F a b w = pool C F a b c) ∧
      C.card < 2^(N t/8) := by
  obtain ⟨A⟩ := exists_body ht
  obtain ⟨S,hs,sz⟩ := block_exists ht
  refine ⟨code A,S,teams A,triff A,separated A,sz,exists_team A,valid A ht hs sz,
    fun _ _ h => diverse_labels A ht h,?_,?_⟩
  · intro a b c hr
    have non : (rain a b c).Nonempty := by
      obtain ⟨i,j,k,rfl,rfl,rfl,h⟩ := decode A hr
      exact ⟨loc t none,mem_filter.mpr ⟨mem_univ _,by simpa only [head_word,cross] using h⟩⟩
    refine ⟨tight A hr,?_,fun _ hw => invariant A hr hw⟩
    rw [pool_size non,tight A hr,tight A (rotate hr),tight A (rotate (rotate hr))]
    omega
  unfold Model.code
  rw [card_image_of_injective _ (inj A),card_univ]
  simp only [Idx,Key,Tag,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have h : R t ≤ 2^(N t/25+1) := by
    unfold R
    rw [pow_succ]
    have := Nat.pow_pos (by decide : 0 < 2) (n := N t/25)
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul (show 3 ≤ 2^2 by decide) (Nat.mul_le_mul_left _ h))
  rw [← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold N; omega)

#print axioms forced_size
#print axioms invariant
#print axioms sustained
end ProofAtlas500.Trifference.Network
