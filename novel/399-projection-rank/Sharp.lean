import Split
import Spectrum

/-! Sharp one-pair multiplicity, including pairs differing everywhere. -/
namespace ProofAtlas500.Trifference
open Finset
variable {n : ℕ} {C : Finset (Word n)} {x y : Word n} {D T : Finset (Fin n)}

open scoped Classical
noncomputable def codes (n : ℕ) := (univ : Finset (Finset (Word n))).filter Trifferent

noncomputable def optimum (n : ℕ) := (codes n).sup Finset.card

theorem attains (n : ℕ) : ∃ A : Finset (Word n), Trifferent A ∧ A.card = optimum n := by
  have h : (codes n).Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Trifferent]⟩⟩
  obtain ⟨A,ha,he⟩ := exists_max_image _ Finset.card h
  exact ⟨A,(mem_filter.mp ha).2,le_antisymm (le_sup (f := Finset.card) ha) (Finset.sup_le he)⟩

theorem optimum_two {m : ℕ} (hm : 0 < m) : 2 ≤ optimum m := by
  let a : Word m := fun _ => 0
  let b : Word m := fun _ => 1
  have ne : a ≠ b := fun e => absurd (congrFun e ⟨0,hm⟩) (by decide : (0 : Fin 3) ≠ 1)
  have h : Trifferent {a,b} := by
    intro x hx y hy z hz h1 h2 h3
    exact False.elim ((not_lt_of_ge card_le_two)
      (two_lt_card.mpr ⟨x,hx,y,hy,z,hz,h1,h2,h3⟩))
  rw [← card_pair ne]
  exact le_sup (f := Finset.card) (s := codes m) (mem_filter.mpr ⟨mem_univ _,h⟩)

private theorem local_two : ∀ a b u v w : Fin 3, a ≠ b →
    (u = a ∨ (a ≠ u ∧ b ≠ u)) → (v = a ∨ (a ≠ v ∧ b ≠ v)) →
    (w = a ∨ (a ≠ w ∧ b ≠ w)) → u ≠ v → u ≠ w → v ≠ w → False := by decide

/-- Each exact fiber together with x uses at most two symbols on D.
All separating coordinates of that family lie in the complement. -/
theorem fiber_upper (hc : Trifferent C) (hx : x ∈ C) (hd : supp x y = D) :
    multiplicity C x y T + 1 ≤ max 2 (optimum (n-D.card)) := by
  let Z := ((C.erase x).erase y).filter fun z => rain x y z = T
  let A := insert x Z
  have nx : x ∉ Z := by simp [Z]
  have sz : A.card = multiplicity C x y T + 1 := card_insert_of_notMem nx
  rw [← sz]
  by_cases small : A.card ≤ 2
  · exact small.trans (le_max_left ..)
  have sub : A ⊆ C := insert_subset hx ((filter_subset ..).trans
    ((erase_subset ..).trans (erase_subset ..)))
  have sep (a) (ha : a ∈ A) (b) (hb : b ∈ A) (c) (hc' : c ∈ A)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      ∃ j, project D a j ≠ project D b j ∧ project D a j ≠ project D c j ∧
        project D b j ≠ project D c j := by
    obtain ⟨i,g,h,l⟩ := hc a (sub ha) b (sub hb) c (sub hc') ab ac bc
    have hi : i ∉ D := by
      intro hi
      have ne := (mem_filter.mp (show i ∈ supp x y by rwa [hd])).2
      have flag (v) (hv : v ∈ A) : v i = x i ∨ (i ∈ T ↔ x i ≠ v i ∧ y i ≠ v i) := by
        rcases mem_insert.mp hv with rfl|hz
        · exact .inl rfl
        right
        rw [← (mem_filter.mp hz).2]
        simp [rain,ne]
      by_cases ht : i ∈ T
      · have aux (v) (hv : v ∈ A) := (flag v hv).imp_right (fun e => e.mp ht)
        exact local_two _ _ _ _ _ ne (aux a ha) (aux b hb) (aux c hc') g h l
      have aux (v) (hv : v ∈ A) : v i = x i ∨ v i = y i := by
        rcases flag v hv with e|e
        · exact .inl e
        by_cases eq : v i = x i
        · exact .inl eq
        exact .inr (by_contra fun hy => ht (e.mpr ⟨Ne.symm eq,Ne.symm hy⟩))
      have ea := aux a ha
      have eb := aux b hb
      have ec := aux c hc'
      grind
    refine ⟨outside D ⟨i,mem_compl.mpr hi⟩,?_⟩
    simpa only [project,Equiv.symm_apply_apply] using And.intro g (And.intro h l)
  have inj : Set.InjOn (project D) ↑A := by
    intro a ha b hb he
    by_contra ab
    obtain ⟨c,hc',hne⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_le_two (a := a) (b := b)) (lt_of_not_ge small))
    simp only [mem_insert,mem_singleton,not_or] at hne
    obtain ⟨j,hj,_⟩ := sep _ ha _ hb _ hc' ab (Ne.symm hne.1) (Ne.symm hne.2)
    exact hj (congrFun he j)
  have ht : Trifferent (A.image (project D)) := by
    intro a ha b hb c hc' ab ac bc
    obtain ⟨a,ka,rfl⟩ := mem_image.mp ha
    obtain ⟨b,kb,rfl⟩ := mem_image.mp hb
    obtain ⟨c,kc,rfl⟩ := mem_image.mp hc'
    exact sep _ ka _ kb _ kc (fun h => ab (congrArg _ h))
      (fun h => ac (congrArg _ h)) (fun h => bc (congrArg _ h))
  apply le_trans _ (le_max_right ..)
  rw [← card_image_of_injOn inj]
  exact le_sup (f := Finset.card) (s := codes _) (mem_filter.mpr ⟨mem_univ _,ht⟩)

/-- The bound is attained for every choice of D and every nonempty T in D. -/
theorem fiber_sharp (ht : T.Nonempty) (hs : T ⊆ D) :
    ∃ (C : Finset (Word n)) (x y : Word n), Trifferent C ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y ∧
      supp x y = D ∧ multiplicity C x y T + 1 = max 2 (optimum (n-D.card)) := by
  by_cases h : 2 ≤ optimum (n-D.card)
  · obtain ⟨A,hA,he⟩ := attains (n-D.card)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨C,x,y,hc,_,hx,hy,hne,hd,hf,_⟩ := split_word D hA hp (fun _ => T)
      (ht.mono hs) (fun _ _ => ⟨ht,hs⟩)
    refine ⟨C,x,y,hc,hx,hy,hne,hd,?_⟩
    rw [hf,filter_true_of_mem (fun _ _ => rfl),card_erase_add_one hp,he,max_eq_right h]
  let x : Word n := fun _ => 0
  let y : Word n := fun i => if i ∈ D then 1 else 0
  let z : Word n := fun i => if i ∈ T then 2 else 0
  let C := ({x,y,z} : Finset (Word n))
  have hd : supp x y = D := by ext i; by_cases hi : i ∈ D <;> simp [supp,x,y,hi]
  have hr : rain x y z = T := by
    ext i
    by_cases hi : i ∈ T
    · simp [rain,x,y,z,hi,hs hi]
    simp [rain,x,y,z,hi]
  obtain ⟨i,hi⟩ := ht
  rw [← hr] at hi
  obtain ⟨a,b,c⟩ := (mem_filter.mp hi).2
  have ne : x ≠ y := fun e => a (congrFun e i)
  have nz : z ≠ x := fun e => b (congrFun e.symm i)
  have ny : z ≠ y := fun e => c (congrFun e.symm i)
  have hc : Trifferent C := by
    intro u hu v hv w hw uv uw vw
    simp only [C,mem_insert,mem_singleton] at hu hv hw
    exact ⟨i,by grind⟩
  have hx : x ∈ C := by simp [C]
  have hy : y ∈ C := by simp [C]
  refine ⟨C,x,y,hc,hx,hy,ne,hd,le_antisymm (fiber_upper hc hx hd) ?_⟩
  have hg : 0 < multiplicity C x y T := card_pos.mpr
    ⟨z,mem_filter.mpr ⟨mem_erase.mpr ⟨ny,mem_erase.mpr ⟨nz,by simp [C]⟩⟩,hr⟩⟩
  omega

#print axioms optimum_two
#print axioms fiber_upper
#print axioms fiber_sharp
end ProofAtlas500.Trifference
