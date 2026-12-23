module
public import Defect
@[expose] public section
namespace Piles
open Finset

/-- Pull a subsequence back along an increasing embedding of positions. -/
def pulled {j k : ℕ} (e : Idx j → Idx k) (u : Finset (Idx k)) :=
  univ.filter (fun i => e i ∈ u)

theorem pull_chain {j k : ℕ} (x : Idx j → ℤ) (z : Idx k → ℤ)
    (e : Idx j → Idx k) (he : StrictMono e) (hv : ∀ i, z (e i) = x i)
    (u : Finset (Idx k)) :
    (Chain (up z) u → Chain (up x) (pulled e u)) ∧
    (Chain (down z) u → Chain (down x) (pulled e u)) := by
  constructor <;> intro h i hi l hl ne <;>
    have hc := h (e i) (mem_filter.mp hi).2 (e l) (mem_filter.mp hl).2 (he.injective.ne ne)
  · simpa only [up,hv,he.lt_iff_lt] using hc
  · simpa only [down,hv,he.lt_iff_lt] using hc

/-- A strictly smaller inserted game can be touched only from one side. -/
theorem splice {j t k : ℕ} (e : Idx j → Idx k) (f : Idx t → Idx k)
    (he : StrictMono e) (hf : StrictMono f) (dis : ∀ i l, e i ≠ f l)
    (x : Idx j → ℤ) (y : Idx t → ℤ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ l, 0 ≤ y l)
    (sep : ∀ i l, y l < x i) (S T : ℤ) (cx : Cap x S) (cy : Cap y T)
    (suffix : ∀ u, Chain (up x) u → (∀ i ∈ u, ∀ l, f l < e i) → (∑ i ∈ u, x i) + T ≤ S)
    (early : ∀ u, Chain (down x) u → (∀ i ∈ u, ∀ l, e i < f l) → (∑ i ∈ u, x i) + T ≤ S)
    (block : ∀ i l a, f l < e i → f a < e i) :
    S ∈ budgets k ((∑ i, x i)+(∑ l, y l)) := by
  let z := fun a => (∑ i, if e i = a then x i else 0) + (∑ l, if f l = a then y l else 0)
  have ze (i) : z (e i) = x i := by
    simp [z,he.injective.eq_iff,fun l => (dis i l).symm]
  have zf (l) : z (f l) = y l := by simp [z,hf.injective.eq_iff,dis]
  have hz (u : Finset (Idx k)) :
      ∑ a ∈ u, z a = (∑ i ∈ pulled e u, x i) + ∑ l ∈ pulled f u, y l := by
    unfold z pulled
    rw [sum_add_distrib,sum_comm, sum_comm (s := u),sum_filter,sum_filter]
    simp
  refine ⟨z,?_,?_,?_⟩
  · intro a
    exact add_nonneg (sum_nonneg fun i _ => by split <;> simp [hx])
      (sum_nonneg fun l _ => by split <;> simp [hy])
  · simpa [pulled] using hz univ
  intro u hu
  rw [hz]
  have px := pull_chain x z e he ze u
  have py := pull_chain y z f hf zf u
  rcases (pulled f u).eq_empty_or_nonempty with h0|⟨l,hl⟩
  · rw [h0,sum_empty,add_zero]
    exact cx _ (hu.imp px.1 px.2)
  have ht := cy _ (hu.imp py.1 py.2)
  apply (add_le_add le_rfl ht).trans
  have hfl := (mem_filter.mp hl).2
  rcases hu with h|h
  · apply suffix _ (px.1 h)
    intro i hi a
    apply block i l a
    rcases h (e i) (mem_filter.mp hi).2 (f l) hfl (dis i l) with h'|h'
    · exact False.elim ((not_le_of_gt (sep i l)) (by rw [← ze i,← zf l]; exact h'.2))
    · exact h'.1
  · apply early _ (px.2 h)
    intro i hi a
    have hlt : e i < f l := by
      rcases h (e i) (mem_filter.mp hi).2 (f l) hfl (dis i l) with h'|h'
      · exact h'.1
      · exact False.elim ((not_le_of_gt (sep i l)) (by rw [← ze i,← zf l]; exact h'.2))
    exact lt_of_le_of_ne (le_of_not_gt fun ha => (not_lt_of_ge hlt.le) (block i a l ha)) (dis i a)

def stair {j : ℕ} (D : ℤ) (i : Idx j) : ℤ := D+(cell i).1.val-(cell i).2.val

theorem stair_game {j : ℕ} {D : ℤ} (hd : (j:ℤ) ≤ D) :
    (∀ i : Idx j, 0 ≤ stair D i) ∧ (∑ i : Idx j, stair D i) = (j:ℤ)*j*D ∧
    Cap (k := j) (stair D) (j*D+tri j) := by
  have e : (stair D : Idx j → ℤ) = fun i => value D 0 0 (cell i) := by
    funext i
    simp [stair,value,extra]
  have ne (i l : Idx j) (h : i < l) : cell i ≠ cell l := finProdFinEquiv.symm.injective.ne h.ne
  refine ⟨fun i => by unfold stair; omega,?_,?_⟩
  · rw [e]
    simpa [cell] using (Equiv.sum_comp finProdFinEquiv.symm (value D 0 0 : Cell j → ℤ)).trans
      (mass_value D (Nat.zero_le j) (by decide : 0 ≤ 0*0))
  intro u hu
  rcases hu with h|h
  · have h' := collect (x := (stair D : Idx j → ℤ)) (by omega : 0 ≤ D) (Nat.zero_le j)
      (fun i => (cell i).1) (R := up (stair D)) (by
        intro i l hi he
        have ht := ((before hi.1).2 he)
        have := hi.2
        unfold stair at this
        rw [he] at this
        omega) (by intro i; unfold stair charge; split_ifs <;> omega) u h
    simpa using h'
  · have h' := collect (x := (stair D : Idx j → ℤ)) (by omega : 0 ≤ D) (Nat.zero_le j)
      (fun i => (cell i).2.rev) (R := down (stair D)) (by
        intro i l hi he
        have hh := slope D 0 0 (cell i) (cell l) (before hi.1).1
          (Fin.rev_injective he).ge (ne i l hi.1)
        have := hi.2
        rw [e] at this
        exact (not_lt_of_ge this) hh) (by
          intro i
          unfold stair charge
          rw [Fin.rev_rev, Fin.val_rev (cell i).2]
          split_ifs <;> omega) u h
    simpa using h'

#print axioms splice
#print axioms stair_game

theorem inserted {j t k h : ℕ} (space : j*j+t*t ≤ k*k) (hh : h ≤ j)
    (D E : ℤ) (hd : (j:ℤ) ≤ D) (het : (t:ℤ) ≤ E) (gap : E+t ≤ D-j)
    (a : ((j:ℤ)-h)*(D+j) + (t*E+tri t) ≤ j*D+tri j)
    (b : (j:ℤ)*(D+h) + (t*E+tri t) ≤ j*D+tri j) :
    (j:ℤ)*D+tri j ∈ budgets k ((j:ℤ)*j*D+(t:ℤ)*t*E) := by
  have hmul := Nat.mul_le_mul_left j hh
  let e : Idx j → Idx k := fun i => ⟨if i.val < j*h then i.val else i.val+t*t,by split <;> omega⟩
  let f : Idx t → Idx k := fun l => ⟨j*h+l.val,by omega⟩
  have he : StrictMono e := by
    intro i l hil
    have hilv : i.val < l.val := hil
    simp only [e,Fin.lt_def]
    split_ifs <;> omega
  have hf : StrictMono f := by
    intro i l hil
    have hilv : i.val < l.val := hil
    simp only [f,Fin.lt_def]
    omega
  have edge (i : Idx j) : i.val < j*h ↔ (cell i).1.val < h := by
    have hx : i.val = (cell i).2.val + j*(cell i).1.val := by
      rw [← finProdFinEquiv_apply_val]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply i).symm
    constructor
    · intro g
      by_contra! bad
      have := Nat.mul_le_mul_left j bad
      omega
    · intro g
      have := Nat.mul_le_mul_left j (show (cell i).1.val+1 ≤ h by omega)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
  obtain ⟨hx,mx,cx⟩ := stair_game hd
  obtain ⟨hy,my',cy⟩ := stair_game het
  rw [← mx,← my']
  refine splice e f he hf ?_ (stair D) (stair E) hx hy ?_ _ _ cx cy ?_ ?_ ?_
  · intro i l
    simp only [e,f,ne_eq,Fin.mk.injEq]
    split <;> omega
  · intro i l
    unfold stair
    omega
  · intro u hu hu'
    by_cases ht : t = 0
    · subst t
      simpa [tri] using cx u (Or.inl hu)
    let l : Idx t := ⟨0, by exact Nat.mul_pos (by omega) (by omega)⟩
    have rows (i) (hi : i ∈ u) : h ≤ (cell i).1.val := by
      have hf' := hu' i hi l
      simp only [e,f,Fin.lt_def] at hf'
      rw [← not_lt,← edge]
      split at hf' <;> omega
    let g := fun i : Idx j => (cell i).1.val-h
    have hin : Set.InjOn g ↑u := by
      intro i hi q hq eq
      have ri := rows i hi
      have rq := rows q hq
      dsimp [g] at eq
      have same : (cell i).1 = (cell q).1 := Fin.ext (by omega)
      by_contra ne
      rcases hu i hi q hq ne with H|H
      · have hc := (before H.1).2 same
        have hv := H.2
        unfold stair at hv
        rw [same] at hv
        omega
      · have hc := (before H.1).2 same.symm
        have hv := H.2
        unfold stair at hv
        rw [same] at hv
        omega
    have hsub : u.image g ⊆ range (j-h) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      have := rows i hi
      rw [mem_range]; dsimp [g]; omega
    have hcard := card_le_card hsub
    rw [card_image_of_injOn hin,card_range] at hcard
    have hv : ∑ i ∈ u, stair D i ≤ ((j:ℤ)-h)*(D+j) := by
      refine (sum_le_sum (s := u) (fun i _ => show stair D i ≤ D+j by unfold stair; omega)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    exact (add_le_add hv le_rfl).trans a
  · intro u hu hu'
    by_cases ht : t = 0
    · subst t
      simpa [tri] using cx u (Or.inr hu)
    let l : Idx t := ⟨0, by exact Nat.mul_pos (by omega) (by omega)⟩
    have rows (i) (hi : i ∈ u) : (cell i).1.val < h := by
      have hf' := hu' i hi l
      simp only [e,f,Fin.lt_def] at hf'
      rw [← edge]
      split at hf' <;> omega
    have hin : Set.InjOn (fun i : Idx j => (cell i).2) ↑u := by
      intro i hi q hq eq
      by_contra ne
      have aux (i q : Idx j) (H : down (stair D) i q) (heq : (cell i).2 = (cell q).2) : False := by
        have hc := before H.1
        have hv := H.2
        unfold stair at hv
        rw [heq] at hv
        have := hc.1
        exact (hc.2 (Fin.ext (by omega))).ne heq
      exact (hu i hi q hq ne).elim (fun H => aux i q H eq) (fun H => aux q i H eq.symm)
    have hcard := card_le_univ (u.image fun i => (cell i).2)
    rw [card_image_of_injOn hin,Fintype.card_fin] at hcard
    have hv : ∑ i ∈ u, stair D i ≤ (j:ℤ)*(D+h) := by
      refine (sum_le_sum (s := u) (fun i hi => show stair D i ≤ D+h by
        have := rows i hi
        unfold stair
        omega)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    exact (add_le_add hv le_rfl).trans b
  · intro i l q
    simp only [e,f,Fin.lt_def]
    split <;> omega

#print axioms inserted
end Piles
