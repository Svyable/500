module
public import Thin
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Trifference
open Finset

private theorem incidence {α β : Type} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ s, (t.filter (p a)).card) =
    ∑ b ∈ t, (s.filter fun a => p a b).card := by
  simp only [← sum_boole]
  exact sum_comm

/-- A 3-uniform hypergraph admits an independent set with
six times its size at least five times the number of vertices minus three times the number of edges. -/
theorem sparse_delete {α : Type} [DecidableEq α] (S : Finset α)
    (E : Finset (Finset α)) (ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3) :
    ∃ R ⊆ S, (∀ e ∈ E, ¬ e ⊆ R) ∧
      S.card ≤ R.card + E.card ∧ 5*S.card ≤ 6*R.card + 3*E.card := by
  by_cases empty : E = ∅
  · subst E
    exact ⟨S, Subset.rfl, by simp, by simp, by simp; omega⟩
  have H : ∑ x ∈ S, (E.filter fun e => x ∈ e).card = E.card * 3 := by
    rw [incidence S E (fun x e => x ∈ e)]
    calc
      _ = ∑ _e ∈ E, 3 := by
        refine sum_congr rfl fun e he => ?_
        have h : S.filter (fun x => x ∈ e) = e := by
          ext x
          simp only [mem_filter, and_iff_right_of_imp (fun hx => (ok e he).1 hx)]
        rw [h, (ok e he).2]
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  have pick : ∃ x ∈ S, 1 ≤ (E.filter fun e => x ∈ e).card ∧
      (S.card < 3*E.card → 2 ≤ (E.filter fun e => x ∈ e).card) := by
    by_contra bad
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    by_cases big : S.card < 3*E.card
    · have h : (∑ x ∈ S, (E.filter fun e => x ∈ e).card) ≤ ∑ _x ∈ S, 1 := by
        refine sum_le_sum fun x hx => ?_
        have hn : ¬ 2 ≤ (E.filter fun e => x ∈ e).card :=
          fun h => bad ⟨x,hx,by omega,fun _ => h⟩
        omega
      rw [H, sum_const, Nat.nsmul_eq_mul] at h
      omega
    · have h : (∑ x ∈ S, (E.filter fun e => x ∈ e).card) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hn : ¬ 1 ≤ (E.filter fun e => x ∈ e).card :=
          fun h => bad ⟨x,hx,h,fun q => (big q).elim⟩
        omega
      omega
  obtain ⟨x,hx,one,two⟩ := pick
  let F := E.filter fun e => x ∉ e
  have small : (S.erase x).card < S.card := card_erase_lt_of_mem hx
  have next : ∀ e ∈ F, e ⊆ S.erase x ∧ e.card = 3 := by
    intro e he
    obtain ⟨mem,miss⟩ := mem_filter.mp he
    exact ⟨fun y hy => mem_erase.mpr ⟨fun h => miss (h ▸ hy), (ok e mem).1 hy⟩, (ok e mem).2⟩
  obtain ⟨R,sub,good,h₁,h₂⟩ := sparse_delete (S.erase x) F next
  have split : (E.filter fun e => x ∈ e).card + F.card = E.card :=
    card_filter_add_card_filter_not (fun e => x ∈ e)
  have count := card_erase_add_one hx
  refine ⟨R, fun y hy => (mem_erase.mp (sub hy)).2, ?_, by omega, by omega⟩
  intro e he hr
  exact good e (mem_filter.mpr ⟨he, fun h => (mem_erase.mp (sub (hr h))).1 rfl⟩) hr
termination_by S.card

variable {m : ℕ}
def off : Test m := fun _ _ => false
def support3 (t : Word m × Word m × Word m) : Finset (Word m) :=
  {t.1,t.2.1,t.2.2}

private theorem six (S : Finset (Word m)) (e : Finset (Word m))
    (he : e ∈ (triples S off).image support3) :
    6 ≤ ((triples S off).filter fun t => e = support3 t).card := by
  obtain ⟨⟨x,y,z⟩, ht, rfl⟩ := mem_image.mp he
  simp only [triples, mem_filter, mem_product, off, true_and, sep] at ht
  obtain ⟨⟨hx, hy, hz⟩, ⟨xy,xz,yz⟩, bad⟩ := ht
  let A : Finset (Word m × Word m × Word m) :=
    {(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)}
  have ha : A.card = 6 := by
    simp [A,card_insert_of_notMem,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  rw [← ha]
  apply card_le_card
  intro t h
  simp only [A, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [triples,off,sep,support3,hx,hy,hz,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz,
      insert_comm, pair_comm] <;> grind


theorem overlap (S : Finset (Word m)) :
    ∃ C : Finset (Codeword m), trifferent C ∧
      10*S.card ≤ 12*C.card + (triples S off).card := by
  let T := triples S off
  let E := T.image support3
  have bound : 6 * E.card ≤ T.card := by
    calc
      _ = ∑ _e ∈ E, 6 := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E, (T.filter fun t => e = support3 t).card :=
        sum_le_sum fun e he => six S e he
      _ = T.card := by
        rw [incidence E T (fun e t => e = support3 t)]
        have h : ∀ t ∈ T, E.filter (fun e => e = support3 t) = {support3 t} := by
          intro t ht
          ext y
          simp only [mem_filter,mem_singleton]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ mem_image_of_mem support3 ht)
        calc
          _ = ∑ _t ∈ T, 1 := sum_congr rfl fun t ht => by rw [h t ht, card_singleton]
          _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, mul_one]
  have ok : ∀ e ∈ E, e ⊆ S ∧ e.card = 3 := by
    intro e he
    obtain ⟨⟨x,y,z⟩, ht, rfl⟩ := mem_image.mp he
    obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
    exact ⟨insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)),
      card_triple_eq_three_iff.mpr (mem_filter.mp ht).2.1⟩
  obtain ⟨R,sub,good,_,size⟩ := sparse_delete S E ok
  have empty : triples R off = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y,z⟩ ht
    obtain ⟨h₁,h₂₃⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
    have h : (x,y,z) ∈ T := mem_filter.mpr ⟨mem_product.mpr
      ⟨sub h₁, mem_product.mpr ⟨sub h₂, sub h₃⟩⟩, (mem_filter.mp ht).2⟩
    exact good _ (mem_image_of_mem support3 h)
      (insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr h₃)))
  obtain ⟨C,hc,hle⟩ := delete R off
  have noPairs : pairs R off = ∅ := by simp [pairs,off]
  rw [noPairs, empty, card_empty] at hle
  change 6*E.card ≤ (triples S off).card at bound
  exact ⟨C,hc,by omega⟩

end Trifference
