import Greedy
import Split

/-! Saturating all small patterns on a prescribed disagreement set at once. -/
namespace ProofAtlas500.Trifference
open Finset

private theorem allocate {α β : Type} [DecidableEq β] (A : Finset α) (F : Finset β) (k : ℕ)
    (hF : F.Nonempty) (hk : 0 < k) (h : F.card*k ≤ A.card) :
    ∃ P : α → ↥F, ∀ b ∈ F, k ≤ (A.filter fun a => (P a).val = b).card := by
  classical
  have := hF.to_subtype
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥F × Fin k) (β := ↥A) (by simpa using h)
  let f := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  let P := fun a => (Function.invFun f a).1
  refine ⟨P,fun b hb => ?_⟩
  let g : Fin k → ↥(A.filter fun a => (P a).val = b) := fun j =>
    ⟨f (⟨b,hb⟩,j),mem_filter.mpr ⟨(e _).property,by
      unfold P
      rw [Function.leftInverse_invFun inj]⟩⟩
  have gi : Function.Injective g := by
    intro i j he
    have e1 : f (⟨b,hb⟩,i) = f (⟨b,hb⟩,j) := by
      have e2 := congrArg (fun a => a.val) he
      exact e2
    exact congrArg Prod.snd (inj e1)
  simpa using Fintype.card_le_of_injective g gi

variable {n t : ℕ} {D : Finset (Fin n)}
private def patterns (D : Finset (Fin n)) (t : ℕ) :=
  D.powerset.filter fun T => T.Nonempty ∧ T.card ≤ t

private theorem budget (ht : 0 < t) (hd : D.card = 15*t) :
    (patterns D t).card * (2^(4*t)+1) < 2^(10*t) := by
  have h := prod_add (fun _ => (1 : ℕ)) (fun _ => 14) D
  simp only [prod_const,one_pow,one_mul,hd] at h
  have hu : (patterns D t).card * 14^(14*t) ≤ 15^(15*t) := by
    rw [show 15 = 1+14 by decide,h,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show patterns D t ⊆ D.powerset from filter_subset ..))
    apply sum_le_sum
    intro U hu
    obtain ⟨hu,_,hr⟩ := mem_filter.mp hu
    rw [card_sdiff_of_subset (mem_powerset.mp hu),hd]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : (patterns D t).card ≤ 40^t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 14) (n := 14*t))
    apply hu.trans
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hk : 2^(4*t)+1 ≤ 17^t := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul he hk)
  rw [← mul_pow,pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- For every positive multiple n of 100 there is a far code with a pair
realizing every small nonempty subset of D more than 2^(n/25) times. -/
theorem saturation (hn : n = 100*t) (ht : 0 < t) (hd : D.card = 15*t) :
    ∃ (C : Finset (Word n)) (x y : Word n), Trifferent C ∧ far n C ∧
      2^(10*t) < C.card ∧ x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ supp x y = D ∧
      ∀ T ⊆ D, T.Nonempty → T.card ≤ n/100 → 2^(n/25) < multiplicity C x y T := by
  obtain ⟨A,hA,hs,ha⟩ := supply (show n-D.card = 85*t by omega) ht
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.pow_pos (by decide : 0 < 2)).trans_le ha)
  have hD : D.Nonempty := card_pos.mp (by omega)
  have hf : (patterns D t).Nonempty := by
    obtain ⟨i,hi⟩ := hD
    exact ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
      singleton_nonempty _,by rw [card_singleton]; omega⟩⟩
  have hb := budget ht hd
  have he := card_erase_add_one hp
  obtain ⟨P,hP⟩ := allocate (A.erase p) (patterns D t) (2^(4*t)+1) hf
    (Nat.succ_pos _) (by omega)
  obtain ⟨C,x,y,hc,hsize,hx,hy,ne,hsupp,hm,hsep⟩ := split_word D hA hp
    (fun u => (P u).val) hD (fun u _ => by
      obtain ⟨hg,hg',_⟩ := mem_filter.mp (P u).property
      exact ⟨hg',mem_powerset.mp hg⟩)
  refine ⟨C,x,y,hc,hsep _ (fun a h b g e => by have := hs a h b g e; omega)
    (by omega),by omega,hx,hy,ne,hsupp,?_⟩
  intro T hT hne hcard
  rw [hm,show n/25 = 4*t by omega]
  exact hP T (mem_filter.mpr ⟨mem_powerset.mpr hT,hne,by omega⟩)

#print axioms saturation
end ProofAtlas500.Trifference
