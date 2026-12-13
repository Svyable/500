import Diversity

/-! Avoid a sparse directed ternary relation and then find a single-color triangle. -/
namespace ProofAtlas500.Trifference.Network
open Finset

variable {α : Type} [DecidableEq α]

private theorem triangle (c : α → α → ℕ) (V : Finset α) (P : Finset ℕ)
    (hp : P.card ≤ 8) (hs : 9^P.card < V.card)
    (h : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → c a b ∈ P) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ d ∈ V, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      c a b = c a d ∧ c a b = c b d := by
  induction P using strongInductionOn generalizing V with
  | _ P ih =>
    obtain ⟨a,ha⟩ := card_pos.mp ((Nat.pow_pos (by decide : 0 < 9)).trans hs)
    let W := V.erase a
    have ha' : W.card + 1 = V.card := card_erase_add_one ha
    have allIn (b) (hb : b ∈ W) : c a b ∈ P :=
      h a ha b (mem_erase.mp hb).2 (Ne.symm (mem_erase.mp hb).1)
    have pos : 0 < P.card := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < W.card by
        have := Nat.one_le_pow P.card 9 (by decide); omega)
      exact card_pos.mpr ⟨_,allIn b hb⟩
    have hex : ∃ i ∈ P, 9^(P.card-1) < (W.filter fun b => c a b = i).card := by
      by_contra! hh
      have hg := sum_le_card_nsmul _ _ _ hh
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem allIn,smul_eq_mul] at hg
      have hk := Nat.mul_le_mul_right (9^(P.card-1)) hp
      have he : 9^P.card = 9^(P.card-1) * 9 := by rw [← pow_succ,Nat.sub_add_cancel pos]
      have := Nat.pow_pos (by decide : 0 < 9) (n := P.card-1)
      omega
    obtain ⟨i,hi,hi'⟩ := hex
    let B := W.filter fun b => c a b = i
    have sub : B ⊆ V := (filter_subset ..).trans (erase_subset ..)
    by_cases e : ∃ b ∈ B, ∃ d ∈ B, b ≠ d ∧ c b d = i
    · obtain ⟨b,hb,d,hd,ne,he⟩ := e
      have g := (mem_filter.mp hb).2
      exact ⟨a,ha,b,sub hb,d,sub hd,Ne.symm (mem_erase.mp (mem_filter.mp hb).1).1,
        Ne.symm (mem_erase.mp (mem_filter.mp hd).1).1,ne,
        g.trans (mem_filter.mp hd).2.symm,g.trans he.symm⟩
    have hc : ∀ b ∈ B, ∀ d ∈ B, b ≠ d → c b d ∈ P.erase i :=
      fun b hb d hd ne => mem_erase.mpr ⟨fun g => e ⟨b,hb,d,hd,ne,g⟩,h b (sub hb) d (sub hd) ne⟩
    obtain ⟨u,hu,v,hv,w,hw,hh⟩ := ih _ (erase_ssubset hi) B
      (by rw [card_erase_of_mem hi]; omega) (by rwa [card_erase_of_mem hi]) hc
    exact ⟨u,sub hu,v,sub hv,w,sub hw,hh⟩

def slots : ℕ := 9^8 + 1

/-- Changing one slot while fixing all the others has at most L bad choices. -/
private theorem slot_bound {m L : ℕ} (G : Finset α)
    (ban : α → α → Finset α) (hb : ∀ x ∈ G, ∀ y ∈ G, (ban x y).card ≤ L)
    (i j k : Fin m) (ik : i ≠ k) (jk : j ≠ k) :
    (univ.filter fun f : Fin m → ↥G => (f k).val ∈ ban (f i).val (f j).val).card ≤
      G.card^(m-1)*L := by
  let A := univ.filter fun f : Fin m → ↥G => (f k).val ∈ ban (f i).val (f j).val
  let W := (univ : Finset (Fin m)).erase k
  let cut := fun f : Fin m → ↥G => fun l : ↥W => f l.val
  have aux (u : ↥W → ↥G) (_ : u ∈ univ) :
      (A.filter fun f => cut f = u).card ≤ L := by
    let v := u ⟨i,mem_erase.mpr ⟨ik,mem_univ _⟩⟩
    let w := u ⟨j,mem_erase.mpr ⟨jk,mem_univ _⟩⟩
    apply le_trans _ (hb v.val v.property w.val w.property)
    apply card_le_card_of_injOn (fun f => (f k).val)
    · intro f hf
      obtain ⟨hf,e⟩ := mem_filter.mp hf
      change (f k).val ∈ ban v.val w.val
      unfold v w
      rw [← e]
      exact (mem_filter.mp hf).2
    · intro f hf g hg h
      funext l
      by_cases e : l = k
      · subst l; exact Subtype.ext h
      exact congrFun ((mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm)
        ⟨l,mem_erase.mpr ⟨e,mem_univ _⟩⟩
  have e := sum_le_card_nsmul _ _ _ aux
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _ => mem_univ _),
    smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at e
  have hw : W.card = m-1 := by simp [W,card_erase_of_mem]
  rw [hw] at e
  exact e

/-- A Ramsey triangle avoiding every ordering of the forbidden relation.
The lists may be asymmetric and depend arbitrarily on the first two words. -/
theorem select {L R : ℕ} (hR : 9^8 < R) (G : Finset α) (ban : α → α → Finset α)
    (hb : ∀ x ∈ G, ∀ y ∈ G, (ban x y).card ≤ L)
    (self : ∀ x ∈ G, ∀ y ∈ G, x ∈ ban x y)
    (hsize : R^3 * L < G.card)
    (c : α → α → ℕ) (hc : ∀ a b, c a b < 8) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ d ∈ G, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      c a b = c a d ∧ c a b = c b d ∧
      d ∉ ban a b ∧ b ∉ ban a d ∧ d ∉ ban b a ∧ a ∉ ban b d ∧
      b ∉ ban d a ∧ a ∉ ban d b := by
  let I := (univ : Finset (Triple R)).filter distinct
  let B := fun t : Triple R => univ.filter fun f : Fin R → ↥G =>
    (f t.2.2).val ∈ ban (f t.1).val (f t.2.1).val
  have bound (t) (ht : t ∈ I) : (B t).card ≤ G.card^(R-1)*L :=
    slot_bound G ban hb t.1 t.2.1 t.2.2 (mem_filter.mp ht).2.2.1 (mem_filter.mp ht).2.2.2
  have hi : I.card ≤ R^3 := by
    apply (card_filter_le ..).trans
    simp [Triple,pow_succ,mul_assoc]
  have hr : 0 < R := (Nat.zero_le _).trans_lt hR
  have hs : (I.biUnion B).card < (univ : Finset (Fin R → ↥G)).card := by
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ bound))
    rw [smul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hi)
    rw [← mul_assoc,mul_right_comm]
    have he : G.card^R = G.card * G.card^(R-1) := by rw [← pow_succ',Nat.sub_add_cancel hr]
    rw [he]
    exact Nat.mul_lt_mul_of_pos_right hsize (Nat.pow_pos ((Nat.zero_le _).trans_lt hsize))
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card hs
  have avoid (i j k : Fin R) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :
      (f k).val ∉ ban (f i).val (f j).val :=
    fun e => hf (mem_biUnion.mpr ⟨(i,j,k),mem_filter.mpr ⟨mem_univ _,a,b,d⟩,
      mem_filter.mpr ⟨mem_univ _,e⟩⟩)
  have ne (i j k : Fin R) (a : i ≠ j) (b : i ≠ k) (d : j ≠ k) :
      (f i).val ≠ (f k).val :=
    fun h => avoid i j k a b d (by rw [← h]; exact self _ (f i).property _ (f j).property)
  obtain ⟨i,_,j,_,k,_,ij,ik,jk,e,g⟩ :=
    triangle (fun a b => c (f a).val (f b).val) univ (range 8) (by simp)
      (by rw [card_range,card_univ,Fintype.card_fin]; exact hR)
      (fun a _ b _ _ => mem_range.mpr (hc _ _))
  exact ⟨_,(f i).property,_,(f j).property,_,(f k).property,
    ne i k j ik ij jk.symm,ne i j k ij ik jk,ne j i k ij.symm jk ik,e,g,
    avoid i j k ij ik jk,avoid i k j ik ij jk.symm,avoid j i k ij.symm jk ik,
    avoid j k i jk ij.symm ik.symm,avoid k i j ik.symm jk.symm ij,
    avoid k j i jk.symm ik.symm ij.symm⟩

#print axioms select
end ProofAtlas500.Trifference.Network
