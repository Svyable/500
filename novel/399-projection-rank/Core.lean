import Fans

/-! Peel words which fail at too many blocks. The budget is the sum
of partial box occupancies, truncated at two, over the entire family. -/
namespace ProofAtlas500.Trifference
open Finset

variable {n : ℕ} {C B : Finset (Word n)} {x : Word n}
  {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}

private def credit (C : Finset (Word n)) (S : Finset (Fin n)) :=
  ∑ q ∈ masks S, min 2 (liveBox C S q).card

private def cost (C : Finset (Word n)) (F : Finset (Finset (Fin n))) :=
  ∑ S ∈ F, credit C S

private theorem credit_le (h : B ⊆ C) (S : Finset (Fin n)) :
    credit B S ≤ credit C S := by
  exact sum_le_sum fun q _ => min_le_min_left _ (card_le_card (filter_subset_filter _ h))

private theorem debit (hn : 400 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : S.card = n/100) (hx : x ∈ C) (hpoor : ¬ richAt C S x) :
    2^(n-n/100) + 2 * credit (C.erase x) S ≤ 2 * credit C S := by
  let U := accepts S x \ (covered C S x ∪ rare C S x)
  have big : 2^(n-n/100) ≤ 2 * U.card := by
    have hr := rare_bound hn hc hf hs hx
    have hm := card_le_card_sdiff_add_card (s := accepts S x) (t := covered C S x ∪ rare C S x)
    have hb := card_union_le (covered C S x) (rare C S x)
    rw [accepts_size] at hm
    unfold richAt at hpoor
    unfold U
    rw [← hs]
    omega
  have sub : U ⊆ masks S := fun _ hq => allowed (mem_sdiff.mp hq).1
  have h : U.card + credit (C.erase x) S ≤ credit C S := by
    have e : ((masks S).filter fun q => q ∈ U) = U := by ext; simp; exact fun h => sub h
    conv_lhs => lhs; rw [← e,card_filter]
    unfold credit
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro q _
    split
    next hq =>
      obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
      have hmem : x ∈ liveBox C S q := mem_filter.mpr ⟨hx,hq⟩
      have cap : (liveBox C S q).card ≤ 2 := le_of_not_gt fun h => hnot (collision hmem h)
      have eq : liveBox (C.erase x) S q = (liveBox C S q).erase x := by
        ext; simp [liveBox,and_assoc]
      have := card_pos.mpr ⟨x,hmem⟩
      rw [eq,card_erase_of_mem hmem]
      omega
    next =>
      rw [zero_add]
      exact min_le_min_left _ (card_le_card (filter_subset_filter _ (erase_subset ..)))
  omega

open scoped Classical in
noncomputable def poorBlocks (C : Finset (Word n)) (F : Finset (Finset (Fin n))) (x : Word n) :=
  F.filter fun S => ¬ richAt C S x

/-- Every word has large fans for all but a 2^(-floor(n/400)) fraction
of the specified blocks. All witnesses belong to the same code. -/
def Dense (C : Finset (Word n)) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ C, 2^(n/400) * (poorBlocks C F x).card ≤ F.card

private theorem price (hn : 400 ≤ n) (hc : Trifferent C) (hf : far n C)
    (hs : ∀ S ∈ F, S.card = n/100) (hx : x ∈ C)
    (hp : F.card < 2^(n/400) * (poorBlocks C F x).card) :
    F.card * 2^(n-n/100) + 2^(n/400)*2 * cost (C.erase x) F ≤
    2^(n/400)*2 * cost C F := by
  classical
  have h : (poorBlocks C F x).card * 2^(n-n/100) + 2 * cost (C.erase x) F ≤
      2 * cost C F := by
    unfold poorBlocks cost
    rw [← smul_eq_mul, ← sum_const, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    split
    next h => exact debit hn hc hf (hs S hS) hx h
    next => rw [zero_add]; exact Nat.mul_le_mul_left _ (credit_le (erase_subset ..) S)
  have h' := Nat.mul_le_mul_left (2^(n/400)) h
  rw [mul_add,← mul_assoc, ← mul_assoc,← mul_assoc] at h'
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hp.le) _).trans h'

private theorem remove (hn : 400 ≤ n) (hs : ∀ S ∈ F, S.card = n/100)
    (hc : Trifferent C) (hf : far n C) :
    ∃ B ⊆ C, Dense B F ∧
      C.card * (F.card * 2^(n-n/100)) ≤
        B.card * (F.card * 2^(n-n/100)) + 2^(n/400)*2 * cost C F := by
  induction C using strongInductionOn with
  | _ C ih =>
    by_cases h : Dense C F
    · exact ⟨C,Subset.refl _,h,Nat.le_add_right ..⟩
    unfold Dense at h
    push Not at h
    obtain ⟨x,hx,hp⟩ := h
    have hsub := erase_subset x C
    have ht : Trifferent (C.erase x) :=
      fun a ha b hb c hc' => hc a (hsub ha) b (hsub hb) c (hsub hc')
    have hd : far n (C.erase x) := fun a ha b hb => hf a (hsub ha) b (hsub hb)
    obtain ⟨B,sub,dense,hb⟩ := ih _ (erase_ssubset hx) ht hd
    refine ⟨B,sub.trans hsub,dense,?_⟩
    have hb' := price hn hc hf hs hx hp
    rw [← card_erase_add_one hx,add_mul,one_mul]
    omega

/-- The total removal cost depends on block size, independently of
how many blocks there are and of the way they intersect. -/
theorem peel (hn : 400 ≤ n) (hs : ∀ S ∈ F, S.card = n/100) (hne : F.Nonempty)
    (hc : Trifferent C) (hf : far n C) :
    ∃ B ⊆ C, Trifferent B ∧ far n B ∧ Dense B F ∧
      C.card * 2^(n-n/100) ≤ B.card * 2^(n-n/100) + 4*2^(n/400)*3^(n-n/100) := by
  obtain ⟨B,sub,hd,hb⟩ := remove hn hs hc hf
  refine ⟨B,sub, fun a ha b hb c hc' => hc a (sub ha) b (sub hb) c (sub hc'),
    fun a ha b hb => hf a (sub ha) b (sub hb),hd,?_⟩
  have bound : cost C F ≤ F.card * (3^(n-n/100) * 2) := by
    unfold cost
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro S hS
    have he := sum_le_card_nsmul (masks S) (fun q => min 2 (liveBox C S q).card) 2
      (fun _ _ => min_le_left ..)
    rw [smul_eq_mul,masks_size, hs _ hS] at he
    exact he
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hne)
  rw [mul_add,mul_left_comm F.card C.card, mul_left_comm F.card B.card]
  apply hb.trans
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_left _ bound).trans
  exact le_of_eq (by ring)

#print axioms peel
end ProofAtlas500.Trifference
