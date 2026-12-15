import Swap

/-!
# A private replacement for each spare

A common clique C can take a distinguished vertex or any of its ports.
Give each spare a different port and a private exchange between those
two vertices. To use a spare, send its own port to C and switch exactly
one exchange. Other exchanges retain their ports.
-/

open Finset SimpleGraph

namespace Erdos1015

section
variable {V : Type}

private def Spine (G : SimpleGraph V) (a m : ℕ) (S : Finset V) : Prop :=
  ∃ A ⊆ S, ∃ Y ⊆ S, G.IsNClique a A ∧ (∀ x ∈ A, ∀ y ∈ Y, G.Adj x y) ∧ Y.card = m

private theorem spine_ramsey (G : SimpleGraph V) (s : Finset V) (a b m : ℕ)
    (h : 2 ^ (a + b) * (m + 1) ≤ s.card) :
    Spine G a m s ∨ Spine Gᶜ b m s := by
  classical
  have base (H : SimpleGraph V) (T : Finset V) (d : ℕ)
      (hd : 2 ^ d * (m + 1) ≤ T.card) : Spine H 0 m T := by
    have h1 := Nat.mul_le_mul_right (m + 1) (show 1 ≤ 2 ^ d from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at h1
    obtain ⟨Y, hY, hy⟩ := exists_subset_card_eq (show m ≤ T.card by omega)
    exact ⟨∅, empty_subset _, Y, hY, isNClique_empty.mpr rfl, by simp, hy⟩
  induction a generalizing s b with
  | zero => exact Or.inl (base G s _ h)
  | succ a iha =>
    induction b generalizing s with
    | zero => exact Or.inr (base Gᶜ s _ h)
    | succ b ihb =>
      have pos : 0 < 2 ^ (a.succ + b.succ) * (m + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
      obtain ⟨x, hx⟩ := card_pos.mp (pos.trans_le h)
      let A := (s.erase x).filter (G.Adj x)
      let B := (s.erase x).filter (fun y => ¬ G.Adj x y)
      have hA : A ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hB : B ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hsum : A.card + B.card = s.card - 1 :=
        (card_filter_add_card_filter_not _).trans (card_erase_of_mem hx)
      by_cases ha : 2 ^ (a + b.succ) * (m + 1) ≤ A.card
      · rcases iha A b.succ ha with ⟨K,hK,Y,hY,hc,he,hy⟩ | ⟨K,hK,Y,hY,hc,he,hy⟩
        · refine Or.inl ⟨insert x K, insert_subset hx (hK.trans hA), Y, hY.trans hA,
            hc.insert (fun y h' => (mem_filter.mp (hK h')).2), ?_, hy⟩
          intro z hz y hy'
          rcases mem_insert.mp hz with rfl | hz
          · exact (mem_filter.mp (hY hy')).2
          · exact he z hz y hy'
        · exact Or.inr ⟨K, hK.trans hA, Y, hY.trans hA, hc, he, hy⟩
      have hb : 2 ^ (a.succ + b) * (m + 1) ≤ B.card := by
        rw [show a.succ + b = a + b.succ by omega]
        rw [show a.succ + b.succ = a + b.succ + 1 by omega, pow_succ,
          Nat.mul_right_comm _ 2 (m + 1)] at h
        omega
      have hadj (y : V) (hy : y ∈ B) : Gᶜ.Adj x y := by
        obtain ⟨hy', hny⟩ := mem_filter.mp hy
        exact (G.compl_adj x y).mpr ⟨(mem_erase.mp hy').1.symm, hny⟩
      rcases ihb B hb with ⟨K,hK,Y,hY,hc,he,hy⟩ | ⟨K,hK,Y,hY,hc,he,hy⟩
      · exact Or.inl ⟨K, hK.trans hB, Y, hY.trans hB, hc, he, hy⟩
      · refine Or.inr ⟨insert x K, insert_subset hx (hK.trans hB), Y, hY.trans hB,
          hc.insert (fun y h' => hadj y (hK h')), ?_, hy⟩
        intro z hz y hy'
        rcases mem_insert.mp hz with rfl | hz
        · exact hadj _ (hY hy')
        · exact he z hz y hy'

end

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {t L : ℕ} {A C P U S Z : Finset V}

private theorem merge_pair {M N : Finset V} {x p : V}
    (hM : Tiles G t (insert x M)) (hN : Tiles G t (insert p N))
    (h : Disjoint M N) (hxp : x ≠ p) (hxn : x ∉ N) (hpm : p ∉ M) :
    Tiles G t (insert x (insert p (M ∪ N))) := by
  have hd : Disjoint (insert x M) (insert p N) := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    rcases mem_insert.mp hy with rfl | hm
    · exact hxn ((mem_insert.mp hy').resolve_left hxp)
    rcases mem_insert.mp hy' with rfl | hn
    · exact hpm hm
    exact disjoint_left.mp h hm hn
  have eq : insert x M ∪ insert p N = insert x (insert p (M ∪ N)) := by
    rw [insert_union, union_insert]
  rw [← eq]
  exact hM.union hN hd

/-- Simultaneously prepare one exchange for each spare. The resulting
private set works for all choices of a single replacement. -/
theorem route_spares (link : Linked G t L U S) (hA : A ⊆ U) (hP : P ⊆ U)
    (hd : Disjoint A P) (hac : Disjoint A C) (hpc : Disjoint P C)
    (hc : P.card = A.card)
    (hC : ∀ p ∈ P, G.IsNClique t (insert p C) ∨ Gᶜ.IsNClique t (insert p C))
    (hzA : A ⊆ Z) (hzP : P ⊆ Z) (hzC : C ⊆ Z)
    (hsize : Z.card + A.card * (2*t-1) ≤ L) :
    ∃ F ⊆ S, Disjoint F Z ∧ F.card ≤ A.card * (2*t-1) ∧
      ∀ x ∈ Z, x ∉ P →
        (x ∈ A ∨ G.IsNClique t (insert x C) ∨ Gᶜ.IsNClique t (insert x C)) →
          Tiles G t (insert x (F ∪ (C ∪ P))) := by
  induction A using Finset.induction_on generalizing P Z with
  | empty =>
    have hp : P = ∅ := card_eq_zero.mp hc
    subst P
    refine ⟨∅, empty_subset _, by simp, by simp, ?_⟩
    intro x _ _ hx
    rw [empty_union, union_empty]
    exact Tiles.single (hx.resolve_left (notMem_empty _))
  | @insert a A ha ih =>
    have ha' : a ∈ insert a A := mem_insert_self ..
    rw [card_insert_of_notMem ha] at hc hsize ⊢
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by omega)
    have hap : a ≠ p := fun e => disjoint_left.mp hd ha' (e.symm ▸ hp)
    rw [Nat.succ_mul] at hsize ⊢
    obtain ⟨F, hF, hf, hcf, hfa, hfp⟩ := link a (hA ha') p (hP hp) hap Z (by omega)
    have hbudget : (Z ∪ F).card + A.card * (2*t-1) ≤ L := by
      have := card_union_le Z F
      omega
    have hpa : A ⊆ insert a A := subset_insert _ _
    have hpp : P.erase p ⊆ P := erase_subset _ _
    obtain ⟨R, hR, hr, hcr, htiles⟩ := ih (P := P.erase p) (Z := Z ∪ F)
      (hpa.trans hA) (hpp.trans hP) (hd.mono hpa hpp) (hac.mono_left hpa)
      (hpc.mono_left hpp) (by rw [card_erase_of_mem hp]; omega)
      (fun v hv => hC v (hpp hv)) ((hpa.trans hzA).trans subset_union_left)
      ((hpp.trans hzP).trans subset_union_left) (hzC.trans subset_union_left) hbudget
    let N := R ∪ (C ∪ P.erase p)
    have hRZ : Disjoint R Z := hr.mono_right subset_union_left
    have hfn : Disjoint F N := by
      refine disjoint_left.mpr ?_
      intro y hy hy'
      rcases mem_union.mp hy' with hyR | hycp
      · exact disjoint_left.mp hr hyR (mem_union_right _ hy)
      exact disjoint_left.mp hf hy ((union_subset hzC (hpp.trans hzP)) hycp)
    have hpz := hzP hp
    have hpf : p ∉ F := fun h => disjoint_left.mp hf h hpz
    have hpn : p ∉ N := by
      intro h
      rcases mem_union.mp h with h | h
      · exact disjoint_left.mp hRZ h hpz
      exact notMem_erase _ _ ((mem_union.mp h).resolve_left (disjoint_left.mp hpc hp))
    refine ⟨F ∪ R, union_subset hF hR, ?_, ?_, ?_⟩
    · refine disjoint_left.mpr ?_
      intro x hx hz
      exact (mem_union.mp hx).elim (fun h => disjoint_left.mp hf h hz)
        (fun h => disjoint_left.mp hRZ h hz)
    · have := card_union_le F R
      omega
    intro x hx hxp hchoice
    have hxne : x ≠ p := fun e => hxp (e.symm ▸ hp)
    have eq : F ∪ R ∪ (C ∪ P) = insert p (F ∪ N) := by
      unfold N
      rw [← union_insert, ← union_insert, ← union_insert, insert_erase hp, union_assoc]
    rw [eq]
    by_cases e : x = a
    · subst x
      have han : a ∉ N := by
        intro h
        rcases mem_union.mp h with h | h
        · exact disjoint_left.mp hRZ h hx
        exact hxp (hpp ((mem_union.mp h).resolve_left (disjoint_left.mp hac ha')))
      exact merge_pair hfa (htiles p (mem_union_left _ hpz) (notMem_erase _ _)
        (Or.inr (hC p hp))) hfn hap han hpf
    have hx' : x ∈ A ∨ G.IsNClique t (insert x C) ∨ Gᶜ.IsNClique t (insert x C) :=
      hchoice.imp_left fun h => (mem_insert.mp h).resolve_left e
    rw [union_comm F N]
    exact merge_pair (htiles x (mem_union_left _ hx) (fun h => hxp (hpp h)) hx')
      hfp hfn.symm hxne (fun h => disjoint_left.mp hf h hx) hpn

private theorem fan_tile {H : SimpleGraph V} {Y : Finset V} {p : V}
    (ht : 3 ≤ t) (hc : H.IsNClique (t-1) C) (he : ∀ x ∈ C, ∀ y ∈ Y, H.Adj x y)
    (hp : p ∈ Y) : H.IsNClique t (insert p C) := by
  have hpc : p ∉ C := fun h => (he p h p hp).ne rfl
  refine ⟨?_, ?_⟩
  · rw [coe_insert]
    exact hc.isClique.insert fun x hx _ => (he x hx p hp).symm
  · rw [card_insert_of_notMem hpc, hc.card_eq]
    omega

private theorem fan_exists (G : SimpleGraph V) {T : Finset V} (ht : 3 ≤ t)
    (hs : 2^(t+t) * (t+1) ≤ T.card) :
    ∃ C ⊆ T, ∃ Y ⊆ T, C.card = t-1 ∧ Y.card = t ∧ Disjoint Y C ∧
      ∀ y ∈ Y, G.IsNClique t (insert y C) ∨ Gᶜ.IsNClique t (insert y C) := by
  have hs' : 2^(t-1+(t-1)) * (t+1) ≤ T.card :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))).trans hs
  rcases spine_ramsey G T (t-1) (t-1) t hs' with
    ⟨C,hC,Y,hY,hc,he,hy⟩ | ⟨C,hC,Y,hY,hc,he,hy⟩
  · exact ⟨C,hC,Y,hY,hc.card_eq,hy,disjoint_left.mpr (fun y h h' => (he y h' y h).ne rfl),
      fun _ h => Or.inl (fan_tile ht hc he h)⟩
  · exact ⟨C,hC,Y,hY,hc.card_eq,hy,disjoint_left.mpr (fun y h h' => (he y h' y h).ne rfl),
      fun _ h => Or.inr (fan_tile ht hc he h)⟩

private theorem route_cost (t : ℕ) :
    t - 1 + t + (t-1) * (2*t-1) ≤ (2*t+1)^2 := by
  have hmul := Nat.mul_le_mul (show t-1 ≤ 2*t+1 by omega) (show 2*t-1 ≤ 2*t by omega)
  rw [pow_two, Nat.mul_succ]
  omega

/-- Build a terminal outside Z with one private set that works for every
choice of spare. The terminal and private vertices all lie outside Z. -/
theorem routed_gadget (ht : 3 ≤ t) (link : Linked G t L U S)
    (hu : U ⊆ S) (hA : A ⊆ U) (ha : A.card = t - 1) (hZ : A ⊆ Z)
    (hl : Z.card + (2*t+1)^2 ≤ L) (hs : Z.card + 2^(t+t) * (t+1) ≤ U.card) :
    ∃ b ∈ U, ∃ W ⊆ S, Disjoint (insert b W) Z ∧ b ∉ W ∧
      W.card + 1 ≤ (2*t+1)^2 ∧ ∀ x ∈ insert b A, Tiles G t (insert x W) := by
  have hroom : 2^(t+t) * (t+1) ≤ (U \ Z).card := by
    rw [card_sdiff]
    have := card_le_card (show Z ∩ U ⊆ Z from inter_subset_left)
    omega
  obtain ⟨C, hC, Y, hY, hc, hy, hdis, hf⟩ := fan_exists G ht hroom
  obtain ⟨hCU, hCZ⟩ := subset_sdiff.mp hC
  obtain ⟨hYU, hYZ⟩ := subset_sdiff.mp hY
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < Y.card by omega)
  have hP : Y.erase b ⊆ Y := erase_subset _ _
  let T := Z ∪ (C ∪ Y)
  have hCT : C ⊆ T := subset_union_left.trans subset_union_right
  have hYT : Y ⊆ T := subset_union_right.trans subset_union_right
  have cost := route_cost t
  have hsize : T.card + A.card * (2*t-1) ≤ L := by
    have h₁ : T.card ≤ Z.card + (C ∪ Y).card := card_union_le _ _
    have h₂ := card_union_le C Y
    rw [ha]
    omega
  obtain ⟨F, hF, hdF, hcf, htiles⟩ := route_spares link hA (hP.trans hYU)
    (hYZ.symm.mono hZ hP) (hCZ.symm.mono_left hZ) (hdis.mono_left hP)
    (by rw [card_erase_of_mem hb, hy, ha]) (fun y h => hf y (hP h))
    (hZ.trans subset_union_left) (hP.trans hYT) hCT hsize
  refine ⟨b, hYU hb, F ∪ (C ∪ Y.erase b),
    union_subset hF (union_subset (hCU.trans hu) ((hP.trans hYU).trans hu)), ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro x hx hz
    rcases mem_insert.mp hx with rfl | hx
    · exact disjoint_left.mp hYZ hb hz
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp hdF hx (mem_union_left _ hz)
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp hCZ hx hz
    exact disjoint_left.mp hYZ (hP hx) hz
  · intro h
    rcases mem_union.mp h with h | h
    · exact disjoint_left.mp hdF h (hYT hb)
    exact notMem_erase _ _ ((mem_union.mp h).resolve_left (disjoint_left.mp hdis hb))
  · have h₁ := card_union_le F (C ∪ Y.erase b)
    have h₂ := card_union_le C (Y.erase b)
    rw [card_erase_of_mem hb] at h₂
    rw [ha] at hcf
    omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact htiles _ (hYT hb) (notMem_erase _ _) (Or.inr (hf _ hb))
    exact htiles x (mem_union_left _ (hZ hx))
      (fun h => disjoint_left.mp hYZ (hP h) (hZ hx)) (Or.inl hx)

end Erdos1015

#print axioms Erdos1015.route_spares
#print axioms Erdos1015.routed_gadget
