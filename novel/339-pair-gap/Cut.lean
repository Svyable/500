module

public import Gap

@[expose] public section

namespace MatchingGap
open Finset

def Fit (a b c : Edge) : Prop :=
  ∀ t, height a t + height b t + height c t ≤ t

structure Placed (m : ℕ) (a u : Edge) : Prop where
  sub : u ⊆ range m
  size : u.card = a.card
  earlier : RightOf a u

def Pack (m : ℕ) (a b c : Edge) : Prop :=
  ∃ u v w, Placed m a u ∧ Placed m b v ∧ Placed m c w ∧
    Disjoint u v ∧ Disjoint u w ∧ Disjoint v w

private theorem Placed.weaken {m : ℕ} {a u : Edge} (h : Placed m a u) :
    Placed (m+1) a u := ⟨h.sub.trans (range_mono (by omega)), h.size, h.earlier⟩

private theorem grow {m : ℕ} {a b c : Edge} {d : ℕ} (hd : d ∈ a) (hd' : d ∉ range m)
    (h : Pack m (a.erase d) b c) : Pack (m+1) a b c := by
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := h
  have fresh {s : Edge} (hs : s ⊆ range m) : m ∉ s := fun g => notMem_range_self (hs g)
  refine ⟨insert m u, v, w, ⟨?_, ?_, ?_⟩, hv.weaken, hw.weaken,
    disjoint_insert_left.mpr ⟨fresh hv.sub, huv⟩,
    disjoint_insert_left.mpr ⟨fresh hw.sub, huw⟩, hvw⟩
  · rw [range_add_one]
    exact insert_subset_insert m hu.sub
  · rw [card_insert_of_notMem (fresh hu.sub), hu.size, card_erase_add_one hd]
  · intro t
    by_cases ht : t ≤ m
    · have hdt : d ∉ range t := fun z => hd' (range_mono ht z)
      have eq : height a t = height (a.erase d) t := by
        conv => lhs; rw [← insert_erase hd]
        rw [height, insert_inter_of_notMem hdt, height]
      rw [eq, height, height, insert_inter_of_notMem (by simpa using ht : m ∉ range t)]
      exact hu.earlier t
    · have sub := insert_subset (mem_range.mpr (by omega : m < t)) (hu.sub.trans (range_mono (by omega : m ≤ t)))
      rw [height, height, inter_eq_left.mpr sub, card_insert_of_notMem (fresh hu.sub),
        hu.size, card_erase_add_one hd]
      exact card_le_card inter_subset_left

private theorem rot {m : ℕ} {a b c : Edge} (h : Pack m a b c) : Pack m b c a := by
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := h
  exact ⟨v, w, u, hv, hw, hu, hvw, huv.symm, huw.symm⟩

/-- Schedule one late vertex into the last free position. -/
theorem pack (m : ℕ) (a b c : Edge) (size : a.card + b.card + c.card = m)
    (h : Fit a b c) : Pack m a b c := by
  induction m generalizing a b c with
  | zero =>
    have ha := card_eq_zero.mp (show a.card = 0 by omega)
    have hb := card_eq_zero.mp (show b.card = 0 by omega)
    have hc := card_eq_zero.mp (show c.card = 0 by omega)
    subst a b c
    have hp : Placed 0 ∅ ∅ := ⟨empty_subset _, rfl, fun _ => le_rfl⟩
    exact ⟨∅, ∅, ∅, hp, hp, hp, by simp⟩
  | succ m ih =>
    have step (x y z : Edge) (hs : x.card + y.card + z.card = m+1)
        (hf : Fit x y z) (hn : ¬ x ⊆ range m) : Pack (m+1) x y z := by
      obtain ⟨d, hd, hd'⟩ := not_subset.mp hn
      have hl := card_erase_add_one hd
      apply grow hd hd'
      apply ih _ _ _ (by omega)
      intro t
      have ht : height (x.erase d) t ≤ height x t :=
        card_le_card (inter_subset_inter (erase_subset d x) (by exact le_rfl))
      have := hf t
      omega
    by_cases ha : a ⊆ range m
    · by_cases hb : b ⊆ range m
      · have hc : ¬ c ⊆ range m := by
          intro hc
          have z := h m
          unfold height at z
          rw [inter_eq_left.mpr ha, inter_eq_left.mpr hb, inter_eq_left.mpr hc] at z
          omega
        exact rot (step c a b (by omega) (fun t => by have := h t; omega) hc)
      · exact rot (rot (step b c a (by omega) (fun t => by have := h t; omega) hb))
    · exact step a b c size h ha

/-- An integral shifted matching-free family on the r-layer. -/
structure Family (n r : ℕ) (F : Edge → Prop) : Prop where
  shift : ∀ a u, F a → u ⊆ range n → u.card = r → RightOf a u → F u
  free : ∀ u v w, F u → F v → F w → Disjoint u v → Disjoint u w → Disjoint v w → False

theorem no_triple {n r : ℕ} {F : Edge → Prop} (hf : Family n r F) (hn : 3*r ≤ n)
    {a b c : Edge} (ha : a.card = r) (hb : b.card = r) (hc : c.card = r)
    (h : Fit a b c) (fa : F a) (fb : F b) (fc : F c) : False := by
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := pack (3*r) a b c (by omega) h
  exact hf.free u v w (hf.shift a u fa (hu.sub.trans (range_mono hn)) (hu.size.trans ha) hu.earlier)
    (hf.shift b v fb (hv.sub.trans (range_mono hn)) (hv.size.trans hb) hv.earlier)
    (hf.shift c w fc (hw.sub.trans (range_mono hn)) (hw.size.trans hc) hw.earlier) huv huw hvw

theorem four_cut {n r : ℕ} {F : Edge → Prop} (hf : Family n r F) (hn : 3*r ≤ n)
    {a b c d : Edge} (ha : a.card = r) (hb : b.card = r) (hc : c.card = r) (hd : d.card = r)
    (abc : Fit a b c) (abd : Fit a b d) (acd : Fit a c d) (bcd : Fit b c d) :
    flag (F a) + flag (F b) + flag (F c) + flag (F d) ≤ 2 := by
  have h₁ := no_triple hf hn ha hb hc abc
  have h₂ := no_triple hf hn ha hb hd abd
  have h₃ := no_triple hf hn ha hc hd acd
  have h₄ := no_triple hf hn hb hc hd bcd
  unfold flag
  split_ifs <;> first | omega | tauto


private def row (j : ℕ) : List ℕ :=
  let head := match j with
    | 1 => [0,14,19,24,27,30]
    | 2 => [1,2,19,24,27,30]
    | 4 => [3,4,5,6,27,30]
    | _ => [6,7,8,9,10,11]
  (head ++ [35,38,41,46,49,52,55,58,63,66,69,72,75,78,81,84,87,90,93,96,99,102,
    105,108,111,114,117,120,123,124,127,130,133,136,139,140,143,146,147,150,153,154,
    157,160,161,164,165,166,167,168])

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
private def hits (l : List ℕ) (t : ℕ) : ℕ := (l.filter fun x => decide (x < t)).length

private theorem bridge {l : List ℕ} (hl : l.Nodup) (t : ℕ) :
    height l.toFinset t = hits l t := by
  rw [height, ← filter_mem_eq_inter, List.filter_toFinset,
    List.toFinset_card_of_nodup (hl.filter _)]
  simp only [mem_range, hits]

private def checkRow (l : List ℕ) (s : ℕ) : Prop :=
  l.Nodup ∧ l.length = 56 ∧ (∀ i ∈ l, i < 169) ∧ 0 < s ∧ s ≤ 169 ∧
    barrier s ≤ hits l s ∧ 3 * hits l s > s ∧
    ∀ t ∈ List.range 170, t < 2 * barrier t + hits l t

private instance (l : List ℕ) (s : ℕ) : Decidable (checkRow l s) := by
  unfold checkRow
  infer_instance

private theorem certified {l : List ℕ} {s : ℕ} (h : checkRow l s) :
    l.toFinset ∈ (range 169).powersetCard 56 ∧ weight barrier 169 l.toFinset = 2/3 := by
  obtain ⟨hl, len, sub, hs, hs', hu, ht, hh⟩ := h
  have hn : ¬ Pass threshold 169 l.toFinset := by
    intro hx
    have z : 3 * height l.toFinset s ≤ s := of_decide_eq_true (hx s hs hs')
    rw [bridge hl] at z
    omega
  have hb : Bonus barrier 169 l.toFinset := by
    refine ⟨?_, s, hs, hs', by rwa [bridge hl]⟩
    intro t _ hlt
    rw [bridge hl]
    exact decide_eq_true (hh t (List.mem_range.mpr (by omega)))
  refine ⟨mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr (sub i (List.mem_toFinset.mp hi)),
    (List.toFinset_card_of_nodup hl).trans len⟩, ?_⟩
  simp [weight, score, flag, hn, hb, one_add_one_eq_two]

private theorem fit_rows {a b c : List ℕ} {i j k : ℕ}
    (ha : checkRow a i) (hb : checkRow b j) (hc : checkRow c k)
    (test : ∀ t ∈ List.range 169, hits a t + hits b t + hits c t ≤ t) :
    Fit a.toFinset b.toFinset c.toFinset := by
  intro t
  by_cases ht : t < 169
  · rw [bridge ha.1, bridge hb.1, bridge hc.1]
    exact test t (List.mem_range.mpr ht)
  · have aux (l : List ℕ) (hl : l.Nodup) (z : l.length = 56) : height l.toFinset t ≤ 56 :=
      (card_le_card inter_subset_left).trans ((List.toFinset_card_of_nodup hl).trans z).le
    have := aux a ha.1 ha.2.1
    have := aux b hb.1 hb.2.1
    have := aux c hc.1 hc.2.1
    omega

private theorem first : checkRow (row 1) 1 := by decide +kernel
private theorem second : checkRow (row 2) 3 := by decide +kernel
private theorem third : checkRow (row 4) 7 := by decide +kernel
private theorem fourth : checkRow (row 6) 12 := by decide +kernel

/-- One concrete four-edge inequality separates this fractional point
from every integral shifted matching-free family. -/
theorem separated :
    ∃ a ∈ (range 169).powersetCard 56, ∃ b ∈ (range 169).powersetCard 56,
    ∃ c ∈ (range 169).powersetCard 56, ∃ d ∈ (range 169).powersetCard 56,
      (∀ F, Family 169 56 F → flag (F a) + flag (F b) + flag (F c) + flag (F d) ≤ 2) ∧
      2 < weight barrier 169 a + weight barrier 169 b +
        weight barrier 169 c + weight barrier 169 d := by
  obtain ⟨ha, wa⟩ := certified first
  obtain ⟨hb, wb⟩ := certified second
  obtain ⟨hc, wc⟩ := certified third
  obtain ⟨hd, wd⟩ := certified fourth
  refine ⟨_, ha, _, hb, _, hc, _, hd, fun F hf => ?_, ?_⟩
  · exact four_cut hf (by decide) (mem_powersetCard.mp ha).2 (mem_powersetCard.mp hb).2
      (mem_powersetCard.mp hc).2 (mem_powersetCard.mp hd).2
      (fit_rows first second third (by decide +kernel))
      (fit_rows first second fourth (by decide +kernel))
      (fit_rows first third fourth (by decide +kernel))
      (fit_rows second third fourth (by decide +kernel))
  · rw [wa, wb, wc, wd]
    decide +kernel

end MatchingGap
