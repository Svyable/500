module
public import SharpCore
@[expose] public section
namespace NinePiles.Sharp
open Finset
abbrev Packet := Option ((ℕ × Terms) ⊕ Cut)
def low : Bounds := fun _ => 0
def high : Bounds := fun _ => -1

def good : Packet → Bool
  | some (.inl (l,ts)) => decide (valid ts 2162160 l low high 66 false)
  | _ => true

def accepts (p : List Rank) : Packet → Bool
  | none => decide (¬ rankLongFn (asFn p))
  | some (.inl (_,ts)) => ts.all (fun e => fastChain (asFn p) (termMask e.1))
  | some (.inr c) => check (asFn p) (floorD (initial (asFn p))) high 66 false c

def OK (p : List Rank) (t : Packet) : Prop := good t = true ∧ accepts p t = true

theorem lookup (d : Array Packet) (h : d.toList.all good = true)
    (i : ℕ) : good (d[i]?.getD none) = true := by
  by_cases hi : i < d.size
  · simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using
      List.all_eq_true.mp h d[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hi),good]

theorem shardProof (a b c : Rank) (d : Array Packet) (keys : List ℕ)
    (hlen : keys.length = (shard a b c).length)
    (hgood : d.toList.all good = true)
    (hcheck : ((shard a b c).zip (keys.map (fun i => d[i]?.getD none))).all
      (fun r => accepts r.1 r.2) = true) :
    ∀ p ∈ shard a b c, ∃ t, OK p t := by
  intro p hp
  let ts := keys.map (fun i => d[i]?.getD none)
  have hm : ((shard a b c).zip ts).map Prod.fst = shard a b c := by
    simp [List.map_fst_zip,ts,hlen]
  rw [← hm] at hp
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hp
  have ht : r.2 ∈ ts := (List.of_mem_zip hr).2
  obtain ⟨i,_,hi⟩ := List.mem_map.mp ht
  refine ⟨r.2,?_,?_⟩
  · rw [← hi]
    exact lookup d hgood i
  · rw [← he]
    exact List.all_eq_true.mp hcheck r hr

def Complete : Prop := ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
    ∀ p ∈ shard a b c, ∃ t, OK p t

theorem noIncreasing (H : Complete) (x : Rank → ℤ) (hx : ∀ i, 0 ≤ x i) (S : ℤ)
    (cap : Piles.Cap (k := 3) x S) (hn : 66 ≤ ∑ i, x i) (hs : 3*S ≤ (∑ i, x i) + 10)
    (u : Mask) (h4 : 4 ≤ u.card) (hu : Piles.Chain (Piles.up (k := 3) x) u)
    (hb : S ≤ 26 ∨ 73 ≤ ∑ i, x i) : False := by
  let p := Tuple.sort x
  have hlong : rankLong p := sorted_long x u hu h4
  have hw : Monotone (x ∘ p) := Tuple.monotone_sort x
  have he : total (gaps (x ∘ p)) = ∑ i, x i := by
    unfold total
    rw [weight_gaps]
    exact Equiv.sum_comp p x
  rw [← he] at hn hs hb
  obtain ⟨t,hg,hc⟩ := H (p 0) (p 1) (p 2) (p.injective.ne (by decide))
    (p.injective.ne (by decide)) (p.injective.ne (by decide)) _ (positions_in_shard p)
  rcases t with _ | (⟨l,ts⟩ | c)
  · change decide (¬rankLongFn (asFn (positions p))) = true at hc
    simp only [asFn_positions] at hc
    exact (of_decide_eq_true hc) ((rankLong_iff_fn p).mp hlong)
  · change ts.all (fun e => fastChain (asFn (positions p)) (termMask e.1)) = true at hc
    rw [asFn_positions] at hc
    refine exclude ts 2162160 l low high 66 false (of_decide_eq_true hg) _ S hn hs (by simp) ?_ ?_ ?_
    · intro j
      exact gaps_nonneg _ hw (hx _) j
    · simp [high]
    · intro i
      exact rankChain_cap p x hw S cap _
        (fastChain_sound (List.all_eq_true.mp hc (termAt ts i) (List.get_mem _ _)))
  · change check (asFn (positions p)) (floorD (initial (asFn (positions p)))) high 66 false c = true at hc
    rw [asFn_positions] at hc
    exact check_sound p x hw S cap (gaps_nonneg _ hw (hx _)) hs hb c _ high 66 false hn
      (by simp) (initial_bound x hx) (by simp [high]) hc

/-- Every long chain costs at least eleven units of 3S - N, except in
the region N ≤ 65 or S ≥ 27 with N ≤ 72. -/
theorem longPenalty (H : Complete) (x : Rank → ℤ) (hx : ∀ i, 0 ≤ x i) (S : ℤ)
    (cap : Piles.Cap (k := 3) x S) (hn : 66 ≤ ∑ i, x i)
    (hb : S ≤ 26 ∨ 73 ≤ ∑ i, x i)
    (u : Mask) (h4 : 4 ≤ u.card)
    (hu : Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u) :
    (∑ i, x i) + 11 ≤ 3*S := by
  by_contra! bad
  have hs : 3*S ≤ (∑ i, x i) + 10 := by omega
  rcases hu with h|h
  · exact noIncreasing H x hx S cap hn hs u h4 h hb
  · have he : ∑ i, (x ∘ Fin.revPerm) i = ∑ i, x i := Equiv.sum_comp Fin.revPerm x
    exact noIncreasing H (x ∘ Fin.revPerm) (fun i => hx _) S (reverse_cap x S cap)
      (he.symm ▸ hn) (by rw [he]; exact hs) (u.map Fin.revPerm.toEmbedding)
      (by simpa using h4) (reverse_up x u h) (by rw [he]; exact hb)

/-- The block threshold in the fixed-total weak integer game. -/
theorem exactBlock (H : Complete) (B : ℤ) (r : ℕ) (hn : 66 ≤ 9*B+r) (hr : r < 9) :
    IsLeast (payout (9*B+r)) (predicted (9*B+r)) := by
  refine ⟨attain_prediction B r (by omega) hr,?_⟩
  rintro S ⟨x,hx,hm,hcap⟩
  let s : ℕ := if r = 0 then 0 else if r = 1 then 1 else if r ≤ 4 then 2 else 3
  have hs : s ≤ 3 := by unfold s; split_ifs <;> omega
  have hleast (t : ℕ) (ht : t < s) : t*t < r := by
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl|rfl|rfl <;> unfold s at ht <;> split_ifs at ht <;> omega
  have he : predicted (9*B+r) = (↑(3:ℕ):ℤ)*B+Piles.tri 3+s := by
    rw [Piles.tri_eq]
    unfold predicted s
    have hdiv : (9*B+(r:ℤ))/9 = B := by omega
    have hmod : (9*B+(r:ℤ))%9 = r := by omega
    rw [hdiv,hmod]
    split_ifs <;> omega
  rw [he]
  by_contra! bad
  have hsmall : ∀ u, Piles.Chain (Piles.up (k := 3) x) u ∨ Piles.Chain (Piles.down (k := 3) x) u → u.card ≤ 3 := by
    intro u hu
    by_contra! hbig
    have ht : Piles.tri 3 = 3 := by decide
    rw [ht] at bad
    unfold s at bad
    have hb : S ≤ 26 ∨ 73 ≤ ∑ i, x i := by
      rw [hm]
      split_ifs at bad <;> omega
    have hratio := longPenalty H x hx S hcap (by rwa [hm]) hb u (by omega) hu
    rw [hm] at hratio
    split_ifs at bad <;> omega
  exact (not_le_of_gt bad) (Piles.grid_bound (k := 3) (by decide) hx (by simpa using hm) hcap hsmall hs hleast)

theorem exactTotal (H : Complete) (N : ℤ) (hn : 66 ≤ N) :
    IsLeast (payout N) (predicted N) := by
  let B := N / 9
  let r := (N % 9).toNat
  have hr : r < 9 := by dsimp [r]; omega
  have he : 9*B+(r:ℤ) = N := by dsimp [B,r]; omega
  simpa only [he] using exactBlock H B r (by rwa [he]) hr

theorem sharpThreshold (H : Complete) (B : ℤ) :
    (∀ N : ℤ, 9*B ≤ N → IsLeast (payout N) (predicted N)) ↔ 8 ≤ B :=
  ⟨threshold_necessary B, fun hb N hn => exactTotal H N (by omega)⟩

#print axioms longPenalty
#print axioms sharpThreshold
end NinePiles.Sharp
