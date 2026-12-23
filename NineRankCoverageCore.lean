module
public import NineSorting
public import Mathlib.Data.List.Permutation
@[expose] public section
namespace NinePiles
open Finset

/-- Chronological position list ordered by sorted rank. -/
def positions (p : Equiv.Perm Rank) : List Rank := List.ofFn p

theorem positions_perm (p : Equiv.Perm Rank) : (positions p).Perm (List.finRange 9) := by
  unfold positions
  rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr p.injective) (List.nodup_finRange _)]
  intro i
  simpa only [List.mem_ofFn, List.mem_finRange, iff_true] using p.surjective i

def rankChainFn (p : Rank → Rank) (m : Mask) : Prop :=
  (∀ i ∈ m, ∀ j ∈ m, i < j → p i < p j) ∨
  (∀ i ∈ m, ∀ j ∈ m, i < j → p j < p i)

instance (p : Rank → Rank) (m : Mask) : Decidable (rankChainFn p m) := by
  unfold rankChainFn
  infer_instance

def rankLongFn (p : Rank → Rank) : Prop :=
  ∃ m : Mask, m.card = 4 ∧ rankChainFn p m

instance (p : Rank → Rank) : Decidable (rankLongFn p) := by unfold rankLongFn; infer_instance

theorem rankLong_iff_fn (p : Equiv.Perm Rank) : rankLong p ↔ rankLongFn p := by
  constructor
  · rintro ⟨m,hm,hc⟩
    obtain ⟨v,hv,hvcard⟩ := exists_subset_card_eq hm
    refine ⟨v,hvcard,?_⟩
    rcases hc with hc | hc
    · exact Or.inl (fun i hi j hj hij => hc i (hv hi) j (hv hj) hij)
    · exact Or.inr (fun i hi j hj hij => hc i (hv hi) j (hv hj) hij)
  · rintro ⟨m,hm,hc⟩
    exact ⟨m,hm.ge,hc⟩

def asFn (p : List Rank) (i : Rank) : Rank := p[i.val]?.getD 0

theorem asFn_positions (p : Equiv.Perm Rank) : asFn (positions p) = p := by
  funext i
  fin_cases i <;> rfl

/-- Finite certificate coverage, stated as a list predicate without relying
on an enumeration of arbitrary integer pile weights. -/
def rowOK (p : List Rank) (t : Option Terms) : Prop :=
  match t with
  | none => ¬ rankLongFn (asFn p)
  | some ts => goodRank ts ∧ ∀ i : Fin ts.length, rankChainFn (asFn p) (packetMask ts i)

instance (p : List Rank) (t : Option Terms) : Decidable (rowOK p t) := by
  cases t <;> unfold rowOK <;> infer_instance

theorem complete_from_lists
    (L : List (List Rank × Option Terms))
    (hcov : ∀ p : List Rank, p.Perm (List.finRange 9) → ∃ t, (p,t) ∈ L)
    (hvalid : ∀ r ∈ L, rowOK r.1 r.2) :
    rankCoverage := by
  intro p hp
  obtain ⟨t, ht⟩ := hcov (positions p) (positions_perm p)
  have h := hvalid (positions p,t) ht
  cases t with
  | none =>
    change ¬ rankLongFn (asFn (positions p)) at h
    rw [asFn_positions] at h
    exact False.elim (h ((rankLong_iff_fn p).mp hp))
  | some t =>
    change goodRank t ∧ ∀ i : Fin t.length, rankChainFn (asFn (positions p)) (packetMask t i) at h
    rw [asFn_positions] at h
    exact ⟨t,h.1,h.2⟩

#print axioms complete_from_lists
end NinePiles

namespace NinePiles
def remaining (a b c : Rank) : List Rank :=
  (List.finRange 9).filter (fun i => i != a && i != b && i != c)
def shard (a b c : Rank) : List (List Rank) :=
  (remaining a b c).permutations'.map (fun t => a :: b :: c :: t)

theorem positions_in_shard (p : Equiv.Perm Rank) :
    positions p ∈ shard (p 0) (p 1) (p 2) := by
  have h := (positions_perm p).filter (fun i => i != p 0 && i != p 1 && i != p 2)
  let tail : List Rank := [p 3,p 4,p 5,p 6,p 7,p 8]
  have he : (positions p).filter (fun i => i != p 0 && i != p 1 && i != p 2) = tail := by
    simp [positions, tail, p.injective.eq_iff]
  rw [he] at h
  have hp : tail ∈ (remaining (p 0) (p 1) (p 2)).permutations' := List.mem_permutations'.mpr h
  exact List.mem_map.mpr ⟨tail, hp, rfl⟩

#print axioms positions_in_shard
end NinePiles

namespace NinePiles
/-- A shard only needs an ordered list of certificate packets, not a
duplicate copy of the permutation list. -/
theorem shard_sound (a b c : Rank) (ts : List (Option Terms))
    (hlen : ts.length = (shard a b c).length)
    (hcheck : ((shard a b c).zip ts).all (fun r => decide (rowOK r.1 r.2)) = true) :
    ∀ p ∈ shard a b c, ∃ t, rowOK p t := by
  intro p hp
  have hm : ((shard a b c).zip ts).map Prod.fst = shard a b c := by simp [List.map_fst_zip, hlen]
  rw [← hm] at hp
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hp
  exact ⟨r.2, he ▸ of_decide_eq_true (List.all_eq_true.mp hcheck r hr)⟩

theorem coverage_from_shards
    (data : Rank → Rank → Rank → List (Option Terms))
    (hlen : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      (data a b c).length = (shard a b c).length)
    (hcheck : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      ((shard a b c).zip (data a b c)).all (fun r => decide (rowOK r.1 r.2)) = true) :
    rankCoverage := by
  intro p hp
  have hab : p 0 ≠ p 1 := p.injective.ne (by decide)
  have hac : p 0 ≠ p 2 := p.injective.ne (by decide)
  have hbc : p 1 ≠ p 2 := p.injective.ne (by decide)
  obtain ⟨t,ht⟩ := shard_sound (p 0) (p 1) (p 2) _ (hlen _ _ _ hab hac hbc)
    (hcheck _ _ _ hab hac hbc) _ (positions_in_shard p)
  cases t with
  | none =>
    change ¬ rankLongFn (asFn (positions p)) at ht
    rw [asFn_positions] at ht
    exact False.elim (ht ((rankLong_iff_fn p).mp hp))
  | some t =>
    change goodRank t ∧ ∀ i : Fin t.length, rankChainFn (asFn (positions p)) (packetMask t i) at ht
    rw [asFn_positions] at ht
    exact ⟨t,ht.1,ht.2⟩

#print axioms coverage_from_shards
end NinePiles

namespace NinePiles
def rankList (m : Mask) : List Rank := (List.finRange 9).filter (fun i => decide (i ∈ m))
def fastChain (p : Rank → Rank) (m : Mask) : Bool :=
  let l := rankList m
  l.all (fun i => l.all (fun j => decide (i < j → p i < p j))) ||
  l.all (fun i => l.all (fun j => decide (i < j → p j < p i)))

theorem mem_rankList (m : Mask) (i : Rank) : i ∈ rankList m ↔ i ∈ m := by simp [rankList]

theorem fastChain_sound {p : Rank → Rank} {m : Mask} (h : fastChain p m = true) : rankChainFn p m := by
  have h' := Bool.or_eq_true_iff.mp h
  rcases h' with h'|h'
  · left
    intro i hi j hj hij
    have h1 := List.all_eq_true.mp h' i ((mem_rankList m i).mpr hi)
    have h2 := List.all_eq_true.mp h1 j ((mem_rankList m j).mpr hj)
    exact (of_decide_eq_true h2) hij
  · right
    intro i hi j hj hij
    have h1 := List.all_eq_true.mp h' i ((mem_rankList m i).mpr hi)
    have h2 := List.all_eq_true.mp h1 j ((mem_rankList m j).mpr hj)
    exact (of_decide_eq_true h2) hij

def rowChainCheck (p : List Rank) (t : Option Terms) : Bool :=
  match t with
  | none => decide (¬rankLongFn (asFn p))
  | some ts => ts.all (fun e => fastChain (asFn p) (termMask e.1))

def packetGood (t : Option Terms) : Bool :=
  match t with
  | none => true
  | some ts => decide (goodRank ts)

theorem rowChain_sound {p : List Rank} {t : Option Terms}
    (hc : rowChainCheck p t = true) (hg : packetGood t = true) : rowOK p t := by
  cases t with
  | none => exact of_decide_eq_true hc
  | some ts =>
    refine ⟨of_decide_eq_true hg,?_⟩
    intro i
    exact fastChain_sound (List.all_eq_true.mp hc (termAt ts i) (List.get_mem _ _))

theorem shard_fast_sound (a b c : Rank) (ts : List (Option Terms))
    (hlen : ts.length = (shard a b c).length)
    (hgood : ts.all packetGood = true)
    (hcheck : ((shard a b c).zip ts).all (fun r => rowChainCheck r.1 r.2) = true) :
    ∀ p ∈ shard a b c, ∃ t, rowOK p t := by
  intro p hp
  have hm : ((shard a b c).zip ts).map Prod.fst = shard a b c := by simp [List.map_fst_zip, hlen]
  rw [← hm] at hp
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hp
  have ht : r.2 ∈ ts := List.of_mem_zip hr |>.2
  exact ⟨r.2, he ▸ rowChain_sound (List.all_eq_true.mp hcheck r hr) (List.all_eq_true.mp hgood r.2 ht)⟩

#print axioms shard_fast_sound
end NinePiles

namespace NinePiles
theorem packetGood_lookup (d : Array (Option Terms)) (h : d.toList.all packetGood = true)
    (i : ℕ) : packetGood (d[i]?.getD none) = true := by
  by_cases hi : i < d.size
  · simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using
      List.all_eq_true.mp h d[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hi),packetGood]

theorem shard_fast_dict_sound (a b c : Rank) (d : Array (Option Terms)) (keys : List ℕ)
    (hlen : keys.length = (shard a b c).length)
    (hgood : d.toList.all packetGood = true)
    (hcheck : ((shard a b c).zip (keys.map (fun i => d[i]?.getD none))).all
      (fun r => rowChainCheck r.1 r.2) = true) :
    ∀ p ∈ shard a b c, ∃ t, rowOK p t := by
  apply shard_fast_sound a b c _ (by simpa using hlen) _ hcheck
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact packetGood_lookup d hgood i

theorem coverage_from_shard_sound
    (hshard : ∀ a b c : Rank, a ≠ b → a ≠ c → b ≠ c →
      ∀ p ∈ shard a b c, ∃ t, rowOK p t) : rankCoverage := by
  intro p hp
  have hab : p 0 ≠ p 1 := p.injective.ne (by decide)
  have hac : p 0 ≠ p 2 := p.injective.ne (by decide)
  have hbc : p 1 ≠ p 2 := p.injective.ne (by decide)
  obtain ⟨t,ht⟩ := hshard _ _ _ hab hac hbc _ (positions_in_shard p)
  cases t with
  | none =>
    change ¬ rankLongFn (asFn (positions p)) at ht
    rw [asFn_positions] at ht
    exact False.elim (ht ((rankLong_iff_fn p).mp hp))
  | some t =>
    change goodRank t ∧ ∀ i : Fin t.length, rankChainFn (asFn (positions p)) (packetMask t i) at ht
    rw [asFn_positions] at ht
    exact ⟨t,ht.1,ht.2⟩

#print axioms coverage_from_shard_sound
end NinePiles
