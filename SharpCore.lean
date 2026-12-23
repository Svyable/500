module
public import NineRankCoverageCore
@[expose] public section
namespace NinePiles.Sharp
open Finset

/-- A certificate splits only on equality versus a positive adjacent gap. -/
inductive Cut where
  | leaf (k l : ℕ) (ts : Terms)
  | fork (j : Rank) (tie apart : Cut)

abbrev Flags := Rank → Bool
def floorD (pos : Flags) (i : Rank) : ℤ := if pos i then 1 else 0

def weakDown (p : Rank → Rank) (z : Flags) (m : Mask) : Prop :=
  ∀ i ∈ m, ∀ j ∈ m, i < j → p j < p i ∨ ∀ k : Rank, i < k → k ≤ j → z k = true
instance (p : Rank → Rank) (z : Flags) (m : Mask) : Decidable (weakDown p z m) := by
  unfold weakDown
  infer_instance

def chainOK (p : Rank → Rank) (z : Flags) (m : Mask) : Bool :=
  fastChain p m || decide (weakDown p z m)

theorem flat (w : Rank → ℤ) (i j : Rank) (hij : i ≤ j)
    (h : ∀ k : Rank, i < k → k ≤ j → gaps w k = 0) : w i = w j := by
  rw [← coordinate_gaps w i, ← coordinate_gaps w j]
  unfold coordinate
  apply sum_subset (filter_subset_filter _ (fun _ ha => le_trans ha hij))
  intro k hk hki
  exact h k (lt_of_not_ge fun he => hki (mem_filter.mpr ⟨mem_univ _,he⟩)) (mem_filter.mp hk).2

theorem chainOK_sound (p : Equiv.Perm Rank) (x : Rank → ℤ)
    (hw : Monotone (x ∘ p)) (S : ℤ) (cap : Piles.Cap (k := 3) x S)
    (z : Flags) (hz : ∀ i, z i = true → gaps (x ∘ p) i = 0)
    (m : Mask) (h : chainOK p z m = true) : weight (gaps (x ∘ p)) m ≤ S := by
  rcases Bool.or_eq_true_iff.mp h with ha|hb
  · exact rankChain_cap p x hw S cap m (fastChain_sound ha)
  have hd := of_decide_eq_true hb
  rw [weight_gaps]
  have he : ∑ i ∈ m, (x ∘ p) i = ∑ j ∈ m.map p.toEmbedding, x j := by simp [sum_map]
  rw [he]
  apply cap
  right
  have aux (i : Rank) (hi : i ∈ m) (j : Rank) (hj : j ∈ m) (lt : i < j) :
      Piles.down (k := 3) x (p i) (p j) ∨ Piles.down (k := 3) x (p j) (p i) := by
    rcases hd i hi j hj lt with ht|ht
    · exact Or.inr ⟨ht,hw lt.le⟩
    have eq := flat (x ∘ p) i j lt.le (fun k a b => hz k (ht k a b))
    rcases lt_or_gt_of_ne (p.injective.ne lt.ne) with hlt|hlt
    · exact Or.inl ⟨hlt,eq.ge⟩
    · exact Or.inr ⟨hlt,eq.le⟩
  intro a ha b hb' ne
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hb'
  rcases lt_or_gt_of_ne (show i ≠ j from fun h' => ne (congrArg p h')) with lt|lt
  · exact aux i hi j hj lt
  · exact (aux j hj i hi lt).symm

def delta (ts : Terms) (k : ℕ) (j : Rank) : ℤ :=
  coverage (packetMask ts) (packetCost ts) j - k * suffix j univ

def valid (ts : Terms) (k l : ℕ) (z pos : Flags) : Prop :=
  l ≤ k ∧ cost (packetCost ts) = 3*(l : ℤ) ∧
  (∀ j : Rank, 0 ≤ delta ts k j ∨ z j = true) ∧
  10*(l : ℤ) < 66*((k : ℤ)-l) + ∑ j : Rank, delta ts k j * floorD pos j
instance (ts : Terms) (k l : ℕ) (z pos : Flags) : Decidable (valid ts k l z pos) := by
  unfold valid
  infer_instance

def check (p : Rank → Rank) (z pos : Flags) : Cut → Bool
  | .leaf k l ts => decide (valid ts k l z pos) &&
      ts.all (fun e => chainOK p z (termMask e.1))
  | .fork j a b => check p (Function.update z j true) pos a &&
      check p z (Function.update pos j true) b

theorem exclude (ts : Terms) (k l : ℕ) (z pos : Flags) (hv : valid ts k l z pos)
    (d : Rank → ℤ) (S : ℤ) (hn : 66 ≤ total d) (hs : 3*S ≤ total d + 10)
    (hp : ∀ j, floorD pos j ≤ d j) (hz : ∀ j, z j = true → d j = 0)
    (hcap : ∀ i : Fin ts.length, weight d (packetMask ts i) ≤ S) : False := by
  obtain ⟨hl,hc,hcov,hloss⟩ := hv
  have h1 : ∑ i, packetCost ts i * weight d (packetMask ts i) ≤ cost (packetCost ts) * S := by
    unfold cost
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcap i) (by unfold packetCost; positivity)
  rw [weighted_transpose,hc] at h1
  have h2 : (k : ℤ) * total d + ∑ j : Rank, delta ts k j * floorD pos j ≤
      ∑ j : Rank, coverage (packetMask ts) (packetCost ts) j * d j := by
    unfold total
    rw [weight_transpose,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hh : delta ts k j * floorD pos j ≤ delta ts k j * d j := by
      rcases hcov j with h|h
      · exact mul_le_mul_of_nonneg_left (hp j) h
      · have h0 := hz j h
        have hf : floorD pos j = 0 := le_antisymm ((hp j).trans h0.le) (by unfold floorD; split <;> norm_num)
        rw [hf,h0]
    unfold delta at *
    linarith only [hh]
  have h3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (k:ℤ)-l by omega)
  have h4 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (l:ℤ) by positivity)
  linarith only [h2.trans h1, hloss,h3,h4]

theorem check_sound (p : Equiv.Perm Rank) (x : Rank → ℤ) (hw : Monotone (x ∘ p))
    (S : ℤ) (cap : Piles.Cap (k := 3) x S)
    (hn : 66 ≤ total (gaps (x ∘ p))) (hs : 3*S ≤ total (gaps (x ∘ p)) + 10)
    (c : Cut) (z pos : Flags) (hz : ∀ i, z i = true → gaps (x ∘ p) i = 0)
    (hp : ∀ i, floorD pos i ≤ gaps (x ∘ p) i)
    (h : check p z pos c = true) : False := by
  induction c generalizing z pos with
  | leaf k l ts =>
    rw [check, Bool.and_eq_true] at h
    apply exclude ts k l z pos (of_decide_eq_true h.1) _ S hn hs hp hz
    intro i
    exact chainOK_sound p x hw S cap z hz _ (List.all_eq_true.mp h.2 (termAt ts i) (List.get_mem _ _))
  | fork j a b ia ib =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : gaps (x ∘ p) j = 0
    · apply ia _ _ _ hp h.1
      intro i hi
      by_cases e : i = j
      · exact e.symm ▸ he
      · exact hz i (by simpa [Function.update_of_ne e] using hi)
    · apply ib _ _ hz _ h.2
      intro i
      by_cases e : i = j
      · subst i
        have hh := hp j
        unfold floorD at *
        simp only [Function.update_self, ↓reduceIte]
        split at hh <;> omega
      · simpa [floorD,Function.update_of_ne e] using hp i

def initial (p : Rank → Rank) (j : Rank) : Bool :=
  decide (j.val ≠ 0 ∧ p j < p (j-1))

theorem initial_bound (x : Rank → ℤ) (hx : ∀ i, 0 ≤ x i) (j : Rank) :
    floorD (initial (Tuple.sort x)) j ≤ gaps (x ∘ Tuple.sort x) j := by
  have h := (Tuple.eq_sort_iff (f := x) (σ := Tuple.sort x)).mp rfl
  have hn := gaps_nonneg _ h.1 (hx _) j
  unfold floorD
  split
  next he =>
    obtain ⟨hj,ht⟩ := of_decide_eq_true he
    have hlt : j-1 < j := by fin_cases j <;> first | decide | exact (hj rfl).elim
    have hne : (x ∘ Tuple.sort x) (j-1) ≠ (x ∘ Tuple.sort x) j :=
      fun eq => (not_lt_of_ge (h.2 _ _ hlt eq).le) ht
    simp only [gaps,if_neg hj] at hn ⊢
    omega
  next => exact hn

end NinePiles.Sharp
