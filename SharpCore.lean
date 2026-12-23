module
public import NineRankCoverageCore
@[expose] public section
namespace NinePiles.Sharp
open Finset

/-- A certificate splits on integer gaps and the small budget. -/
inductive Cut where
  | leaf (k l : ℕ) (ts : Terms)
  | fork (j : Rank) (a : ℕ) (tie apart : Cut)
  | budget (small large : Cut)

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
  refine sum_subset ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp ha).2 hij⟩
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

abbrev Bounds := Rank → ℤ

def bill (ts : Terms) (k : ℕ) (lo hi : Bounds) (j : Rank) : ℤ :=
  delta ts k j * (if 0 ≤ delta ts k j then lo j else hi j)

def valid (ts : Terms) (k l : ℕ) (lo hi : Bounds) (n : ℤ) (small : Bool) : Prop :=
  let c := cost (packetCost ts)
  l ≤ k ∧ 3*(l : ℤ) ≤ c ∧ (c = 3*(l : ℤ) ∨ small = true) ∧
  (∀ j : Rank, 0 ≤ delta ts k j ∨ 0 ≤ hi j) ∧
  10*(l : ℤ) + 26*(c-3*l) < n*((k : ℤ)-l) + ∑ j : Rank, bill ts k lo hi j
instance (ts : Terms) (k l : ℕ) (lo hi : Bounds) (n : ℤ) (small : Bool) :
    Decidable (valid ts k l lo hi n small) := by
  unfold valid
  
  infer_instance

def check (p : Rank → Rank) (lo hi : Bounds) (n : ℤ) (small : Bool) : Cut → Bool
  | .leaf k l ts => decide (valid ts k l lo hi n small) &&
      ts.all (fun e => chainOK p (fun j => decide (hi j = 0)) (termMask e.1))
  | .fork j a b c => check p lo (Function.update hi j a) n small b &&
      check p (Function.update lo j ((a:ℤ)+1)) hi n small c
  | .budget b c => check p lo hi n true b && check p lo hi 73 small c

theorem exclude (ts : Terms) (k l : ℕ) (lo hi : Bounds) (n : ℤ) (small : Bool)
    (hv : valid ts k l lo hi n small)
    (d : Rank → ℤ) (S : ℤ) (hn : n ≤ total d) (hs : 3*S ≤ total d + 10)
    (hsm : small = true → S ≤ 26)
    (hp : ∀ j, lo j ≤ d j) (hz : ∀ j, 0 ≤ hi j → d j ≤ hi j)
    (hcap : ∀ i : Fin ts.length, weight d (packetMask ts i) ≤ S) : False := by
  obtain ⟨hl,hc,hcs,hcov,hloss⟩ := hv
  have h1 : ∑ i, packetCost ts i * weight d (packetMask ts i) ≤ cost (packetCost ts) * S := by
    unfold cost
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcap i) (by unfold packetCost; positivity)
  rw [weighted_transpose] at h1
  have h2 : (k : ℤ) * total d + ∑ j : Rank, bill ts k lo hi j ≤
      ∑ j : Rank, coverage (packetMask ts) (packetCost ts) j * d j := by
    unfold total
    rw [weight_transpose,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hh : bill ts k lo hi j ≤ delta ts k j * d j := by
      unfold bill
      split
      next h => exact mul_le_mul_of_nonneg_left (hp j) h
      next h => exact mul_le_mul_of_nonpos_left (hz j ((hcov j).resolve_left h)) (le_of_not_ge h)
    unfold delta at hh
    linarith only [hh]
  have h3 := mul_le_mul_of_nonneg_left hn (show 0 ≤ (k:ℤ)-l by omega)
  have h4 := mul_le_mul_of_nonneg_left hs (show 0 ≤ (l:ℤ) by positivity)
  have h5 : (cost (packetCost ts)-3*l)*S ≤ (cost (packetCost ts)-3*l)*26 := by
    rcases hcs with h|h
    · rw [h,sub_self,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (hsm h) (sub_nonneg.mpr hc)
  linarith only [h2.trans h1, hloss,h3,h4,h5]

theorem check_sound (p : Equiv.Perm Rank) (x : Rank → ℤ) (hw : Monotone (x ∘ p))
    (S : ℤ) (cap : Piles.Cap (k := 3) x S)
    (hd : ∀ i, 0 ≤ gaps (x ∘ p) i)
    (hs : 3*S ≤ total (gaps (x ∘ p)) + 10)
    (hb : S ≤ 26 ∨ 73 ≤ total (gaps (x ∘ p)))
    (c : Cut) (lo hi : Bounds) (n : ℤ) (small : Bool)
    (hn : n ≤ total (gaps (x ∘ p))) (hsm : small = true → S ≤ 26)
    (hp : ∀ i, lo i ≤ gaps (x ∘ p) i)
    (hz : ∀ i, 0 ≤ hi i → gaps (x ∘ p) i ≤ hi i)
    (h : check p lo hi n small c = true) : False := by
  induction c generalizing lo hi n small with
  | leaf k l ts =>
    rw [check, Bool.and_eq_true] at h
    apply exclude ts k l lo hi n small (of_decide_eq_true h.1) _ S hn hs hsm hp hz
    intro i
    refine chainOK_sound p x hw S cap (fun j => decide (hi j = 0)) ?_
      _ (List.all_eq_true.mp h.2 (termAt ts i) (List.get_mem _ _))
    intro j hj
    have he : hi j = 0 := of_decide_eq_true hj
    exact le_antisymm ((hz j he.ge).trans he.le) (hd j)
  | fork j a b c ib ic =>
    rw [check, Bool.and_eq_true] at h
    by_cases he : gaps (x ∘ p) j ≤ a
    · refine ib _ _ _ _ hn hsm hp ?_ h.1
      intro i
      by_cases e : i = j
      · subst i
        simp [he]
      · simpa [Function.update_of_ne e] using hz i
    · refine ic _ _ _ _ hn hsm ?_ hz h.2
      intro i
      by_cases e : i = j
      · subst i
        rw [Function.update_self]
        omega
      · simpa [Function.update_of_ne e] using hp i
  | budget b c ib ic =>
    rw [check, Bool.and_eq_true] at h
    rcases hb with h'|h'
    · exact ib _ _ _ _ hn (fun _ => h') hp hz h.1
    · exact ic _ _ _ _ h' hsm hp hz h.2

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
    have heq : gaps (x ∘ Tuple.sort x) j =
        (x ∘ Tuple.sort x) j - (x ∘ Tuple.sort x) (j-1) := by
      unfold gaps
      split
      · contradiction
      · rfl
    rw [heq] at hn ⊢
    omega
  next => exact hn

end NinePiles.Sharp
