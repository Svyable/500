import Atlas

/-!
A packing certificate for simultaneous interval constraints. All intervals
are half-open. The right endpoint of the preceding witness is at most
the left endpoint of the next interval. The proof only needs monotonicity
of the capacity as a function of interval length.
-/

namespace PrimePatterns.Intervals
open Finset

def part (A : Finset ℕ) (l r : ℕ) := A.filter fun a => l ≤ a ∧ a < r

def pre (A : Finset ℕ) (r : ℕ) := part A 0 r

def Legal (c : ℕ → ℕ) (B : Finset ℕ) : Prop :=
  ∀ l r, (part B l r).card ≤ c (r-l)

/-- A disjoint family of windows ending by n, of total excess d.
The spare space after the last window permits gaps in the family. -/
inductive Packing (A : Finset ℕ) (c : ℕ → ℕ) : ℕ → ℕ → Prop
  | nil (n) : Packing A c n 0
  | next {l r n d} (h : Packing A c l d) (hl : l < r) (hr : r ≤ n) :
      Packing A c n (d + ((part A l r).card - c (r-l)))

variable {A B : Finset ℕ} {l r n d : ℕ} {c : ℕ → ℕ}

private theorem pre_mem {a : ℕ} : a ∈ pre A n ↔ a ∈ A ∧ a < n := by
  simp [pre, part]

private theorem split_pre (A : Finset ℕ) (h : l ≤ r) :
    (pre A r).card = (pre A l).card + (part A l r).card := by
  have hu : pre A r = pre A l ∪ part A l r := by
    ext a
    simp only [mem_union, pre_mem, part, mem_filter]
    by_cases ha : a ∈ A <;> simp [ha]; omega
  have hd : Disjoint (pre A l) (part A l r) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact Nat.not_le_of_gt (pre_mem.mp ha).2 (mem_filter.mp hb).2.1
  rw [hu, card_union_of_disjoint hd]

private theorem sub_count (h : B ⊆ A) (l r : ℕ) :
    (part B l r).card ≤ (part A l r).card := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨h (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

private theorem pre_all (h : ∀ a ∈ A, a < n) : pre A n = A := by
  ext a
  exact pre_mem.trans ⟨fun t => t.1, fun t => ⟨t, h a t⟩⟩

private theorem pre_lift (h : B ⊆ A) (hr : r ≤ n) :
    (pre A r).card - (pre B r).card ≤ (pre A n).card - (pre B n).card := by
  rw [split_pre A hr, split_pre B hr]
  have := sub_count h r n
  omega

theorem Packing.bound (hw : Packing A c n d) (hs : B ⊆ A) (hg : Legal c B) :
    d ≤ (pre A n).card - (pre B n).card := by
  induction hw with
  | nil => exact Nat.zero_le _
  | @next l r n d _ hl hr ih =>
    apply le_trans _ (pre_lift hs hr)
    rw [split_pre A hl.le, split_pre B hl.le]
    have h0 : (pre B l).card ≤ (pre A l).card := sub_count hs 0 l
    have := sub_count hs l r
    have := hg l r
    omega

private theorem Packing.extend (hw : Packing A c r d) (hr : r ≤ n) : Packing A c n d := by
  cases hw with
  | nil => exact .nil _
  | next h hl ht => exact .next h hl (ht.trans hr)

private theorem tight (hc : Monotone c) (hg : Legal c B)
    (hb : ∀ a ∈ B, a < n) (h : ¬ Legal c (insert n B)) :
    ∃ l ≤ n, (part B l (n+1)).card = c (n+1-l) := by
  unfold Legal at h
  push Not at h
  obtain ⟨l,r,hr⟩ := h
  have hmem : l ≤ n ∧ n < r := by
    by_contra hn
    have he : part (insert n B) l r = part B l r := by
      simp [part, filter_insert, hn]
    rw [he] at hr
    exact Nat.not_lt_of_ge (hg l r) hr
  -- All retained offsets precede n in the greedy construction.
  refine ⟨l, hmem.1, le_antisymm (hg _ _) ?_⟩
  have he : part (insert n B) l r = insert n (part B l r) := by
    simp [part, filter_insert, hmem]
  rw [he] at hr
  have hle := card_insert_le n (part B l r)
  have hm : c (n+1-l) ≤ c (r-l) := hc (by omega)
  have eq : part B l r = part B l (n+1) := by
    ext a
    simp only [part, mem_filter]
    by_cases ha : a ∈ B
    · have := hb a ha
      simp [ha, show a < r by omega, show a < n+1 by omega]
    · simp [ha]
  rw [eq] at hle hr
  omega

/-- Keep n whenever legal. Each prefix of the retained set comes with
a disjoint family accounting for its deletions. -/
private theorem greedy (A : Finset ℕ) (hc : Monotone c) (n : ℕ) :
    ∃ B ⊆ pre A n, Legal c B ∧
      ∀ t ≤ n, Packing A c t ((pre A t).card - (pre B t).card) := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, empty_subset _, by simp [Legal, part], ?_⟩
    intro t ht
    have he : pre A t = ∅ := by
      ext a
      simp only [pre_mem, notMem_empty, iff_false]
      exact fun h => Nat.not_lt_of_ge (by omega) h.2
    rw [he, card_empty, Nat.zero_sub]
    exact .nil _
  | succ n ih =>
    obtain ⟨B, hs, hg, hw⟩ := ih
    have low : ∀ a ∈ B, a < n := fun _ ha => (pre_mem.mp (hs ha)).2
    have sub : B ⊆ pre A (n+1) := by
      intro a ha
      obtain ⟨hm,hl⟩ := pre_mem.mp (hs ha)
      exact pre_mem.mpr ⟨hm, by omega⟩
    have same : pre B (n+1) = pre B n := by
      rw [pre_all low, pre_all (fun a ha => Nat.lt_succ_of_lt (low a ha))]
    by_cases hn : n ∈ A
    · by_cases ok : Legal c (insert n B)
      · refine ⟨insert n B, insert_subset (pre_mem.mpr ⟨hn, Nat.lt_succ_self _⟩) sub, ok, ?_⟩
        intro t ht
        by_cases htn : t ≤ n
        · have he : pre (insert n B) t = pre B t := by
            ext a
            simp only [pre_mem, mem_insert]
            exact ⟨fun ⟨h, h'⟩ => ⟨h.resolve_left (by omega), h'⟩,
              fun ⟨h, h'⟩ => ⟨.inr h, h'⟩⟩
          rw [he]
          exact hw t htn
        have he : pre A (n+1) = insert n (pre A n) := by
          ext a
          simp only [pre_mem, mem_insert]
          by_cases he : a = n
          · simp [he, hn]
          · simp [he, show a < n+1 ↔ a < n by omega]
        have hb : pre (insert n B) (n+1) = insert n B :=
          pre_all (fun a h => (mem_insert.mp h).elim (by omega)
            (fun h' => Nat.lt_succ_of_lt (low a h')))
        have hna : n ∉ pre A n := fun h => Nat.lt_irrefl _ (pre_mem.mp h).2
        have hnb : n ∉ B := fun h => Nat.lt_irrefl _ (low n h)
        rw [show t = n+1 by omega, he, hb, card_insert_of_notMem hna,
          card_insert_of_notMem hnb, Nat.add_sub_add_right, ← pre_all low]
        exact (hw n le_rfl).extend (Nat.le_succ _)
      · refine ⟨B, sub, hg, ?_⟩
        intro t ht
        by_cases htn : t ≤ n
        · exact hw t htn
        obtain ⟨l, hl, full⟩ := tight hc hg low ok
        have hl' : l < n+1 := by omega
        have hsub : B ⊆ A := fun _ h => (pre_mem.mp (hs h)).1
        have hp : (pre B l).card ≤ (pre A l).card := sub_count hsub 0 l
        have hi := sub_count hsub l (n+1)
        have eq : (pre A (n+1)).card - (pre B (n+1)).card =
            ((pre A l).card - (pre B l).card) + ((part A l (n+1)).card - c (n+1-l)) := by
          rw [split_pre A hl'.le, split_pre B hl'.le]
          omega
        rw [show t = n+1 by omega, eq]
        exact .next (hw l hl) hl' le_rfl
    · refine ⟨B, sub, hg, ?_⟩
      intro t ht
      by_cases htn : t ≤ n
      · exact hw t htn
      have he : pre A (n+1) = pre A n := by
        ext a
        simp only [pre_mem]
        by_cases ha : a = n
        · simp [ha, hn]
        · rw [show a < n+1 ↔ a < n by omega]
      rw [show t = n+1 by omega, same, he]
      exact (hw n le_rfl).extend (Nat.le_succ _)

/-- The minimum number deleted to obey every interval bound equals the
maximum total excess over disjoint intervals. Both optima are attained. -/
theorem minmax (A : Finset ℕ) (hc : Monotone c) :
    ∃ (B : Finset ℕ) (n d : ℕ), B ⊆ A ∧ Legal c B ∧ A.card - B.card = d ∧
      Packing A c n d ∧
      (∀ C ⊆ A, Legal c C → d ≤ A.card - C.card) ∧
      (∀ m e, Packing A c m e → e ≤ d) := by
  let n := A.sup id + 1
  have low : ∀ a ∈ A, a < n := fun _ ha => Nat.lt_succ_of_le (le_sup (f := id) ha)
  obtain ⟨B, hs, hg, hw⟩ := greedy A hc n
  rw [pre_all low] at hs
  have hp := hw n le_rfl
  rw [pre_all low, pre_all (fun a ha => low a (hs ha))] at hp
  refine ⟨B, n, _, hs, hg, rfl, hp, ?_, ?_⟩
  · intro C hC hc'
    have h := hp.bound hC hc'
    rwa [pre_all low, pre_all (fun a ha => low a (hC ha))] at h
  · intro m e he
    have h := (he.extend (le_max_left m n)).bound hs hg
    have hl : ∀ a ∈ A, a < max m n :=
      fun a ha => lt_of_lt_of_le (low a ha) (le_max_right _ _)
    rwa [pre_all hl, pre_all (fun a ha => hl a (hs ha))] at h

/-- Uniform ratio bound, with integer cross multiplication. -/
theorem Packing.rate {u v : ℕ} (hw : Packing A c n d)
    (h : ∀ i j, u * ((part A i j).card - c (j-i)) ≤ v * (part A i j).card) :
    u * d ≤ v * (pre A n).card := by
  induction hw with
  | nil => simp
  | @next l r n d _ hl hr ih =>
    have hsub : pre A r ⊆ pre A n := by
      intro a ha
      exact pre_mem.mpr ⟨(pre_mem.mp ha).1, lt_of_lt_of_le (pre_mem.mp ha).2 hr⟩
    apply le_trans _ (Nat.mul_le_mul_left v (card_le_card hsub))
    rw [split_pre A hl.le, Nat.mul_add, Nat.mul_add v]
    exact Nat.add_le_add ih (h l r)

/-- If all legal subfamilies lose more than v/u of the offsets, a single
window already exceeds the same ratio. The retained set need not be prime. -/
theorem single_witness (hc : Monotone c) (u v : ℕ)
    (h : ∀ B ⊆ A, Legal c B → v * A.card < u * (A.card - B.card)) :
    ∃ l r, v * (part A l r).card < u * ((part A l r).card - c (r-l)) := by
  by_contra hn
  push Not at hn
  obtain ⟨B, n, d, hs, hg, he, hp, _, _⟩ := minmax A hc
  have hh := h B hs hg
  rw [he] at hh
  have hm : (pre A n).card ≤ A.card := card_le_card (filter_subset _ _)
  exact Nat.not_le_of_gt hh (le_trans (hp.rate hn) (Nat.mul_le_mul_left _ hm))

/-- The reverse direction holds on the subfamily inside the witnessing
window. Taking the worst case over all admissible sets makes this exact. -/
theorem ratio_iff (hc : Monotone c) (u v : ℕ) :
    (∀ A : Finset ℕ, Admissible A → ∃ B ⊆ A, Legal c B ∧
      u * (A.card - B.card) ≤ v * A.card) ↔
    (∀ A : Finset ℕ, Admissible A → ∀ l r,
      u * ((part A l r).card - c (r-l)) ≤ v * (part A l r).card) := by
  constructor
  · intro hall A ha l r
    have hsub : part A l r ⊆ A := filter_subset _ _
    have ha' : Admissible (part A l r) := by
      intro p hp
      obtain ⟨a, hl, hne⟩ := ha _ hp
      exact ⟨a, hl, fun b hb => hne b (hsub hb)⟩
    obtain ⟨B, hb, hg, he⟩ := hall _ ha'
    have hpart : part B l r = B := by
      ext a
      exact ⟨fun t => (mem_filter.mp t).1, fun t => mem_filter.mpr ⟨t, (mem_filter.mp (hb t)).2⟩⟩
    have hle := hg l r
    rw [hpart] at hle
    exact le_trans (Nat.mul_le_mul_left u (Nat.sub_le_sub_left hle _)) he
  · intro hall A ha
    by_contra hn
    push Not at hn
    obtain ⟨l,r,hl⟩ := single_witness hc u v hn
    exact Nat.not_lt_of_ge (hall _ ha l r) hl

/-- At width one the subadditivity question imposes no extra condition. -/
def cap (w : ℕ) := max 1 (Window.pi w)

theorem cap_mono : Monotone cap := by
  intro i j hij
  apply max_le_max le_rfl
  apply card_le_card
  intro a ha
  have h := mem_range.mp (mem_filter.mp ha).1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp ha).2⟩

theorem cap_eq (hw : 2 ≤ n) : cap n = Window.pi n := by
  have hm : 2 ∈ (range (n+1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  exact max_eq_right (card_pos.mpr ⟨_, hm⟩)

def primePart (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  A.filter fun a => Nat.Prime (x+a)

/-- The exact #391 condition is equivalent to the interval model on
actual prime subsets of admissible offset sets. Offset zero is excluded
so the left endpoint of each counted window is at least two. -/
theorem subadditive_iff :
    Window.Subadditive ↔ ∀ A : Finset ℕ, Admissible A → 0 ∉ A →
      ∀ x ≥ 2, Legal cap (primePart A x) := by
  constructor
  · intro hs A _ h0 x hx l r
    let B := part (primePart A x) l r
    by_cases hw : 2 ≤ r-l
    case neg =>
      apply le_trans _ (le_max_left _ _)
      apply card_le_one.mpr
      intro a ha b hb
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      omega
    rw [cap_eq hw]
    by_contra! h
    let C := B.image (fun a => a+1-l)
    have pos : ∀ a ∈ B, 1 ≤ a := by
      intro a ha
      have ham : a ∈ A := (mem_filter.mp (mem_filter.mp ha).1).1
      exact Nat.pos_of_ne_zero (fun he => h0 (he ▸ ham))
    have hc : C.card = B.card := by
      apply card_image_iff.mpr
      intro a ha b hb he
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      change a+1-l = b+1-l at he
      omega
    have hi : ∀ a ∈ C, 1 ≤ a ∧ a ≤ r-l := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      have := (mem_filter.mp hu).2
      omega
    have ht : Hits C (x+l-1) := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      have := (mem_filter.mp hu).2
      rw [show x+l-1+(u+1-l) = x+u by omega]
      exact (mem_filter.mp (mem_filter.mp hu).1).2
    by_cases hl : l = 0
    · subst l
      have hB : ∀ a ∈ B, 1 ≤ a ∧ a ≤ r-0 :=
        fun a ha => ⟨pos a ha, by have := (mem_filter.mp ha).2; omega⟩
      have hhit : Hits B x := fun a ha => (mem_filter.mp (mem_filter.mp ha).1).2
      exact Nat.not_lt_of_ge (hs x _ hx hw) (Window.dense_hit hB h hhit)
    · exact Nat.not_lt_of_ge (hs _ _ (show 2 ≤ x+l-1 by omega) hw)
        (Window.dense_hit hi (hc.symm ▸ h) ht)
  · intro hf
    have ordered (x y : ℕ) (hy : 2 ≤ y) (hxy : y ≤ x) :
        Window.pi (x+y) ≤ Window.pi x + Window.pi y := by
      by_contra! h
      obtain ⟨B, ha, hb, hd, hh⟩ := (Window.beats_iff hxy).mp h
      have h0 : 0 ∉ B := fun hm => Nat.not_le_of_gt (Nat.zero_lt_one) (hb 0 hm).1
      have hg := hf B ha h0 x (by omega) 1 (y+1)
      have he : part (primePart B x) 1 (y+1) = B := by
        ext a
        exact ⟨fun t => (mem_filter.mp (mem_filter.mp t).1).1,
          fun t => mem_filter.mpr ⟨mem_filter.mpr ⟨t, hh a t⟩,
            (hb a t).1, Nat.lt_succ_of_le (hb a t).2⟩⟩
      rw [he, Nat.add_sub_cancel, cap_eq hy] at hg
      exact Nat.not_lt_of_ge hg hd
    intro x y hx hy
    rcases le_total y x with h | h
    · exact ordered x y hy h
    · rw [Nat.add_comm x y, Nat.add_comm (Window.pi x)]
      exact ordered y x hx h

end PrimePatterns.Intervals
