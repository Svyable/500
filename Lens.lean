module
public import Growth
@[expose] public section
namespace Piles
open Finset

/-!
# The three-band lens: `B_k ≥ k(k-1)(k-2)`

The word has three value bands. Positions, with `k = j+3`, `p = 2j+3+g`:

* `0`: `H`;  `[1, j+3)`: `L - (n-1)`;  `[j+3, 2j+3)`: `H + (n-j-2)`;
* `[2j+3, p)`: an inserted middle block `G` (later the `(j+1)×(j+1)` staircase);
* `p`: `H+j+1`;  `p+1`: `L-j-2`;  `[p+2, p+j+2)`: `H + j - (n-p-2)`;
* `[p+j+2, p+2j+4)`: `L - j - 1 + (n-p-j-2)`;  `p+2j+4`: `H`.

Every up-chain and down-chain is bounded by key injections, segment by segment.
-/

/-- Monotone along positions: what an up-chain looks like after reading positions. -/
def UpOn (v : ℕ → ℤ) (u : Finset ℕ) : Prop := ∀ i ∈ u, ∀ l ∈ u, i < l → v i ≤ v l
/-- Antitone along positions: what a down-chain looks like after reading positions. -/
def DnOn (v : ℕ → ℤ) (u : Finset ℕ) : Prop := ∀ i ∈ u, ∀ l ∈ u, i < l → v l ≤ v i

theorem UpOn.mono {v : ℕ → ℤ} {u w : Finset ℕ} (h : UpOn v u) (hw : w ⊆ u) : UpOn v w :=
  fun i hi l hl => h i (hw hi) l (hw hl)
theorem DnOn.mono {v : ℕ → ℤ} {u w : Finset ℕ} (h : DnOn v u) (hw : w ⊆ u) : DnOn v w :=
  fun i hi l hl => h i (hw hi) l (hw hl)

theorem tri_range (m : ℕ) : tri m = ∑ c ∈ range m, (c:ℤ) := by
  unfold tri
  exact Fin.sum_univ_eq_sum_range (fun c => (c:ℤ)) m

theorem two_tri (m : ℕ) : 2 * tri m = (m:ℤ)*((m:ℤ)-1) := by
  rw [tri_range]
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem tri_succ (m : ℕ) : tri (m+1) = tri m + m := by
  rw [tri_range, tri_range, sum_range_succ]

/-- Key injection: distinct chain elements get distinct keys, each bounded by its key's weight. -/
theorem keysum {u s : Finset ℕ} {v w : ℕ → ℤ} (f : ℕ → ℕ)
    (inj : ∀ i ∈ u, ∀ l ∈ u, i < l → f i = f l → False)
    (maps : ∀ i ∈ u, f i ∈ s) (val : ∀ i ∈ u, v i ≤ w (f i)) (nn : ∀ c ∈ s, 0 ≤ w c) :
    ∑ i ∈ u, v i ≤ ∑ c ∈ s, w c := by
  have hinj : Set.InjOn f ↑u := by
    intro a ha b hb e
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact inj a ha b hb h e
    · exact inj b hb a ha h e.symm
  calc ∑ i ∈ u, v i ≤ ∑ i ∈ u, w (f i) := sum_le_sum val
    _ = ∑ c ∈ u.image f, w c := (sum_image hinj).symm
    _ ≤ ∑ c ∈ s, w c := sum_le_sum_of_subset_of_nonneg
        (fun c hc => by obtain ⟨i,hi,rfl⟩ := mem_image.mp hc; exact maps i hi)
        (fun c hc _ => nn c hc)

/-- Two key classes: a class is used at most once. -/
theorem sum_two {u : Finset ℕ} {v : ℕ → ℤ} (p : ℕ → Prop) [DecidablePred p] (A B : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (inj : ∀ i ∈ u, ∀ l ∈ u, i < l → (p i ↔ p l) → False)
    (val : ∀ i ∈ u, (p i → v i ≤ A) ∧ (¬ p i → v i ≤ B)) :
    ∑ i ∈ u, v i ≤ A + B := by
  have h := keysum (u := u) (v := v) (s := range 2) (w := fun c => if c = 0 then A else B)
    (fun n => if p n then 0 else 1) ?_ ?_ ?_ ?_
  · simpa [sum_range_succ] using h
  · intro i hi l hl hil e
    apply inj i hi l hl hil
    by_cases a : p i <;> by_cases b : p l <;> simp_all
  · intro i hi
    by_cases a : p i <;> simp [a]
  · intro i hi
    obtain ⟨h1,h2⟩ := val i hi
    by_cases a : p i
    · simpa [a] using h1 a
    · simpa [a] using h2 a
  · intro c _
    split_ifs <;> assumption

/-- An increasing run `A + (n-α)` on `[α, α+m)` contributes at most `mA + tri m`. -/
theorem run_up {u : Finset ℕ} {v : ℕ → ℤ} (α m : ℕ) (A : ℤ) (hA : 0 ≤ A)
    (hu : ∀ n ∈ u, α ≤ n ∧ n < α + m ∧ v n = A + ((n:ℤ) - α)) :
    ∑ n ∈ u, v n ≤ m*A + tri m := by
  calc ∑ n ∈ u, v n ≤ ∑ c ∈ range m, (A + (c:ℤ)) :=
        keysum (w := fun c => A + (c:ℤ)) (fun n => n - α)
          (fun i hi l hl h e => by have := hu i hi; have := hu l hl; omega)
          (fun i hi => by have := hu i hi; rw [mem_range]; omega)
          (fun i hi => by have := hu i hi; omega)
          (fun c _ => by omega)
    _ = m*A + tri m := by rw [sum_add_distrib, tri_range]; simp

theorem sum_lin (m : ℕ) (A : ℤ) : ∑ c ∈ range m, (A + (c:ℤ)) = m*A + tri m := by
  rw [sum_add_distrib, tri_range]; simp

/-- A decreasing run `A - (n-α)` on `[α, α+m)` contributes at most `mA - tri m`. -/
theorem run_dn {u : Finset ℕ} {v : ℕ → ℤ} (α m : ℕ) (A : ℤ) (hA : (m:ℤ) ≤ A + 1)
    (hu : ∀ n ∈ u, α ≤ n ∧ n < α + m ∧ v n = A - ((n:ℤ) - α)) :
    ∑ n ∈ u, v n ≤ m*A - tri m := by
  calc ∑ n ∈ u, v n ≤ ∑ c ∈ range m, (A - (c:ℤ)) :=
        keysum (w := fun c => A - (c:ℤ)) (fun n => n - α)
          (fun i hi l hl h e => by have := hu i hi; have := hu l hl; omega)
          (fun i hi => by have := hu i hi; rw [mem_range]; omega)
          (fun i hi => by have := hu i hi; omega)
          (fun c hc => by rw [mem_range] at hc; omega)
    _ = m*A - tri m := by rw [sum_sub_distrib, tri_range]; simp

/-- The lens word, with an arbitrary middle block `G` of size `g`. -/
def lensAt (j g : ℕ) (H L : ℤ) (G : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then H
  else if n < j+3 then L - ((n:ℤ) - 1)
  else if n < 2*j+3 then H + ((n:ℤ) - j - 2)
  else if n < 2*j+3+g then G (n - (2*j+3))
  else if n = 2*j+3+g then H + j + 1
  else if n = 2*j+4+g then L - j - 2
  else if n < 3*j+5+g then H + j - ((n:ℤ) - (2*j+5+g))
  else if n < 4*j+7+g then L - j - 1 + ((n:ℤ) - (3*j+5+g))
  else H

/-- Segment label of a position. -/
def lensSeg (j g n : ℕ) : ℕ :=
  if n = 0 then 0 else if n < j+3 then 1 else if n < 2*j+3 then 2
  else if n < 2*j+3+g then 3 else if n = 2*j+3+g then 4 else if n = 2*j+4+g then 5
  else if n < 3*j+5+g then 6 else if n < 4*j+7+g then 7 else 8

theorem spec0 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 0) :
    n = 0 ∧ lensAt j g H L G n = H := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢; omega

theorem spec1 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 1) :
    1 ≤ n ∧ n < j+3 ∧ lensAt j g H L G n = L - ((n:ℤ)-1) := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem spec2 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 2) :
    j+3 ≤ n ∧ n < 2*j+3 ∧ lensAt j g H L G n = H + ((n:ℤ) - j - 2) := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem spec3 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 3) :
    2*j+3 ≤ n ∧ n < 2*j+3+g ∧ L < lensAt j g H L G n ∧ lensAt j g H L G n < H ∧ lensAt j g H L G n = G (n - (2*j+3)) := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> first | omega | (have := hG (n - (2*j+3)) (by omega); omega)

theorem spec4 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 4) :
    n = 2*j+3+g ∧ lensAt j g H L G n = H + j + 1 := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem spec5 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 5) :
    n = 2*j+4+g ∧ lensAt j g H L G n = L - j - 2 := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem spec6 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 6) :
    2*j+5+g ≤ n ∧ n < 3*j+5+g ∧ lensAt j g H L G n = H + j - ((n:ℤ) - (2*j+5+g)) := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem spec7 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (_hn : n < 4*j+8+g) (h : lensSeg j g n = 7) :
    3*j+5+g ≤ n ∧ n < 4*j+7+g ∧ lensAt j g H L G n = L - j - 1 + ((n:ℤ) - (3*j+5+g)) := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem spec8 {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} (_hG : ∀ m < g, L < G m ∧ G m < H)
    {n : ℕ} (hn : n < 4*j+8+g) (h : lensSeg j g n = 8) :
    n = 4*j+7+g ∧ lensAt j g H L G n = H := by
  unfold lensSeg at h; unfold lensAt; split_ifs at h ⊢ <;> omega

theorem seg_or (j g n : ℕ) : lensSeg j g n = 0 ∨ lensSeg j g n = 1 ∨ lensSeg j g n = 2 ∨
    lensSeg j g n = 3 ∨ lensSeg j g n = 4 ∨ lensSeg j g n = 5 ∨ lensSeg j g n = 6 ∨
    lensSeg j g n = 7 ∨ lensSeg j g n = 8 := by
  unfold lensSeg; split_ifs <;> simp

/-- Read off the shape of position `n` from its segment label `h`. -/
syntax "lens_spec " term:max ppSpace term:max ppSpace term:max : tactic
macro_rules
  | `(tactic| lens_spec $hG $hn $h) => `(tactic| first
      | have := spec0 $hG $hn $h | have := spec1 $hG $hn $h | have := spec2 $hG $hn $h
      | have := spec3 $hG $hn $h | have := spec4 $hG $hn $h | have := spec5 $hG $hn $h
      | have := spec6 $hG $hn $h | have := spec7 $hG $hn $h | have := spec8 $hG $hn $h)

/-- Close a goal `seg = a ∨ seg = b ∨ …` from a known label, or refute the label. -/
syntax "pick " term:max : tactic
macro_rules
  | `(tactic| pick $s) => `(tactic| first
      | exact $s | exact Or.inl $s | exact Or.inr $s
      | exact Or.inr (Or.inl $s) | exact Or.inr (Or.inr $s)
      | exact Or.inr (Or.inr (Or.inl $s)) | exact Or.inr (Or.inr (Or.inr $s))
      | exact Or.inr (Or.inr (Or.inr (Or.inl $s))) | exact Or.inr (Or.inr (Or.inr (Or.inr $s)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl $s))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr $s))))
      | (exfalso; omega))

theorem tri_two (j : ℕ) : tri (j+2) = tri (j+1) + ((j:ℤ)+1) := by
  show tri ((j+1)+1) = _
  rw [tri_succ]; push_cast; ring

theorem tri_one (j : ℕ) : tri (j+1) = tri j + (j:ℤ) := tri_succ j

/-- Every up-chain of the lens is bounded by one of three caps. -/
theorem lens_up {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} {Cg S : ℤ}
    (hG : ∀ m < g, L < G m ∧ G m < H) (hL : 2*(j:ℤ)+2 ≤ L) (hLH : L < H)
    (grid : ∀ w : Finset ℕ, (∀ n ∈ w, lensSeg j g n = 3 ∧ n < 4*j+8+g) →
      UpOn (lensAt j g H L G) w → ∑ n ∈ w, lensAt j g H L G n ≤ Cg)
    (hA : (j+2)*H + tri (j+2) ≤ S)
    (hB : (j+3)*L + H - (j+1) - tri (j+2) ≤ S)
    (hC : L + H + (j+1) + Cg ≤ S)
    (u : Finset ℕ) (hu : ∀ n ∈ u, n < 4*j+8+g) (up : UpOn (lensAt j g H L G) u) :
    ∑ n ∈ u, lensAt j g H L G n ≤ S := by
  have hj0 : (0:ℤ) ≤ j := by positivity
  have hj2 : (0:ℤ) ≤ (j:ℤ)*j := by positivity
  have t1 := two_tri (j+1)
  have t2 := two_tri (j+2)
  have t21 := tri_two j
  push_cast at t1 t2
  have hLm := mul_le_mul_of_nonneg_left hL (show (0:ℤ) ≤ j+2 by positivity)
  by_cases h7 : ∃ m ∈ u, lensSeg j g m = 7
  · obtain ⟨m, hm, sm⟩ := h7
    have cm := spec7 hG (hu m hm) sm
    have rest : ∀ i ∈ u, ¬ lensSeg j g i = 7 →
        lensSeg j g i = 1 ∨ lensSeg j g i = 5 ∨ lensSeg j g i = 8 := by
      intro i hiu si
      have p1 := up i hiu m hm; have p2 := up m hm i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    have inj : ∀ i ∈ u.filter (fun n => ¬ lensSeg j g n = 7),
        ∀ l ∈ u.filter (fun n => ¬ lensSeg j g n = 7), i < l →
        ((lensSeg j g i = 1 ∨ lensSeg j g i = 5) ↔ (lensSeg j g l = 1 ∨ lensSeg j g l = 5)) →
        False := by
      intro i hi l hl hil hiff
      obtain ⟨hiu, si⟩ := mem_filter.mp hi; obtain ⟨hlu, sl⟩ := mem_filter.mp hl
      have p := up i hiu l hlu hil
      obtain s | s | s := rest i hiu si <;> obtain s' | s' | s' := rest l hlu sl <;>
        simp [s, s'] at hiff <;> lens_spec hG (hu i hiu) s <;> lens_spec hG (hu l hlu) s' <;> omega
    rw [← sum_filter_add_sum_filter_not u (fun n => lensSeg j g n = 7)]
    by_cases hlow : ∃ e ∈ u, lensSeg j g e = 1 ∧ e < j+2
    · obtain ⟨e, he, se, hel⟩ := hlow
      have ce := spec1 hG (hu e he) se
      have b7 := run_up (u := u.filter (fun n => lensSeg j g n = 7)) (v := lensAt j g H L G)
        (3*j+6+g) (j+1) (L-j) (by omega) (by
          intro n hn
          obtain ⟨hnu, sn⟩ := mem_filter.mp hn
          have cn := spec7 hG (hu n hnu) sn
          have p1 := up e he n hnu (by omega)
          omega)
      have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 7)) (v := lensAt j g H L G)
        (fun n => lensSeg j g n = 1 ∨ lensSeg j g n = 5) L H (by omega) (by omega) inj
        (by
          intro i hi
          obtain ⟨hiu, si⟩ := mem_filter.mp hi
          obtain s | s | s := rest i hiu si <;> simp only [s] <;>
            lens_spec hG (hu i hiu) s <;> omega)
      push_cast at b7 br
      linarith
    · push Not at hlow
      have b7 := run_up (u := u.filter (fun n => lensSeg j g n = 7)) (v := lensAt j g H L G)
        (3*j+5+g) (j+2) (L-j-1) (by omega) (by
          intro n hn
          obtain ⟨hnu, sn⟩ := mem_filter.mp hn
          have cn := spec7 hG (hu n hnu) sn
          omega)
      have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 7)) (v := lensAt j g H L G)
        (fun n => lensSeg j g n = 1 ∨ lensSeg j g n = 5) (L-j-1) H (by omega) (by omega) inj
        (by
          intro i hi
          obtain ⟨hiu, si⟩ := mem_filter.mp hi
          have hl := hlow i hiu
          obtain s | s | s := rest i hiu si <;> simp only [s] <;>
            lens_spec hG (hu i hiu) s <;> omega)
      push_cast at b7 br
      linarith
  push Not at h7
  by_cases h5 : ∃ t ∈ u, lensSeg j g t = 5
  · obtain ⟨t, ht, st⟩ := h5
    have ct := spec5 hG (hu t ht) st
    have rest : ∀ i ∈ u, lensSeg j g i = 5 ∨ lensSeg j g i = 6 ∨ lensSeg j g i = 8 := by
      intro i hiu
      have q1 := up i hiu t ht; have q2 := up t ht i hiu; have n1 := h7 i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    have br := sum_two (u := u) (v := lensAt j g H L G) (fun n => lensSeg j g n = 5)
      (L-j-2) (H+j) (by omega) (by omega)
      (by
        intro i hi l hl hil hiff
        have p := up i hi l hl hil
        obtain s | s | s := rest i hi <;> obtain s' | s' | s' := rest l hl <;>
          simp [s, s'] at hiff <;> lens_spec hG (hu i hi) s <;> lens_spec hG (hu l hl) s' <;> omega)
      (by
        intro i hi
        obtain s | s | s := rest i hi <;> simp only [s] <;> lens_spec hG (hu i hi) s <;> omega)
    linarith
  push Not at h5
  by_cases h3 : ∃ q ∈ u, lensSeg j g q = 3
  · obtain ⟨q, hq, sq⟩ := h3
    have cq := spec3 hG (hu q hq) sq
    have rest : ∀ i ∈ u, lensSeg j g i = 1 ∨ lensSeg j g i = 3 ∨ lensSeg j g i = 4 ∨
        lensSeg j g i = 6 ∨ lensSeg j g i = 8 := by
      intro i hiu
      have q1 := up i hiu q hq; have q2 := up q hq i hiu
      have n1 := h7 i hiu; have n2 := h5 i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    rw [← sum_filter_add_sum_filter_not u (fun n => lensSeg j g n = 3)]
    have bg := grid (u.filter (fun n => lensSeg j g n = 3))
      (fun n hn => ⟨(mem_filter.mp hn).2, hu n (mem_filter.mp hn).1⟩)
      (up.mono (filter_subset _ _))
    have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 3)) (v := lensAt j g H L G)
      (fun n => lensSeg j g n = 1) L (H+j+1) (by omega) (by omega)
      (by
        intro i hi l hl hil hiff
        obtain ⟨hiu, si⟩ := mem_filter.mp hi; obtain ⟨hlu, sl⟩ := mem_filter.mp hl
        have p := up i hiu l hlu hil
        obtain s | s | s | s | s := rest i hiu <;> obtain s' | s' | s' | s' | s' := rest l hlu <;>
          simp [s, s'] at hiff si sl <;> lens_spec hG (hu i hiu) s <;>
          lens_spec hG (hu l hlu) s' <;> omega)
      (by
        intro i hi
        obtain ⟨hiu, si⟩ := mem_filter.mp hi
        obtain s | s | s | s | s := rest i hiu <;> simp [s] at si ⊢ <;>
          lens_spec hG (hu i hiu) s <;> omega)
    linarith
  push Not at h3
  have rest : ∀ i ∈ u, lensSeg j g i = 0 ∨ lensSeg j g i = 1 ∨ lensSeg j g i = 2 ∨
      lensSeg j g i = 4 ∨ lensSeg j g i = 6 ∨ lensSeg j g i = 8 := by
    intro i hiu
    have := h7 i hiu; have := h5 i hiu; have := h3 i hiu
    obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> pick s
  have h := keysum (u := u) (s := range (j+2)) (v := lensAt j g H L G) (w := fun c => H + (c:ℤ))
    (fun n => if n < j+3 then 0 else if n < 2*j+3 then n - (j+2) else j+1)
    (by
      intro i hi l hl hil e
      have p := up i hi l hl hil
      obtain s | s | s | s | s | s := rest i hi <;> obtain s' | s' | s' | s' | s' | s' := rest l hl <;>
        lens_spec hG (hu i hi) s <;> lens_spec hG (hu l hl) s' <;> split_ifs at e <;> omega)
    (by intro i hi; rw [mem_range]; split_ifs <;> omega)
    (by
      intro i hi
      obtain s | s | s | s | s | s := rest i hi <;> lens_spec hG (hu i hi) s <;> split_ifs <;> omega)
    (fun c _ => by omega)
  rw [sum_lin] at h
  push_cast at h
  linarith

/-- Every down-chain of the lens is bounded by one of three caps. -/
theorem lens_dn {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ} {Cg S : ℤ}
    (hG : ∀ m < g, L < G m ∧ G m < H) (hL : 2*(j:ℤ)+2 ≤ L) (hLH : L < H)
    (grid : ∀ w : Finset ℕ, (∀ n ∈ w, lensSeg j g n = 3 ∧ n < 4*j+8+g) →
      DnOn (lensAt j g H L G) w → ∑ n ∈ w, lensAt j g H L G n ≤ Cg)
    (hA : (j+2)*H + tri (j+2) ≤ S)
    (hB : (j+3)*L + H - (j+1) - tri (j+2) ≤ S)
    (hC : L + H + (j+1) + Cg ≤ S)
    (u : Finset ℕ) (hu : ∀ n ∈ u, n < 4*j+8+g) (dn : DnOn (lensAt j g H L G) u) :
    ∑ n ∈ u, lensAt j g H L G n ≤ S := by
  have hj0 : (0:ℤ) ≤ j := by positivity
  have hj2 : (0:ℤ) ≤ (j:ℤ)*j := by positivity
  have t0 := two_tri j
  have t1 := two_tri (j+1)
  have t2 := two_tri (j+2)
  have t21 := tri_two j
  have t10 := tri_one j
  push_cast at t0 t1 t2
  have hLm := mul_le_mul_of_nonneg_left hL (show (0:ℤ) ≤ j+2 by positivity)
  -- the decreasing run in band six, bounded once for all cases
  have run6 : ∀ w ⊆ u, ∑ n ∈ w.filter (fun n => lensSeg j g n = 6), lensAt j g H L G n ≤
      j*(H+j) - tri j := by
    intro w hw
    exact run_dn (u := w.filter (fun n => lensSeg j g n = 6)) (v := lensAt j g H L G)
      (2*j+5+g) j (H+j) (by omega) (by
        intro n hn
        obtain ⟨hnw, sn⟩ := mem_filter.mp hn
        have cn := spec6 hG (hu n (hw hnw)) sn
        push_cast at cn ⊢
        omega)
  by_cases h8 : ∃ m ∈ u, lensSeg j g m = 8
  · obtain ⟨m, hm, sm⟩ := h8
    have cm := spec8 hG (hu m hm) sm
    have rest : ∀ i ∈ u, lensSeg j g i = 0 ∨ lensSeg j g i = 2 ∨ lensSeg j g i = 4 ∨
        lensSeg j g i = 6 ∨ lensSeg j g i = 8 := by
      intro i hiu
      have q1 := dn i hiu m hm; have q2 := dn m hm i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    rw [← sum_filter_add_sum_filter_not u (fun n => lensSeg j g n = 6)]
    have b6 := run6 u (subset_refl _)
    have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 6)) (v := lensAt j g H L G)
      (fun n => lensSeg j g n = 8) H (H+j+1) (by omega) (by omega)
      (by
        intro i hi l hl hil hiff
        obtain ⟨hiu, si⟩ := mem_filter.mp hi; obtain ⟨hlu, sl⟩ := mem_filter.mp hl
        have p := dn i hiu l hlu hil
        obtain s | s | s | s | s := rest i hiu <;> obtain s' | s' | s' | s' | s' := rest l hlu <;>
          simp [s, s'] at hiff si sl <;> lens_spec hG (hu i hiu) s <;>
          lens_spec hG (hu l hlu) s' <;> omega)
      (by
        intro i hi
        obtain ⟨hiu, si⟩ := mem_filter.mp hi
        obtain s | s | s | s | s := rest i hiu <;> simp [s] at si ⊢ <;>
          lens_spec hG (hu i hiu) s <;> omega)
    linarith
  push Not at h8
  by_cases h6 : ∃ m ∈ u, lensSeg j g m = 6
  · obtain ⟨m, hm, sm⟩ := h6
    have cm := spec6 hG (hu m hm) sm
    have rest : ∀ i ∈ u, lensSeg j g i = 0 ∨ lensSeg j g i = 2 ∨ lensSeg j g i = 4 ∨
        lensSeg j g i = 6 ∨ lensSeg j g i = 7 := by
      intro i hiu
      have q1 := dn i hiu m hm; have q2 := dn m hm i hiu; have n1 := h8 i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    rw [← sum_filter_add_sum_filter_not u (fun n => lensSeg j g n = 6)]
    have b6 := run6 u (subset_refl _)
    have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 6)) (v := lensAt j g H L G)
      (fun n => lensSeg j g n = 7) L (H+j+1) (by omega) (by omega)
      (by
        intro i hi l hl hil hiff
        obtain ⟨hiu, si⟩ := mem_filter.mp hi; obtain ⟨hlu, sl⟩ := mem_filter.mp hl
        have p := dn i hiu l hlu hil
        obtain s | s | s | s | s := rest i hiu <;> obtain s' | s' | s' | s' | s' := rest l hlu <;>
          simp [s, s'] at hiff si sl <;> lens_spec hG (hu i hiu) s <;>
          lens_spec hG (hu l hlu) s' <;> omega)
      (by
        intro i hi
        obtain ⟨hiu, si⟩ := mem_filter.mp hi
        obtain s | s | s | s | s := rest i hiu <;> simp [s] at si ⊢ <;>
          lens_spec hG (hu i hiu) s <;> omega)
    linarith
  push Not at h6
  by_cases h3 : ∃ q ∈ u, lensSeg j g q = 3
  · obtain ⟨q, hq, sq⟩ := h3
    have cq := spec3 hG (hu q hq) sq
    have rest : ∀ i ∈ u, lensSeg j g i = 0 ∨ lensSeg j g i = 2 ∨ lensSeg j g i = 3 ∨
        lensSeg j g i = 5 ∨ lensSeg j g i = 7 := by
      intro i hiu
      have q1 := dn i hiu q hq; have q2 := dn q hq i hiu
      have n1 := h8 i hiu; have n2 := h6 i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    rw [← sum_filter_add_sum_filter_not u (fun n => lensSeg j g n = 3)]
    have bg := grid (u.filter (fun n => lensSeg j g n = 3))
      (fun n hn => ⟨(mem_filter.mp hn).2, hu n (mem_filter.mp hn).1⟩)
      (dn.mono (filter_subset _ _))
    have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 3)) (v := lensAt j g H L G)
      (fun n => lensSeg j g n = 0 ∨ lensSeg j g n = 2) (H+j) L (by omega) (by omega)
      (by
        intro i hi l hl hil hiff
        obtain ⟨hiu, si⟩ := mem_filter.mp hi; obtain ⟨hlu, sl⟩ := mem_filter.mp hl
        have p := dn i hiu l hlu hil
        obtain s | s | s | s | s := rest i hiu <;> obtain s' | s' | s' | s' | s' := rest l hlu <;>
          simp [s, s'] at hiff si sl <;> lens_spec hG (hu i hiu) s <;>
          lens_spec hG (hu l hlu) s' <;> omega)
      (by
        intro i hi
        obtain ⟨hiu, si⟩ := mem_filter.mp hi
        obtain s | s | s | s | s := rest i hiu <;> simp [s] at si ⊢ <;>
          lens_spec hG (hu i hiu) s <;> omega)
    linarith
  push Not at h3
  by_cases h1 : ∃ e ∈ u, lensSeg j g e = 1
  · obtain ⟨e, he, se⟩ := h1
    have ce := spec1 hG (hu e he) se
    have rest : ∀ i ∈ u, lensSeg j g i = 0 ∨ lensSeg j g i = 1 ∨ lensSeg j g i = 5 ∨
        lensSeg j g i = 7 := by
      intro i hiu
      have q1 := dn i hiu e he; have q2 := dn e he i hiu
      have n1 := h8 i hiu; have n2 := h6 i hiu; have n3 := h3 i hiu
      obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> lens_spec hG (hu i hiu) s <;> pick s
    have inj : ∀ i ∈ u.filter (fun n => ¬ lensSeg j g n = 1),
        ∀ l ∈ u.filter (fun n => ¬ lensSeg j g n = 1), i < l →
        (lensSeg j g i = 0 ↔ lensSeg j g l = 0) → False := by
      intro i hi l hl hil hiff
      obtain ⟨hiu, si⟩ := mem_filter.mp hi; obtain ⟨hlu, sl⟩ := mem_filter.mp hl
      have p := dn i hiu l hlu hil
      obtain s | s | s | s := rest i hiu <;> obtain s' | s' | s' | s' := rest l hlu <;>
        simp [s, s'] at hiff si sl <;> lens_spec hG (hu i hiu) s <;>
        lens_spec hG (hu l hlu) s' <;> omega
    rw [← sum_filter_add_sum_filter_not u (fun n => lensSeg j g n = 1)]
    by_cases hhi : ∃ m ∈ u, lensSeg j g m = 7 ∧ 3*j+5+g < m
    · obtain ⟨m, hm, sm, hml⟩ := hhi
      have cm := spec7 hG (hu m hm) sm
      have b1 := run_dn (u := u.filter (fun n => lensSeg j g n = 1)) (v := lensAt j g H L G)
        1 (j+1) L (by omega) (by
          intro n hn
          obtain ⟨hnu, sn⟩ := mem_filter.mp hn
          have cn := spec1 hG (hu n hnu) sn
          have p := dn n hnu m hm (by omega)
          push_cast
          omega)
      have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 1)) (v := lensAt j g H L G)
        (fun n => lensSeg j g n = 0) H L (by omega) (by omega) inj
        (by
          intro i hi
          obtain ⟨hiu, si⟩ := mem_filter.mp hi
          obtain s | s | s | s := rest i hiu <;> simp [s] at si ⊢ <;>
            lens_spec hG (hu i hiu) s <;> omega)
      push_cast at b1 br
      linarith
    · push Not at hhi
      have b1 := run_dn (u := u.filter (fun n => lensSeg j g n = 1)) (v := lensAt j g H L G)
        1 (j+2) L (by omega) (by
          intro n hn
          obtain ⟨hnu, sn⟩ := mem_filter.mp hn
          have cn := spec1 hG (hu n hnu) sn
          push_cast
          omega)
      have br := sum_two (u := u.filter (fun n => ¬ lensSeg j g n = 1)) (v := lensAt j g H L G)
        (fun n => lensSeg j g n = 0) H (L-j-1) (by omega) (by omega) inj
        (by
          intro i hi
          obtain ⟨hiu, si⟩ := mem_filter.mp hi
          have hh := hhi i hiu
          obtain s | s | s | s := rest i hiu <;> simp [s] at si hh ⊢ <;>
            lens_spec hG (hu i hiu) s <;> omega)
      push_cast at b1 br
      linarith
  push Not at h1
  have rest : ∀ i ∈ u, lensSeg j g i = 0 ∨ lensSeg j g i = 2 ∨ lensSeg j g i = 4 ∨
      lensSeg j g i = 5 ∨ lensSeg j g i = 7 := by
    intro i hiu
    have := h8 i hiu; have := h6 i hiu; have := h3 i hiu; have := h1 i hiu
    obtain s | s | s | s | s | s | s | s | s := seg_or j g i <;> pick s
  have br := sum_two (u := u) (v := lensAt j g H L G)
    (fun n => lensSeg j g n = 0 ∨ lensSeg j g n = 2 ∨ lensSeg j g n = 4) (H+j+1) L
    (by omega) (by omega)
    (by
      intro i hi l hl hil hiff
      have p := dn i hi l hl hil
      obtain s | s | s | s | s := rest i hi <;> obtain s' | s' | s' | s' | s' := rest l hl <;>
        simp [s, s'] at hiff <;> lens_spec hG (hu i hi) s <;>
        lens_spec hG (hu l hl) s' <;> omega)
    (by
      intro i hi
      obtain s | s | s | s | s := rest i hi <;> simp [s] <;>
        lens_spec hG (hu i hi) s <;> omega)
  linarith

/-! ## The staircase block -/

/-- The `a × a` staircase read row by row: `c + row - column`. -/
def gridv (a : ℕ) (c : ℤ) (m : ℕ) : ℤ := c + ((m / a : ℕ) : ℤ) - ((m % a : ℕ) : ℤ)

theorem gridv_bounds {a : ℕ} (c : ℤ) {m : ℕ} (hm : m < a*a) :
    c - a < gridv a c m ∧ gridv a c m < c + a := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have h1 : m / a < a := Nat.div_lt_of_lt_mul hm
  have h2 : m % a < a := Nat.mod_lt _ ha
  have h3 : (0:ℤ) ≤ ((m / a : ℕ) : ℤ) := by positivity
  unfold gridv; omega

/-- The staircase has the total of the corner word `stair` of the insertion argument. -/
theorem gridv_sum (a : ℕ) {c : ℤ} (hc : (a:ℤ) ≤ c) :
    ∑ m ∈ range (a*a), gridv a c m = a*a*c := by
  rw [← (stair_game (j := a) hc).2.1, ← Fin.sum_univ_eq_sum_range (fun m => gridv a c m)]
  refine sum_congr rfl fun i _ => ?_
  simp [stair, cell, gridv]

/-- An up-chain inside the staircase takes at most one cell per column. -/
theorem grid_up (a b : ℕ) (c : ℤ) {v : ℕ → ℤ} {w : Finset ℕ} (_ha : 0 < a)
    (hw : ∀ n ∈ w, b ≤ n ∧ n < b + a*a ∧ v n = gridv a c (n - b)) (hc : 0 ≤ c)
    (up : UpOn v w) : ∑ n ∈ w, v n ≤ a*c + tri a := by
  have h := keysum (u := w) (s := range a) (v := v) (w := fun r => c + (r:ℤ))
    (fun n => (n - b) / a)
    (by
      intro i hi l hl hil e
      obtain ⟨i1, i2, i3⟩ := hw i hi; obtain ⟨l1, l2, l3⟩ := hw l hl
      have p := up i hi l hl hil
      have di := Nat.div_add_mod (i - b) a; have dl := Nat.div_add_mod (l - b) a
      unfold gridv at i3 l3
      rw [e] at di i3
      omega)
    (fun n hn => by
      obtain ⟨n1, n2, _⟩ := hw n hn
      exact mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)))
    (fun n hn => by
      obtain ⟨_, _, n3⟩ := hw n hn
      unfold gridv at n3; omega)
    (fun r _ => by omega)
  rwa [sum_lin] at h

/-- A down-chain inside the staircase takes at most one cell per row. -/
theorem grid_dn (a b : ℕ) (c : ℤ) {v : ℕ → ℤ} {w : Finset ℕ} (ha : 0 < a)
    (hw : ∀ n ∈ w, b ≤ n ∧ n < b + a*a ∧ v n = gridv a c (n - b)) (hc : 0 ≤ c)
    (dn : DnOn v w) : ∑ n ∈ w, v n ≤ a*c + tri a := by
  have h := keysum (u := w) (s := range a) (v := v) (w := fun r => c + (r:ℤ))
    (fun n => a - 1 - (n - b) % a)
    (by
      intro i hi l hl hil e
      obtain ⟨i1, i2, i3⟩ := hw i hi; obtain ⟨l1, l2, l3⟩ := hw l hl
      have p := dn i hi l hl hil
      have di := Nat.div_add_mod (i - b) a; have dl := Nat.div_add_mod (l - b) a
      have mi := Nat.mod_lt (i - b) ha; have ml := Nat.mod_lt (l - b) ha
      have hr : (i - b) % a = (l - b) % a := by omega
      have hq : (i - b) / a < (l - b) / a := by
        by_contra hq
        have := Nat.mul_le_mul_left a (not_lt.mp hq)
        omega
      unfold gridv at i3 l3
      omega)
    (fun n _ => mem_range.mpr (by omega))
    (fun n hn => by
      obtain ⟨n1, n2, n3⟩ := hw n hn
      have := Nat.div_lt_of_lt_mul (show n - b < a*a by omega)
      have := Nat.mod_lt (n - b) ha
      unfold gridv at n3; omega)
    (fun r _ => by omega)
  rwa [sum_lin] at h

/-! ## Totals and signs -/

theorem lens_nonneg {j g : ℕ} {H L : ℤ} {G : ℕ → ℤ}
    (hG : ∀ m < g, L < G m ∧ G m < H) (hL : 2*(j:ℤ)+2 ≤ L) (hLH : L < H)
    {n : ℕ} (hn : n < 4*j+8+g) : 0 ≤ lensAt j g H L G n := by
  obtain s | s | s | s | s | s | s | s | s := seg_or j g n <;> lens_spec hG hn s <;> omega

theorem piece_up {f : ℕ → ℤ} (α m : ℕ) (A : ℤ) (h : ∀ i < m, f (α+i) = A + i) :
    ∑ i ∈ range m, f (α+i) = m*A + tri m := by
  rw [← sum_lin]; exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem piece_dn {f : ℕ → ℤ} (α m : ℕ) (A : ℤ) (h : ∀ i < m, f (α+i) = A - i) :
    ∑ i ∈ range m, f (α+i) = m*A - tri m := by
  rw [show (m:ℤ)*A - tri m = ∑ c ∈ range m, (A - (c:ℤ)) by
    rw [sum_sub_distrib, tri_range]; simp]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem lens_at_p (j g : ℕ) (H L : ℤ) (G : ℕ → ℤ) : lensAt j g H L G (2*j+3+g) = H+j+1 := by
  unfold lensAt; split_ifs <;> omega

theorem lens_at_t (j g : ℕ) (H L : ℤ) (G : ℕ → ℤ) : lensAt j g H L G (2*j+4+g) = L-j-2 := by
  unfold lensAt; split_ifs <;> omega

theorem lens_at_last (j g : ℕ) (H L : ℤ) (G : ℕ → ℤ) : lensAt j g H L G (4*j+7+g) = H := by
  unfold lensAt; split_ifs <;> omega

/-- The total of the lens, band by band. -/
theorem lens_sum (j g : ℕ) (H L : ℤ) (G : ℕ → ℤ) :
    ∑ n ∈ range (4*j+8+g), lensAt j g H L G n =
      H + ((j+2)*L - tri (j+2)) + (j*(H+1) + tri j) + ∑ i ∈ range g, G i + (H+j+1)
      + (L-j-2) + (j*(H+j) - tri j) + ((j+2)*(L-j-1) + tri (j+2)) + H := by
  rw [show 4*j+8+g = 1+(j+2)+j+g+1+1+j+(j+2)+1 by omega]
  rw [sum_range_add _ (1+(j+2)+j+g+1+1+j+(j+2)) 1, sum_range_add _ (1+(j+2)+j+g+1+1+j) (j+2),
    sum_range_add _ (1+(j+2)+j+g+1+1) j, sum_range_add _ (1+(j+2)+j+g+1) 1,
    sum_range_add _ (1+(j+2)+j+g) 1, sum_range_add _ (1+(j+2)+j) g, sum_range_add _ (1+(j+2)) j,
    sum_range_add _ 1 (j+2)]
  simp only [sum_range_one]
  have e1 := piece_dn (f := lensAt j g H L G) 1 (j+2) L (fun i hi => by
    unfold lensAt; split_ifs <;> push_cast <;> omega)
  have e2 := piece_up (f := lensAt j g H L G) (1+(j+2)) j (H+1) (fun i hi => by
    unfold lensAt; split_ifs <;> push_cast <;> omega)
  have e3 : ∑ i ∈ range g, lensAt j g H L G (1+(j+2)+j+i) = ∑ i ∈ range g, G i :=
    sum_congr rfl fun i hi => by
      rw [mem_range] at hi
      unfold lensAt; split_ifs <;> first | omega | (congr 1; omega)
  have e4 := piece_dn (f := lensAt j g H L G) (1+(j+2)+j+g+1+1) j (H+j) (fun i hi => by
    unfold lensAt; split_ifs <;> push_cast <;> omega)
  have e5 := piece_up (f := lensAt j g H L G) (1+(j+2)+j+g+1+1+j) (j+2) (L-j-1) (fun i hi => by
    unfold lensAt; split_ifs <;> push_cast <;> omega)
  have s0 : lensAt j g H L G 0 = H := by simp [lensAt]
  have s1 : lensAt j g H L G (1+(j+2)+j+g+0) = H+j+1 := by
    rw [show 1+(j+2)+j+g+0 = 2*j+3+g by omega]; exact lens_at_p j g H L G
  have s2 : lensAt j g H L G (1+(j+2)+j+g+1+0) = L-j-2 := by
    rw [show 1+(j+2)+j+g+1+0 = 2*j+4+g by omega]; exact lens_at_t j g H L G
  have s3 : lensAt j g H L G (1+(j+2)+j+g+1+1+j+(j+2)+0) = H := by
    rw [show 1+(j+2)+j+g+1+1+j+(j+2)+0 = 4*j+7+g by omega]; exact lens_at_last j g H L G
  rw [e1, e2, e3, e4, e5, s0, s1, s2, s3]
  push_cast; ring

/-! ## From positions to the game -/

theorem cap_of {k : ℕ} {v : ℕ → ℤ} {S : ℤ}
    (hup : ∀ u : Finset ℕ, (∀ n ∈ u, n < k*k) → UpOn v u → ∑ n ∈ u, v n ≤ S)
    (hdn : ∀ u : Finset ℕ, (∀ n ∈ u, n < k*k) → DnOn v u → ∑ n ∈ u, v n ≤ S) :
    Cap (fun p : Idx k => v p.val) S := by
  intro s hs
  refine le_trans (le_of_eq (sum_map s Fin.valEmbedding v).symm) ?_
  have hmem : ∀ n ∈ s.map Fin.valEmbedding, n < k*k := by
    intro n hn; obtain ⟨i, _, rfl⟩ := mem_map.mp hn; exact i.isLt
  rcases hs with h | h
  · refine hup _ hmem ?_
    intro n hn m hm hnm
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hn; obtain ⟨l, hl, rfl⟩ := mem_map.mp hm
    simp only [Fin.valEmbedding_apply] at hnm ⊢
    have hne : i ≠ l := by rintro rfl; exact lt_irrefl _ hnm
    rcases h i hi l hl hne with ⟨_, e⟩ | ⟨e1, _⟩
    · exact e
    · exact absurd (Fin.lt_def.mp e1) (by omega)
  · refine hdn _ hmem ?_
    intro n hn m hm hnm
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hn; obtain ⟨l, hl, rfl⟩ := mem_map.mp hm
    simp only [Fin.valEmbedding_apply] at hnm ⊢
    have hne : i ≠ l := by rintro rfl; exact lt_irrefl _ hnm
    rcases h i hi l hl hne with ⟨_, e⟩ | ⟨e1, _⟩
    · exact e
    · exact absurd (Fin.lt_def.mp e1) (by omega)

/-- **Three-band lens lower bound.** For every `k ≥ 3`, no uniform threshold of the
integer coin game lies below `k(k-1)(k-2)`; that is, `B_k ≥ k(k-1)(k-2)`. -/
theorem lens_lower (k : ℕ) (hk : 3 ≤ k) {b : ℤ} (h : Uniform k b) :
    (k:ℤ)*(k-1)*(k-2) ≤ b := by
  by_contra! bad
  obtain ⟨j, rfl⟩ : ∃ j, k = j+3 := ⟨k-3, by omega⟩
  have hj0 : (0:ℤ) ≤ j := by positivity
  have hj2 : (0:ℤ) ≤ (j:ℤ)*j := by positivity
  have t1 := two_tri (j+1)
  have t2 := two_tri (j+2)
  have t21 := tri_two j
  have t32 : tri (j+3) = tri (j+2) + ((j:ℤ)+2) := by
    show tri ((j+2)+1) = _; rw [tri_succ]; push_cast; ring
  push_cast at t1 t2
  -- the family
  let M : ℤ := ((j:ℤ)+3)*((j:ℤ)+1)
  let H : ℤ := ((j:ℤ)+3)*M
  let L : ℤ := ((j:ℤ)+1)*M + j + 1
  let c : ℤ := ((j:ℤ)+2)*M - 1
  let S : ℤ := ((j:ℤ)+3)*((j:ℤ)+2)*M + tri (j+2)
  let g : ℕ := (j+1)*(j+1)
  let G : ℕ → ℤ := gridv (j+1) c
  let Cg : ℤ := ((j+1 : ℕ) : ℤ)*c + tri (j+1)
  have hL : 2*(j:ℤ)+2 ≤ L := by simp only [L, M]; nlinarith
  have hLH : L < H := by simp only [L, H, M]; nlinarith
  have hc0 : 0 ≤ c := by simp only [c, M]; nlinarith
  have hca : ((j+1 : ℕ) : ℤ) ≤ c := by simp only [c, M]; push_cast; nlinarith
  have hG : ∀ m < g, L < G m ∧ G m < H := by
    intro m hm
    have hb := gridv_bounds (a := j+1) c hm
    push_cast at hb
    have k1 : c - ((j:ℤ)+1) - L = (j:ℤ)*j + 2*j := by simp only [c, L, M]; ring
    have k2 : H - c - ((j:ℤ)+1) = (j:ℤ)*j + 3*j + 3 := by simp only [c, H, M]; ring
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hA : ((j:ℤ)+2)*H + tri (j+2) ≤ S := by simp only [H, S]; nlinarith
  have hB : ((j:ℤ)+3)*L + H - ((j:ℤ)+1) - tri (j+2) ≤ S := by
    simp only [L, H, S, M]; nlinarith
  have hC : L + H + ((j:ℤ)+1) + Cg ≤ S := by
    simp only [L, H, S, Cg, c, M]; push_cast; nlinarith
  have e : (j+3)*(j+3) = 4*j+8+g := by simp only [g]; ring
  have gup : ∀ w : Finset ℕ, (∀ n ∈ w, lensSeg j g n = 3 ∧ n < 4*j+8+g) →
      UpOn (lensAt j g H L G) w → ∑ n ∈ w, lensAt j g H L G n ≤ Cg := by
    intro w hw upw
    refine grid_up (j+1) (2*j+3) c (by omega) (fun n hn => ?_) hc0 upw
    obtain ⟨sn, hn'⟩ := hw n hn
    have := spec3 hG hn' sn
    exact ⟨by omega, by omega, this.2.2.2.2⟩
  have gdn : ∀ w : Finset ℕ, (∀ n ∈ w, lensSeg j g n = 3 ∧ n < 4*j+8+g) →
      DnOn (lensAt j g H L G) w → ∑ n ∈ w, lensAt j g H L G n ≤ Cg := by
    intro w hw dnw
    refine grid_dn (j+1) (2*j+3) c (by omega) (fun n hn => ?_) hc0 dnw
    obtain ⟨sn, hn'⟩ := hw n hn
    have := spec3 hG hn' sn
    exact ⟨by omega, by omega, this.2.2.2.2⟩
  have cap : Cap (fun p : Idx (j+3) => lensAt j g H L G p.val) S :=
    cap_of (fun u hu up => lens_up hG hL hLH gup hA hB hC u (fun n hn => by
        have := hu n hn; omega) up)
      (fun u hu dn => lens_dn hG hL hLH gdn hA hB hC u (fun n hn => by
        have := hu n hn; omega) dn)
  -- the total
  have hgs := gridv_sum (j+1) hca
  have hsum : ∑ p : Idx (j+3), lensAt j g H L G p.val =
      H + ((j+2)*L - tri (j+2)) + (j*(H+1) + tri j) + ((j+1 : ℕ) : ℤ)*((j+1 : ℕ) : ℤ)*c
      + (H+j+1) + (L-j-2) + (j*(H+j) - tri j) + ((j+2)*(L-j-1) + tri (j+2)) + H := by
    rw [Fin.sum_univ_eq_sum_range (fun n => lensAt j g H L G n), e, lens_sum, ← hgs]
  have mem : S ∈ budgets (j+3) _ :=
    ⟨fun p : Idx (j+3) => lensAt j g H L G p.val,
      fun p => lens_nonneg hG hL hLH (by have := p.isLt; omega), hsum, cap⟩
  have hb : b + 1 ≤ ((j+3 : ℕ) : ℤ)*(((j+3 : ℕ) : ℤ)-1)*(((j+3 : ℕ) : ℤ)-2) := bad
  push_cast at hb
  have hk2 : (0:ℤ) ≤ ((j:ℤ)+3)*((j:ℤ)+3) := by positivity
  have hbk := mul_le_mul_of_nonneg_left hb hk2
  have ht := threshold_test (k := j+3) (by omega) h (by
    push_cast; simp only [H, L, c, M]; nlinarith) mem
  push_cast at ht
  simp only [H, L, c, S, M] at ht
  nlinarith

#print axioms keysum
#print axioms lens_up
#print axioms lens_dn
#print axioms grid_up
#print axioms grid_dn
#print axioms gridv_sum
#print axioms lens_sum
#print axioms cap_of
#print axioms lens_lower
end Piles
