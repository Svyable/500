module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The integer monotone game
The final namespace CoinStability contains the four compared statements.
All proofs are included here so the Challenge uses only Mathlib and has no holes.
See Solution for the short statement list.
-/
@[expose] public section

/- Core -/
open Finset MeasureTheory
namespace Piles
variable {ι : Type} [Fintype ι]

def Chain (R : ι → ι → Prop) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j ∨ R j i

omit [Fintype ι] in
theorem Chain.sub {R : ι → ι → Prop} {s t : Finset ι} (h : Chain R s)
    (ht : t ⊆ s) : Chain R t :=
  fun i hi j hj => h i (ht hi) j (ht hj)

structure OrderData (R : ι → ι → Prop) : Prop where
  irr : ∀ i, ¬ R i i
  tr : ∀ {i j l}, R i j → R j l → R i l

theorem positions {R : ι → ι → Prop} (o : OrderData R)
    {α : Type} [LinearOrder α] [AddCommMonoid α] [IsOrderedAddMonoid α]
    (w : ι → α) (D : α) (cap : ∀ s, Chain R s → ∑ i ∈ s, w i ≤ D) :
    ∃ x : ι → α, (∀ i, 0 ≤ x i) ∧ (∀ i, x i + w i ≤ D) ∧
      ∀ i j, R i j → x i + w i ≤ x j := by
  classical
  let A := fun i => univ.filter (fun s : Finset ι => Chain R s ∧ ∀ j ∈ s, R j i)
  have ex (i : ι) : (A i).Nonempty := ⟨∅, by apply mem_filter.mpr; simp [Chain]⟩
  choose s hs hm using fun i => exists_max_image (A i) (fun t => ∑ a ∈ t, w a) (ex i)
  have data (i : ι) := (mem_filter.mp (hs i)).2
  have hi (i : ι) : i ∉ s i := fun h => o.irr i ((data i).2 i h)
  have hc (i : ι) : Chain R (insert i (s i)) := by
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact (ne rfl).elim
    · exact Or.inr ((data _).2 _ hb)
    · exact Or.inl ((data _).2 _ ha)
    · exact (data _).1 a ha b hb ne
  refine ⟨fun i => ∑ a ∈ s i, w a, ?_, ?_, ?_⟩
  · intro i
    simpa using hm i ∅ (by apply mem_filter.mpr; simp [Chain])
  · intro i
    simpa [sum_insert, hi i, add_comm] using cap _ (hc i)
  · intro i j hij
    have hh : insert i (s i) ∈ A j := by
      refine mem_filter.mpr ⟨mem_univ _, hc i, ?_⟩
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hij
      · exact o.tr ((data i).2 a ha) hij
    simpa [sum_insert, hi i, add_comm] using hm j _ hh

theorem area {R T : ι → ι → Prop} (o : OrderData R) (p : OrderData T)
    (cover : ∀ i j, i ≠ j → R i j ∨ R j i ∨ T i j ∨ T j i)
    (w : ι → ℝ) (D : ℝ) (hw : ∀ i, 0 ≤ w i) (hd : 0 ≤ D)
    (a : ∀ s, Chain R s → ∑ i ∈ s, w i ≤ D)
    (b : ∀ s, Chain T s → ∑ i ∈ s, w i ≤ D) :
    ∑ i, w i ^ 2 ≤ D ^ 2 := by
  classical
  obtain ⟨x,hx,ex,rx⟩ := positions o w D a
  obtain ⟨y,hy,ey,ry⟩ := positions p w D b
  let box (i : ι) := Set.Ico (x i) (x i+w i) ×ˢ Set.Ico (y i) (y i+w i)
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have dis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint box := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨h1,h2⟩,h3,h4⟩ ⟨⟨h5,h6⟩,h7,h8⟩
    rcases cover i j ne with h | h | h | h
    · exact (not_lt_of_ge ((rx i j h).trans h5)) h2
    · exact (not_lt_of_ge ((rx j i h).trans h1)) h6
    · exact (not_lt_of_ge ((ry i j h).trans h7)) h4
    · exact (not_lt_of_ge ((ry j i h).trans h3)) h8
  have sub : (⋃ i ∈ (univ : Finset ι), box i) ⊆ Set.Ico 0 D ×ˢ Set.Ico 0 D := by
    intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_,⟨h1,h2⟩,h3,h4⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨(hx i).trans h1,h2.trans_le (ex i)⟩,(hy i).trans h3,h4.trans_le (ey i)⟩
  have h := measureReal_mono (μ := μ) sub (by simp [μ, Measure.prod_prod]; finiteness)
  rw [measureReal_biUnion_finset dis (by intro i _; exact measurableSet_Ico.prod measurableSet_Ico)
    (by intro i _; simp [μ, box, Measure.prod_prod]; finiteness)] at h
  simpa [μ, box, measureReal_def, Measure.prod_prod, Real.volume_Ico, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal, hw, hd, pow_two] using h

theorem cauchy (f : ι → ℝ) (s : Finset ι) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * ∑ i, f i^2 :=
  sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))

theorem variance {k : ℕ} (n : Fintype.card ι = k*k) (f : ι → ℝ) (b : ℝ) :
    ∑ i, (f i-b)^2 = ∑ i, f i^2 - 2*b*(∑ i, f i) + (k*b)^2 := by
  simp_rw [show ∀ a : ℝ, (a-b)^2 = a^2 - 2*b*a + b^2 by intro a; ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp [n]
  ring
end Piles

/- Rank -/
open Finset
namespace Piles
variable {k : ℕ}
abbrev Idx (k : ℕ) := Fin (k*k)
abbrev Cell (k : ℕ) := Fin k × Fin k

def up (x : Idx k → ℤ) (i j : Idx k) := i < j ∧ x i ≤ x j
def down (x : Idx k → ℤ) (i j : Idx k) := i < j ∧ x j ≤ x i

def Cap (x : Idx k → ℤ) (S : ℤ) : Prop :=
  ∀ s, Chain (up x) s ∨ Chain (down x) s → ∑ i ∈ s, x i ≤ S

theorem ups (x : Idx k → ℤ) : OrderData (up x) :=
  ⟨fun i h => (lt_irrefl i) h.1, fun h g => ⟨h.1.trans g.1,h.2.trans g.2⟩⟩
theorem downs (x : Idx k → ℤ) : OrderData (down x) :=
  ⟨fun i h => (lt_irrefl i) h.1, fun h g => ⟨h.1.trans g.1,g.2.trans h.2⟩⟩
theorem covers (x : Idx k → ℤ) (i j : Idx k) (h : i ≠ j) :
    up x i j ∨ up x j i ∨ down x i j ∨ down x j i := by
  unfold up down
  rcases lt_or_gt_of_ne h with h | h <;> rcases le_total (x i) (x j) with g | g <;> tauto

theorem short (hk : 0 < k) {B A r : ℤ} (ha : 0 < A) (hr : 0 ≤ r)
    (big : (2*(k:ℤ)*(k+1)+3)*A ≤ B)
    (x : Idx k → ℤ) (hx : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = k*k*B+r)
    (cap : Cap x (k*B+A)) (s : Finset (Idx k))
    (hs : Chain (up x) s ∨ Chain (down x) s) : s.card ≤ k := by
  have hb : (k:ℤ)*A < B ∧ A < B := by
    have h1 := mul_pos (show (0:ℤ) < k by omega) ha
    have h2 := mul_pos (show (0:ℤ) < k by omega) h1
    constructor <;> linarith
  have bp : 0 < B := by omega
  have harea : ∑ i, x i ^ 2 ≤ ((k:ℤ)*B+A)^2 := by
    have h := area (ups x) (downs x) (covers x) (fun i => (x i:ℝ)) ((k:ℝ)*B+A)
      (fun i => by exact_mod_cast hx i) (by positivity)
      (fun u hu => by exact_mod_cast cap u (.inl hu))
      (fun u hu => by exact_mod_cast cap u (.inr hu))
    exact_mod_cast h
  by_contra bad
  obtain ⟨u,hu,hn⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
  have hsum := cap u (hs.imp (fun h => h.sub hu) (fun h => h.sub hu))
  have he : ∑ i, (B-x i)^2 ≤ 2*k*B*A+A^2 := by
    simp_rw [show ∀ a : ℤ, (B-a)^2 = B^2 - 2*B*a+a^2 by intro a; ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum, mass]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    nlinarith [mul_nonneg bp.le hr]
  have h1 : (B-A)^2 ≤ (∑ i ∈ u, (B-x i))^2 := by
    rw [sum_sub_distrib, sum_const, hn, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ (by omega) (by linarith) _
  have h2 := sq_sum_le_card_mul_sum_sq (s := u) (f := fun i => B-x i)
  rw [hn, Nat.cast_add, Nat.cast_one] at h2
  have h3 := (sum_le_sum_of_subset_of_nonneg (f := fun i => (B-x i)^2)
    (subset_univ u) (fun i _ _ => sq_nonneg _)).trans he
  have h4 := (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right big bp.le, mul_lt_mul_of_pos_right hb.1 ha]

theorem ranks (x : Idx k → ℤ)
    (h : ∀ s, Chain (up x) s ∨ Chain (down x) s → s.card ≤ k) :
    ∃ e : Cell k ≃ Idx k, (∀ i j, up x (e i) (e j) → i.1 < j.1) ∧
      (∀ i j, down x (e i) (e j) → i.2 < j.2) := by
  obtain ⟨a,_,ha,ga⟩ := positions (ups x) (fun _ => (1:ℕ)) k
    (fun s hs => by simpa using h s (.inl hs))
  obtain ⟨b,_,hb,gb⟩ := positions (downs x) (fun _ => (1:ℕ)) k
    (fun s hs => by simpa using h s (.inr hs))
  let f : Idx k → Cell k := fun i => (⟨a i,ha i⟩,⟨b i,hb i⟩)
  have inj : Function.Injective f := by
    intro i j he
    have h1 : a i = a j := congrArg (fun z : Cell k => z.1.val) he
    have h2 : b i = b j := congrArg (fun z : Cell k => z.2.val) he
    by_contra ne
    rcases covers x i j ne with h | h | h | h
    · have := ga _ _ h; omega
    · have := ga _ _ h; omega
    · have := gb _ _ h; omega
    · have := gb _ _ h; omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Idx,Cell]⟩)
  refine ⟨e.symm, ?_, ?_⟩
  · intro i j h
    have hh : (e (e.symm i)).1 < (e (e.symm j)).1 := ga _ _ h
    simpa using hh
  · intro i j h
    have hh : (e (e.symm i)).2 < (e (e.symm j)).2 := gb _ _ h
    simpa using hh
end Piles

/- Counts -/
namespace CoinSquare

-- Concentrate two partial layers into a full layer and a remainder.
theorem concentrate (k a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ k) (g : b ≤ k) :
    a*a+b*b ≤ if a+b < k then (a+b)*(a+b) else k*k+(a+b-k)*(a+b-k) := by
  have := Int.mul_nonneg ha hb
  have h' := Int.mul_nonneg (show 0 ≤ k-a by omega) (show 0 ≤ k-b by omega)
  split <;> grind

def squares (l : List Int) : Int := (l.map fun a => a*a).sum

theorem layers (k : Int) (hk : 0 < k) (l : List Int)
    (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ k) :
    ∃ q s : Int, 0 ≤ s ∧ s < k ∧ l.sum = q*k+s ∧ squares l ≤ q*k*k+s*s := by
  induction l with
  | nil => exact ⟨0, 0, by simp [squares, hk]⟩
  | cons a l ih =>
    obtain ⟨q,s,hs,ht,hl,he⟩ := ih (fun b hb => h b (by simp [hb]))
    obtain ⟨ha,hb⟩ := h a (by simp)
    have hc := concentrate k a s ha hs hb (by omega)
    have hr : squares (a::l) = a*a + squares l := by simp [squares]
    rw [hr, List.sum_cons]
    split at hc
    · exact ⟨q,a+s,by omega,by omega,by omega,by omega⟩
    · exact ⟨q+1,a+s-k,by omega,by omega,by grind,by grind⟩

theorem cap (k Q t : Int) (hk : 0 < k) (ht : 0 ≤ t) (hu : t < k)
    (l : List Int) (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ k) (cost : l.sum ≤ Q*k+t) :
    squares l ≤ Q*k*k+t*t := by
  obtain ⟨q,s,hs,hb,hl,he⟩ := layers k hk l h
  have h1 := Int.mul_self_le_mul_self hs (show s ≤ k by omega)
  have h2 := Int.mul_nonneg ht ht
  by_cases hq : q < Q
  · have := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ Q by omega)
      (Int.mul_nonneg (Int.le_of_lt hk) (Int.le_of_lt hk))
    grind
  · have := Int.mul_le_mul_of_nonneg_right (show Q ≤ q by omega) (Int.le_of_lt hk)
    have eq : q = Q := by
      apply Classical.byContradiction
      intro hn
      have := Int.mul_le_mul_of_nonneg_right (show Q+1 ≤ q by omega) (Int.le_of_lt hk)
      grind
    subst q
    have := Int.mul_self_le_mul_self hs (show s ≤ t by omega)
    omega

end CoinSquare

open Finset
namespace Piles
variable {k : ℕ}

def level (a : Fin k → ℤ) (j : ℕ) := univ.filter (fun i => (j:ℤ) < a i)

theorem tally {n : ℕ} {x : ℤ} (hx : 0 ≤ x) (hn : x ≤ n) :
    (∑ j ∈ range n, if (j:ℤ) < x then (1:ℤ) else 0) = x := by
  rw [← sum_filter, show (range n).filter (fun j : ℕ => (j:ℤ) < x) = range x.toNat by
    ext i; simp; omega]
  simp [hx]

theorem level_sum (a : Fin k → ℤ) (n : ℕ) (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, a i ≤ n) :
    (∑ j ∈ range n, ((level a j).card : ℤ)) = ∑ i, a i := by
  simp only [level, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => tally (ha i) (hn i)

theorem level_bound (a : Fin k → ℤ) (n : ℕ) (Q t : ℤ)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : t < k)
    (ha : ∀ i, 0 ≤ a i) (hn : ∀ i, a i ≤ n) (cost : ∑ i, a i ≤ Q*k+t) :
    (∑ j ∈ range n, ((level a j).card : ℤ)^2) ≤ Q*k*k+t*t := by
  let f : ℕ → ℤ := fun j => (level a j).card
  have eq (g : ℕ → ℤ) : ((range n).toList.map g).sum = ∑ j ∈ range n, g j := by
    rw [← List.sum_toFinset g (nodup_toList _), toList_toFinset]
  have h := CoinSquare.cap k Q t (by omega) ht hu ((range n).toList.map f)
    (by
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      have : (level a j).card ≤ k := by simpa using card_le_univ (level a j)
      unfold f; omega)
    (by rw [eq]; exact (level_sum a n ha hn).le.trans cost)
  unfold CoinSquare.squares at h
  rw [List.map_map, eq] at h
  simpa [f,pow_two, Function.comp_def] using h

theorem corner (a b : Fin k → ℤ) (Q t : ℤ)
    (hk : 0 < k) (ht : 0 ≤ t) (hu : t < k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ca : ∑ i, a i ≤ Q*k+t) (cb : ∑ i, b i ≤ Q*k+t) :
    (∑ i, ∑ j, min (a i) (b j)) ≤ Q*k*k+t*t := by
  let n := (∑ i, a i + ∑ i, b i).toNat
  have na (i) : a i ≤ n := by
    have := single_le_sum (s := univ) (f := a) (fun j _ => ha j) (mem_univ i)
    have h := sum_nonneg (s := univ) (f := b) (fun j _ => hb j)
    unfold n; omega
  have nb (i) : b i ≤ n := by
    have := single_le_sum (s := univ) (f := b) (fun j _ => hb j) (mem_univ i)
    have h := sum_nonneg (s := univ) (f := a) (fun j _ => ha j)
    unfold n; omega
  have hl (i j) : min (a i) (b j) =
      ∑ l ∈ range n, (if (l:ℤ) < a i then (1:ℤ) else 0)*(if (l:ℤ) < b j then 1 else 0) := by
    conv => lhs; rw [← tally (le_min (ha i) (hb j)) ((min_le_left _ _).trans (na i))]
    apply sum_congr rfl
    intro l _
    split_ifs <;> first | rfl | omega
  have he : (∑ i, ∑ j, min (a i) (b j)) =
      ∑ l ∈ range n, ((level a l).card : ℤ)*(level b l).card := by
    simp_rw [hl]
    simp_rw [show ∀ i, (∑ j : Fin k, ∑ l ∈ range n,
      (if (l:ℤ) < a i then (1:ℤ) else 0)*(if (l:ℤ) < b j then 1 else 0)) =
      ∑ l ∈ range n, ∑ j : Fin k,
      (if (l:ℤ) < a i then (1:ℤ) else 0)*(if (l:ℤ) < b j then 1 else 0) by intro; rw [sum_comm]]
    rw [sum_comm]
    simp only [level, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  have h : 2*(∑ l ∈ range n, ((level a l).card : ℤ)*(level b l).card) ≤
      (∑ l ∈ range n, ((level a l).card : ℤ)^2) + ∑ l ∈ range n, ((level b l).card : ℤ)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun l _ => by nlinarith [sq_nonneg (((level a l).card:ℤ)-(level b l).card)]
  linarith [level_bound a n Q t hk ht hu ha na ca, level_bound b n Q t hk ht hu hb nb cb]
end Piles

/- Grid -/
open Finset
namespace Piles
variable {k : ℕ}

def tri (k : ℕ) : ℤ := ∑ i : Fin k, (i.val : ℤ)

theorem tri_eq (k : ℕ) : tri k = ↑(k*(k-1)/2) := by
  unfold tri
  rw [← sum_range_id, Nat.cast_sum]
  exact Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) k

theorem twice (hk : 0 < k) : 2*tri k = (k:ℤ)*(k-1) := by
  have h : (∑ i : Fin k, i.val)*2 = k*(k-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id_mul_two]
  unfold tri
  rw [mul_comm, ← Nat.cast_sum, ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, h,
    Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]

theorem rise (f : Fin k → ℤ) (h : StrictMono f) (i j : Fin k) (hij : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  change i ≤ j at hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; simp
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; simp
    have hs := h (show (⟨j,by omega⟩ : Fin k) < ⟨j+1,hj⟩ by simp)
    have hp := ih (by omega) (by omega)
    simp only [Nat.cast_add,Nat.cast_one] at *
    omega

theorem edge {x : Idx k → ℤ} {S : ℤ} (cap : Cap x S)
    (v : Fin k → Idx k) (inj : Function.Injective v)
    (h : (∀ i j, i < j → up x (v i) (v j)) ∨ (∀ i j, i < j → down x (v i) (v j))) :
    ∑ i, x (v i) ≤ S := by
  rw [← sum_image inj.injOn]
  apply cap
  have aux (R : Idx k → Idx k → Prop) (g : ∀ i j, i < j → R (v i) (v j)) :
      Chain R (univ.image v) := by
    intro i hi j hj ne
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    rcases lt_trichotomy u w with l|l|l
    · exact Or.inl (g _ _ l)
    · exact (ne (congrArg v l)).elim
    · exact Or.inr (g _ _ l)
  exact h.imp (aux _) (aux _)

theorem envelope (hk : 0 < k) {x : Idx k → ℤ} {S : ℤ} (hx : ∀ i, 0 ≤ x i)
    (cap : Cap x S) (e : Cell k ≃ Idx k)
    (u : ∀ i j, up x (e i) (e j) → i.1 < j.1)
    (d : ∀ i j, down x (e i) (e j) → i.2 < j.2) :
    ∃ a b : Fin k → ℤ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∑ i, a i) ≤ S-tri k+k*k ∧ (∑ i, b i) ≤ S-tri k+k*k ∧
      (∑ i, x i)+k*k*k ≤ ∑ i, ∑ j, min (a i) (b j) := by
  let z : Fin k := ⟨0,hk⟩
  let l : Fin k := ⟨k-1,by omega⟩
  let f := fun i j => x (e (i,j))
  have col (j i i' : Fin k) (hi : i < i') :
      up x (e (i,j)) (e (i',j)) ∧ f i j < f i' j := by
    have ne : e (i,j) ≠ e (i',j) := e.injective.ne (by simp [hi.ne])
    have h := covers x _ _ ne
    have h1 := u (i',j) (i,j)
    have h2 := d (i,j) (i',j)
    have h3 := d (i',j) (i,j)
    simp only [up,down,lt_self_iff_false] at *
    unfold f
    grind
  have row (i j j' : Fin k) (hj : j < j') :
      down x (e (i,j)) (e (i,j')) ∧ f i j' < f i j := by
    have ne : e (i,j) ≠ e (i,j') := e.injective.ne (by simp [hj.ne])
    have h := covers x _ _ ne
    have h1 := d (i,j') (i,j)
    have h2 := u (i,j) (i,j')
    have h3 := u (i,j') (i,j)
    simp only [up,down,lt_self_iff_false] at *
    unfold f
    grind
  let a := fun i : Fin k => f i z - i.val + k
  let b := fun j : Fin k => f l j + j.val + 1
  refine ⟨a,b,?_,?_,?_,?_,?_⟩
  · intro i; unfold a f; have := hx (e (i,z)); omega
  · intro j; unfold b f; have := hx (e (l,j)); omega
  · have h := edge cap (fun i => e (i,z)) (fun i j he => congrArg Prod.fst (e.injective he))
      (.inl fun i j hij => (col z i j hij).1)
    simp only [a,f,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,tri]
    linarith
  · have h := edge cap (fun j => e (l,j)) (fun i j he => congrArg Prod.snd (e.injective he))
      (.inr fun i j hij => (row l i j hij).1)
    have ht := twice hk
    simp only [b,f,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,tri] at *
    linarith
  have eq : (∑ i, x i)+k*k*k = ∑ i : Fin k, ∑ j : Fin k, (f i j-i.val+j.val+k) := by
    rw [← e.sum_comp x, Fintype.sum_prod_type]
    simp only [f,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum]
    ring
  rw [eq]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h1 := rise (fun t => -f i t) (fun a b h => neg_lt_neg (row i a b h).2) z j
    (show 0 ≤ j.val from Nat.zero_le _)
  have h2 := rise (fun t => f t j) (fun a b h => (col j a b h).2) i l
    (show i.val ≤ k-1 by omega)
  have hz : z.val = 0 := rfl
  have hl : l.val = k-1 := rfl
  unfold a b
  exact le_min (by omega) (by omega)
end Piles

/- Lower -/
open Finset
namespace Piles
variable {k : ℕ}

theorem grid_bound (hk : 0 < k) {x : Idx k → ℤ} {S B : ℤ} {r s : ℕ}
    (hx : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = k*k*B+r)
    (cap : Cap x S) (small : ∀ u, Chain (up x) u ∨ Chain (down x) u → u.card ≤ k)
    (hs : s ≤ k) (least : ∀ t : ℕ, t < s → t*t < r) :
    k*B+tri k+s ≤ S := by
  obtain ⟨e,u,d⟩ := ranks x small
  obtain ⟨a,b,ha,hb,ca,cb,h⟩ := envelope hk hx cap e u d
  rw [mass] at h
  have base : k*B+tri k ≤ S := by
    have h1 : (∑ i, ∑ j, min (a i) (b j)) ≤ ∑ i, ∑ _j : Fin k, a i :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => min_le_left _ _
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at h1
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < k by omega)
    linarith [mul_le_mul_of_nonneg_left ca (show (0:ℤ) ≤ k by omega),
      show (0:ℤ) ≤ r by omega]
  by_contra bad
  let t := (S-(k*B+tri k)).toNat
  have ht : (t:ℤ) = S-(k*B+tri k) := Int.toNat_of_nonneg (by omega)
  have hh := corner a b (B+k) t hk (by omega) (by omega) ha hb (by linarith) (by linarith)
  have hr : (t:ℤ)*t < r := by exact_mod_cast least t (by omega)
  linarith

theorem lower (hk : 0 < k) {x : Idx k → ℤ} {S B : ℤ} {r s : ℕ}
    (hx : ∀ i, 0 ≤ x i) (mass : ∑ i, x i = k*k*B+r) (cap : Cap x S)
    (hs : s ≤ k) (least : ∀ t : ℕ, t < s → t*t < r)
    (big : (2*(k:ℤ)*(k+1)+3)*(tri k+k) ≤ B) :
    k*B+tri k+s ≤ S := by
  by_contra bad
  have ht : 0 ≤ tri k := by rw [tri_eq]; omega
  have c : Cap x (k*B+(tri k+k)) := fun u hu => (cap u hu).trans (by omega)
  exact bad (grid_bound hk hx mass cap (short hk (by omega) (by omega) big x hx mass c) hs least)
end Piles

/- Bonus -/
open Finset
namespace Piles
variable {k : ℕ}

def extra (r s : ℕ) (p : Cell k) : ℤ :=
  if p.1.rev.val < s ∧ p.2.val < s ∧ s*p.1.rev.val+p.2.val < r then 1 else 0

theorem extras {r s : ℕ} (hs : s ≤ k) (hr : r ≤ s*s) :
    ∑ p : Cell k, extra r s p = (r:ℤ) := by
  classical
  by_cases hz : s = 0
  · subst s; simp at hr; simp [extra,hr]
  have hp : 0 < s := by omega
  let I := fun p : Cell k => p.1.rev.val < s ∧ p.2.val < s ∧ s*p.1.rev.val+p.2.val < r
  change (∑ p : Cell k, if I p then (1:ℤ) else 0) = _
  rw [← sum_filter, show (r:ℤ) = ∑ _t ∈ range r, (1:ℤ) by simp]
  apply sum_bij (fun p _ => s*p.1.rev.val+p.2.val)
  · intro p h; exact mem_range.mpr (mem_filter.mp h).2.2.2
  · intro p h q g e
    have hp' := (mem_filter.mp h).2.2.1
    have hq' := (mem_filter.mp g).2.2.1
    have e1 := congrArg (fun z => z / s) e
    have e2 := congrArg (fun z => z % s) e
    simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt hp', Nat.div_eq_of_lt hq', add_zero] at e1
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hp',Nat.mod_eq_of_lt hq'] at e2
    exact Prod.ext (Fin.rev_injective (Fin.ext e1)) (Fin.ext e2)
  · intro t h
    have ht := mem_range.mp h
    have hq := (Nat.div_lt_iff_lt_mul hp).mpr (ht.trans_le hr)
    have hm := Nat.mod_lt t hp
    let i : Fin k := ⟨t/s,by omega⟩
    let j : Fin k := ⟨t%s,by omega⟩
    refine ⟨(i.rev,j),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simp only [I,Fin.rev_rev,i,j,Nat.div_add_mod]; exact ⟨hq,hm,ht⟩
    · simp only [Fin.rev_rev,i,j,Nat.div_add_mod]
  · intros; rfl

def value (B : ℤ) (r s : ℕ) (p : Cell k) := B+p.1.val-p.2.val+extra r s p

theorem slope (B : ℤ) (r s : ℕ) (p q : Cell k)
    (h : p.1 ≤ q.1) (g : q.2 ≤ p.2) (ne : p ≠ q) :
    value B r s p < value B r s q := by
  have h1 : q.1.rev.val ≤ p.1.rev.val := by simp [Fin.val_rev]; omega
  have h2 := Nat.mul_le_mul_left s h1
  have h3 : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! hn; exact ne (Prod.ext hn.1 hn.2)
  unfold value extra
  split_ifs <;> omega

theorem mass_value (B : ℤ) {r s : ℕ} (hs : s ≤ k) (hr : r ≤ s*s) :
    (∑ p : Cell k, value B r s p) = k*k*B+r := by
  unfold value
  rw [sum_add_distrib,extras hs hr,Fintype.sum_prod_type]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum]
  ring

def charge (B : ℤ) (s : ℕ) (i : Fin k) := B+i.val+(if i.rev.val < s then (1:ℤ) else 0)

theorem charge_sum (B : ℤ) {s : ℕ} (hs : s ≤ k) :
    ∑ i : Fin k, charge B s i = k*B+tri k+s := by
  have he : (∑ i : Fin k, if i.rev.val < s then (1:ℤ) else 0) = s := by
    rw [show (∑ i : Fin k, if i.rev.val < s then (1:ℤ) else 0) =
        ∑ i : Fin k, if i.val < s then (1:ℤ) else 0 from
        Equiv.sum_comp Fin.revPerm (fun i : Fin k => if i.val < s then (1:ℤ) else 0),
        Fin.sum_univ_eq_sum_range (fun i => if i < s then (1:ℤ) else 0), ← sum_filter,
        show (range k).filter (fun i => i < s) = range s by ext; simp; omega]
    simp
  unfold charge
  rw [sum_add_distrib,he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl
end Piles

/- Upper -/
open Finset
namespace Piles
variable {k : ℕ}
def cell (i : Idx k) : Cell k := finProdFinEquiv.symm i

theorem before {i j : Idx k} (h : i < j) :
    (cell i).1 ≤ (cell j).1 ∧ ((cell i).1 = (cell j).1 → (cell i).2 < (cell j).2) := by
  have he (z : Idx k) : z.val = (cell z).2.val + k*(cell z).1.val := by
    rw [← finProdFinEquiv_apply_val]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply z).symm
  have hg := Fin.lt_def.mp h
  rw [he i,he j] at hg
  constructor
  · by_contra! bad
    have hm := Nat.mul_le_mul_left k (show (cell j).1.val+1 ≤ (cell i).1.val from bad)
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega
  · intro eq
    rw [eq] at hg
    omega

theorem collect {B : ℤ} {s : ℕ} (hb : 0 ≤ B) (hs : s ≤ k)
    {x : Idx k → ℤ} {R : Idx k → Idx k → Prop} (f : Idx k → Fin k)
    (h : ∀ i j, R i j → f i ≠ f j) (hval : ∀ i, x i ≤ charge B s (f i))
    (u : Finset (Idx k)) (hu : Chain R u) :
    ∑ i ∈ u, x i ≤ k*B+tri k+s := by
  have hin : Set.InjOn f ↑u := by
    intro a ha b hb' he
    by_contra ne
    exact (hu a ha b hb' ne).elim (fun g => h _ _ g he) (fun g => h _ _ g he.symm)
  rw [← charge_sum B hs]
  refine (sum_le_sum (s := u) (fun i _ => hval i)).trans ?_
  rw [← sum_image hin]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro i _ _
  unfold charge; split <;> omega

theorem attain {B : ℤ} {r s : ℕ} (hb : (k:ℤ) ≤ B)
    (hs : s ≤ k) (hr : r ≤ s*s) :
    ∃ x : Idx k → ℤ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = k*k*B+r ∧ Cap x (k*B+tri k+s) := by
  let x := fun i : Idx k => value B r s (cell i)
  have ne (i j : Idx k) (h : i < j) : cell i ≠ cell j :=
    finProdFinEquiv.symm.injective.ne h.ne
  refine ⟨x,?_,?_,?_⟩
  · intro i; unfold x value extra; split <;> omega
  · exact (Equiv.sum_comp finProdFinEquiv.symm (value B r s : Cell k → ℤ)).trans
      (mass_value B hs hr)
  intro u hu
  rcases hu with hu | hu
  · refine collect (x := x) (by omega : 0 ≤ B) hs (fun i => (cell i).1) ?_ ?_ u hu
    · intro i j h he
      have hh := slope B r s (cell j) (cell i) he.ge ((before h.1).2 he).le (ne i j h.1).symm
      exact (not_lt_of_ge h.2) hh
    · intro i; unfold x value extra charge; split_ifs <;> omega
  · refine collect (x := x) (by omega : 0 ≤ B) hs (fun i => (cell i).2.rev) ?_ ?_ u hu
    · intro i j h he
      have hh := slope B r s (cell i) (cell j) (before h.1).1
        (Fin.rev_injective he).ge (ne i j h.1)
      exact (not_lt_of_ge h.2) hh
    · intro i; unfold x value extra charge
      rw [Fin.rev_rev, Fin.val_rev (cell i).2]
      split_ifs <;> omega
end Piles

/- Game -/
open Finset
namespace Piles
variable {k : ℕ}

theorem up_iff (x : Idx k → ℤ) (u : Finset (Idx k)) :
    Chain (up x) u ↔ MonotoneOn x (↑u : Set (Idx k)) := by
  constructor
  · intro h i hi j hj hij
    rcases hij.eq_or_lt with he | hl
    · exact le_of_eq (congrArg x he)
    exact (h i hi j hj hl.ne).elim (fun v => v.2) (fun v => (hl.not_ge v.1.le).elim)
  · intro h i hi j hj ne
    exact (lt_or_gt_of_ne ne).imp (fun l => ⟨l,h hi hj l.le⟩) (fun l => ⟨l,h hj hi l.le⟩)

theorem down_iff (x : Idx k → ℤ) (u : Finset (Idx k)) :
    Chain (down x) u ↔ AntitoneOn x (↑u : Set (Idx k)) := by
  constructor
  · intro h i hi j hj hij
    rcases hij.eq_or_lt with he | hl
    · exact le_of_eq (congrArg x he.symm)
    exact (h i hi j hj hl.ne).elim (fun v => v.2) (fun v => (hl.not_ge v.1.le).elim)
  · intro h i hi j hj ne
    exact (lt_or_gt_of_ne ne).imp (fun l => ⟨l,h hi hj l.le⟩) (fun l => ⟨l,h hj hi l.le⟩)

theorem game (k r : ℕ) (B : ℤ) (hk : 0 < k) (hr : r < k*k)
    (big : (2*(k:ℤ)*(k+1)+3)*(↑(k*(k-1)/2 : ℕ)+k) ≤ B) :
    IsLeast {S : ℤ | ∃ x : Fin (k*k) → ℤ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = k*k*B+r ∧ ∀ u : Finset (Fin (k*k)),
        MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      (k*B+↑(k*(k-1)/2 : ℕ)+↑(if r = 0 then 0 else Nat.sqrt (r-1)+1 : ℕ)) := by
  let s := if r = 0 then 0 else Nat.sqrt (r-1)+1
  have hs : s ≤ k := by
    unfold s; split
    · omega
    · exact Nat.sqrt_lt.mpr (by omega)
  have hsq : r ≤ s*s := by
    unfold s; split
    · omega
    · have := Nat.lt_succ_sqrt (r-1); simp only [Nat.succ_eq_add_one] at this; omega
  have least (t : ℕ) (h : t < s) : t*t < r := by
    by_contra! bad
    have hh := Nat.sqrt_lt.mpr (show r-1 < t*t by unfold s at h; split at h <;> omega)
    unfold s at h; split at h <;> omega
  rw [← tri_eq] at big ⊢
  have ht : 0 ≤ tri k := by rw [tri_eq]; omega
  have hb : (k:ℤ) ≤ B := by
    have hp := mul_nonneg (show 0 ≤ 2*(k:ℤ)*(k+1) by positivity) (show 0 ≤ tri k+k by omega)
    linarith
  constructor
  · obtain ⟨x,hx,hm,hc⟩ := attain hb hs hsq
    refine ⟨x,hx,hm,fun u h => hc u ?_⟩
    exact h.imp (up_iff x u).mpr (down_iff x u).mpr
  · rintro S ⟨x,hx,hm,hc⟩
    exact lower hk hx hm (fun u h => hc u (h.imp (up_iff x u).mp (down_iff x u).mp)) hs least big
end Piles

/- Four piles -/
open Finset
namespace Four

def M (a b c : ℤ) := a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a

def Fits (x : Fin 4 → ℤ) (S : ℤ) :=
  ∀ u : Finset (Fin 4), MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S

def Has (x : Fin 4 → ℤ) :=
  M (x 0) (x 1) (x 2) ∨ M (x 0) (x 1) (x 3) ∨
  M (x 0) (x 2) (x 3) ∨ M (x 1) (x 2) (x 3)

variable {x : Fin 4 → ℤ} {S : ℤ}

theorem pair (h : Fits x S) (i j : Fin 4) (hij : i < j) : x i + x j ≤ S := by
  have hh : MonotoneOn x (↑({i,j} : Finset (Fin 4))) ∨
      AntitoneOn x (↑({i,j} : Finset (Fin 4))) := by
    rcases le_total (x i) (x j) with he | he
    · left; simp [MonotoneOn, hij.le, hij.not_ge, he]
    · right; simp [AntitoneOn, hij.le, hij.not_ge, he]
  simpa [hij.ne] using h _ hh

theorem triple (h : Fits x S) (i j k : Fin 4) (hij : i < j) (hjk : j < k)
    (hm : M (x i) (x j) (x k)) : x i+x j+x k ≤ S := by
  have hik := hij.trans hjk
  have hh : MonotoneOn x (↑({i,j,k} : Finset (Fin 4))) ∨
      AntitoneOn x (↑({i,j,k} : Finset (Fin 4))) := by
    rcases hm with ⟨a,b⟩ | ⟨a,b⟩
    · left; simp [MonotoneOn, hij.le, hij.not_ge, hjk.le, hjk.not_ge, hik.le, hik.not_ge, a,b,a.trans b]
    · right; simp [AntitoneOn, hij.le, hij.not_ge, hjk.le, hjk.not_ge, hik.le, hik.not_ge, a,b,a.trans b]
  simpa [hij.ne,hjk.ne,hik.ne,add_assoc] using h _ hh

set_option maxHeartbeats 1200000 in
theorem sharp (h : Fits x S) (hs : 0 < S) (ht : Has x) :
    3*(∑ i, x i)+2 ≤ 5*S := by
  rw [Fin.sum_univ_four]
  have p01 := pair h 0 1 (by decide)
  have p02 := pair h 0 2 (by decide)
  have p03 := pair h 0 3 (by decide)
  have p12 := pair h 1 2 (by decide)
  have p13 := pair h 1 3 (by decide)
  have p23 := pair h 2 3 (by decide)
  have t0 := triple h 1 2 3 (by decide) (by decide)
  have t1 := triple h 0 2 3 (by decide) (by decide)
  have t2 := triple h 0 1 3 (by decide) (by decide)
  have t3 := triple h 0 1 2 (by decide) (by decide)
  rcases ht with a|a|a|a
  · specialize t3 a; unfold M at *; omega
  · specialize t2 a; unfold M at *; omega
  · specialize t1 a; unfold M at *; omega
  · specialize t0 a; unfold M at *; omega

theorem cut (h : Fits x S) (ht : ¬Has x) :
    (∑ i, x i) ≤ 2*S-2 ∧ ((∑ i, x i) = 2*S-2 → S%2 = 1) := by
  rw [Fin.sum_univ_four]
  have p01 := pair h 0 1 (by decide)
  have p02 := pair h 0 2 (by decide)
  have p03 := pair h 0 3 (by decide)
  have p12 := pair h 1 2 (by decide)
  have p13 := pair h 1 3 (by decide)
  have p23 := pair h 2 3 (by decide)
  unfold Has M at ht
  omega

theorem enough (hx : ∀ i, 0 ≤ x i)
    (p01 : x 0+x 1 ≤ S) (p02 : x 0+x 2 ≤ S) (p03 : x 0+x 3 ≤ S)
    (p12 : x 1+x 2 ≤ S) (p13 : x 1+x 3 ≤ S) (p23 : x 2+x 3 ≤ S)
    (t0 : M (x 1) (x 2) (x 3) → x 1+x 2+x 3 ≤ S)
    (t1 : M (x 0) (x 2) (x 3) → x 0+x 2+x 3 ≤ S)
    (t2 : M (x 0) (x 1) (x 3) → x 0+x 1+x 3 ≤ S)
    (t3 : M (x 0) (x 1) (x 2) → x 0+x 1+x 2 ≤ S)
    (q : M (x 0) (x 1) (x 2) → M (x 0) (x 2) (x 3) → x 0+x 1+x 2+x 3 ≤ S) :
    Fits x S := by
  intro u hu
  have h (i j k : Fin 4) (a : i < j) (b : j < k)
      (hi : i ∈ u) (hj : j ∈ u) (hk : k ∈ u) : M (x i) (x j) (x k) :=
    hu.elim (fun g => .inl ⟨g hi hj a.le,g hj hk b.le⟩)
      (fun g => .inr ⟨g hj hk b.le,g hi hj a.le⟩)
  have a := h 1 2 3 (by decide) (by decide)
  have b := h 0 2 3 (by decide) (by decide)
  have c := h 0 1 3 (by decide) (by decide)
  have d := h 0 1 2 (by decide) (by decide)
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  rw [← univ_inter u, ← sum_ite_mem, Fin.sum_univ_four]
  split_ifs <;> grind

theorem flat (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+c+d ≤ S) : Fits ![a,b,c,d] S := by
  apply enough <;> simp [Fin.forall_fin_succ] <;> omega

def capacity (S : ℤ) := {N : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧
    ∑ i, x i = N ∧ Has x ∧ Fits x S}

theorem family (a b c d : ℤ) (ha : 0 ≤ a) (hab : a ≤ c) (hcd : c < d)
    (hdb : d < b) (hp : b+d ≤ S) (ht : a+c+d ≤ S) :
    a+b+c+d ∈ capacity S := by
  refine ⟨![a,b,c,d],?_,?_,?_,?_⟩
  · simp [Fin.forall_fin_succ]; omega
  · simp [Fin.sum_univ_four]
  · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨hab,hcd.le⟩)))
  · apply enough <;> simp [Fin.forall_fin_succ,M] <;> omega

theorem tight (hs : 0 < S) :
    IsGreatest (capacity S) ((5*S-2)/3) := by
  constructor
  · by_cases h : 7 ≤ S
    · let q := S/3
      have h1 := family (S := S) ((5*S-2)/3-S-q) (S-q-1) q (q+1)
        (by unfold q; omega) (by unfold q; omega) (by omega) (by unfold q; omega)
        (by omega) (by unfold q; omega)
      convert h1 using 1
      omega
    have sm : S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 ∨ S = 5 ∨ S = 6 := by omega
    rcases sm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨![0,0,0,1],by simp [Fin.forall_fin_succ],by simp [Fin.sum_univ_four],
        by simp [Has,M],flat _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨![0,0,0,2],by simp [Fin.forall_fin_succ],by simp [Fin.sum_univ_four],
        by simp [Has,M],flat _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    · refine ⟨![0,1,2,1],?_,?_,?_,?_⟩
      · simp [Fin.forall_fin_succ]
      · norm_num [Fin.sum_univ_four]
      · norm_num [Has,M]
      · apply enough <;> norm_num [M,Fin.forall_fin_succ]
    · refine ⟨![2,1,1,2],?_,?_,?_,?_⟩
      · simp [Fin.forall_fin_succ]
      · norm_num [Fin.sum_univ_four]
      · norm_num [Has,M]
      · apply enough <;> norm_num [M,Fin.forall_fin_succ]
    · exact family 1 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · refine ⟨![3,1,2,3],?_,?_,?_,?_⟩
      · simp [Fin.forall_fin_succ]
      · norm_num [Fin.sum_univ_four]
      · norm_num [Has,M]
      · apply enough <;> norm_num [M,Fin.forall_fin_succ]
  · rintro N ⟨x,_,rfl,ht,h⟩
    have := sharp h hs ht
    omega

def payouts (N : ℤ) := {S : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = N ∧ Fits x S}
def pred4 (N : ℤ) := 2*(N/4)+1+(if N%4 = 0 then 0 else if N%4 = 1 then 1 else 2)
def exact4 (N : ℤ) := if N ≤ 2 then N else if N = 6 then 4 else pred4 N

theorem lower4 (N : ℤ) (hn : 0 ≤ N) (h : S ∈ payouts N) : exact4 N ≤ S := by
  obtain ⟨x,_,hm,hc⟩ := h
  have ha := pair hc 0 1 (by decide)
  have hb := pair hc 2 3 (by decide)
  have hh : N ≤ 2*S := by rw [Fin.sum_univ_four] at hm; omega
  by_cases ht : Has x
  · by_cases hp : 0 < S
    · have h1 := sharp hc hp ht
      unfold exact4 pred4
      split_ifs <;> omega
    · unfold exact4; split <;> omega
  · have h1 := cut hc ht
    rw [hm] at h1
    unfold exact4 pred4
    split_ifs <;> omega

theorem fromTriple (hs : 0 < S) : S ∈ payouts ((5*S-2)/3) := by
  obtain ⟨x,hx,hm,_,hc⟩ := (tight hs).1
  exact ⟨x,hx,hm,hc⟩

theorem upper4 (N : ℤ) (hn : 0 ≤ N) : exact4 N ∈ payouts N := by
  by_cases small : N < 8
  · have h : N ≤ 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 := by omega
    rcases h with h|rfl|rfl|rfl|rfl
    · have he : exact4 N = N := by unfold exact4 pred4; split_ifs <;> omega
      rw [he]
      exact ⟨![0,0,0,N],by simp [Fin.forall_fin_succ,hn],by simp [Fin.sum_univ_four],
        flat _ _ _ _ (by decide) (by decide) (by decide) hn (by omega)⟩
    · exact fromTriple (S := 3) (by decide)
    · refine ⟨![1,0,3,1],?_,?_,?_⟩
      · simp [Fin.forall_fin_succ]
      · norm_num [Fin.sum_univ_four]
      · change Fits _ 4
        apply enough <;> norm_num [M,Fin.forall_fin_succ]
    · exact fromTriple (S := 4) (by decide)
    · exact fromTriple (S := 5) (by decide)
  let r := (N%4).toNat
  let s : ℕ := if r = 0 then 0 else if r = 1 then 1 else 2
  have hs : s ≤ 2 := by unfold s; split_ifs <;> omega
  have hr : r ≤ s*s := by unfold s r; split_ifs <;> omega
  obtain ⟨x,hx,hm,hc⟩ := Piles.attain (k := 2) (B := N/4) (by omega) hs hr
  have he : exact4 N = (↑(2:ℕ):ℤ)*(N/4)+Piles.tri 2+s := by
    rw [Piles.tri_eq]
    unfold exact4 pred4 s r
    split_ifs <;> omega
  rw [he]
  refine ⟨x,hx,?_,fun u h => hc u (h.imp (Piles.up_iff x u).mpr (Piles.down_iff x u).mpr)⟩
  rw [hm]
  unfold r; omega

theorem all4 (N : ℤ) (hn : 0 ≤ N) : IsLeast (payouts N) (exact4 N) :=
  ⟨upper4 N hn,fun _ => lower4 N hn⟩

theorem exceptions (N : ℤ) (hn : 0 ≤ N) :
    IsLeast (payouts N) (pred4 N) ↔ N ≠ 0 ∧ N ≠ 1 ∧ N ≠ 2 ∧ N ≠ 6 := by
  have h := all4 N hn
  constructor
  · intro hp
    have e := h.unique hp
    unfold exact4 pred4 at e
    split_ifs at e <;> omega
  · intro ok
    have e : exact4 N = pred4 N := by unfold exact4; split_ifs <;> omega
    rwa [e] at h

theorem threshold (B : ℤ) (hb : 0 ≤ B) :
    (∀ N : ℤ, 4*B ≤ N → IsLeast (payouts N) (pred4 N)) ↔ 2 ≤ B := by
  constructor
  · intro h
    by_contra! bad
    have := (exceptions 6 (by decide)).mp (h 6 (by omega))
    omega
  · intro h N hn
    exact (exceptions N (by omega)).mpr (by omega)

theorem has_iff (x : Fin 4 → ℤ) : Has x ↔ ∃ i j l : Fin 4, i < j ∧ j < l ∧
    (x i ≤ x j ∧ x j ≤ x l ∨ x l ≤ x j ∧ x j ≤ x i) := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨0,1,2,by decide,by decide,h⟩
    · exact ⟨0,1,3,by decide,by decide,h⟩
    · exact ⟨0,2,3,by decide,by decide,h⟩
    · exact ⟨1,2,3,by decide,by decide,h⟩
  · rintro ⟨i,j,l,h1,h2,hm⟩
    have cases : i = 0 ∧ j = 1 ∧ l = 2 ∨ i = 0 ∧ j = 1 ∧ l = 3 ∨
        i = 0 ∧ j = 2 ∧ l = 3 ∨ i = 1 ∧ j = 2 ∧ l = 3 := by omega
    rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (.inl hm))
    · exact .inr (.inr (.inr hm))
end Four

open Finset
namespace CoinStability

/-- With k² ordered nonnegative integer piles and weak monotonicity, this is
the least achievable upper bound on all monotone subsequence sums.
The last term is the ceiling of the square root of the remainder. -/
theorem integer_piles (k r : ℕ) (B : ℤ) (hk : 0 < k) (hr : r < k*k)
    (big : (2*(k:ℤ)*(k+1)+3)*(↑(k*(k-1)/2 : ℕ)+k) ≤ B) :
    IsLeast {S : ℤ | ∃ x : Fin (k*k) → ℤ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = k*k*B+r ∧ ∀ u : Finset (Fin (k*k)),
        MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      (k*B+↑(k*(k-1)/2 : ℕ)+↑(if r = 0 then 0 else Nat.sqrt (r-1)+1 : ℕ)) :=
  Piles.game k r B hk hr big

/-- Exact optimum for every total, including the four exceptional totals. -/
theorem four_piles (N : ℤ) (hn : 0 ≤ N) :
    IsLeast {S : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = N ∧ ∀ u : Finset (Fin 4),
        MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      (if N ≤ 2 then N else if N = 6 then 4 else
        2*(N/4)+1+(if N%4 = 0 then 0 else if N%4 = 1 then 1 else 2)) :=
  Four.all4 N hn

/-- The uncorrected formula holds for all totals from 4B onward exactly when B ≥ 2. -/
theorem uniform_threshold (B : ℤ) (hb : 0 ≤ B) :
    (∀ N : ℤ, 4*B ≤ N →
      IsLeast {S : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧
        (∑ i, x i) = N ∧ ∀ u : Finset (Fin 4),
          MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
        (2*(N/4)+1+(if N%4 = 0 then 0 else if N%4 = 1 then 1 else 2))) ↔ 2 ≤ B :=
  Four.threshold B hb

/-- Maximum total when some weakly monotone triple is present and all weakly
monotone subsequences have sum at most the positive integer S. -/
theorem triple_capacity (S : ℤ) (hs : 0 < S) :
    IsGreatest {N : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = N ∧
      (∃ i j l : Fin 4, i < j ∧ j < l ∧
        (x i ≤ x j ∧ x j ≤ x l ∨ x l ≤ x j ∧ x j ≤ x i)) ∧
      ∀ u : Finset (Fin 4), MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      ((5*S-2)/3) := by
  simp_rw [← Four.has_iff]
  exact Four.tight hs

end CoinStability
