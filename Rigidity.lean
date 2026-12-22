import Development

open Finset
namespace Piles
variable {k : ℕ}

/-- Integer interpolation replaces the layer count. -/
theorem edge_binary {s : ℤ} (hs : 0 < s) (hsk : s < k)
    (a b : Fin k → ℤ) (y : Fin k → Fin k → ℤ)
    (ha : ∑ i, a i ≤ s) (hb : ∑ j, b j ≤ s)
    (h : ∀ i j, y i j ≤ min (a i) (b j))
    (hm : ∑ i, ∑ j, y i j = s^2) :
    (∑ i, a i = s) ∧ ∀ i, a i = 0 ∨ a i = 1 := by
  have bounds (i : Fin k) : (∑ j, y i j) ≤ k*a i ∧ (∑ j, y i j) ≤ s := by
    constructor
    · simpa using sum_le_sum (s := univ) (fun j _ => (h i j).trans (min_le_left _ _))
    · exact (sum_le_sum fun j _ => (h i j).trans (min_le_right _ _)).trans hb
  have le (i : Fin k) (_ : i ∈ univ) : ∑ j, y i j ≤ s*a i := by
    by_cases hi : a i ≤ 0
    · exact (bounds i).1.trans (mul_le_mul_of_nonpos_right hsk.le hi)
    · exact (bounds i).2.trans (by nlinarith)
  have eq : ∑ i, ∑ j, y i j = ∑ i, s*a i := by
    apply le_antisymm (sum_le_sum le)
    rw [← mul_sum, hm, sq]
    exact mul_le_mul_of_nonneg_left ha hs.le
  constructor
  · rw [← mul_sum, hm, sq] at eq
    exact (mul_left_cancel₀ hs.ne' eq).symm
  intro i
  have hi := (sum_eq_sum_iff_of_le le).mp eq i (mem_univ _)
  obtain ⟨h1,h2⟩ := bounds i
  rw [hi] at h1 h2
  by_cases hn : a i < 0
  · exact (not_lt_of_ge h1 (mul_lt_mul_of_neg_right hsk hn)).elim
  have : a i ≤ 1 := by nlinarith
  omega

theorem final_segment {s : ℕ} (hs : s ≤ k) (a : Fin k → ℤ)
    (ha : Monotone a) (mass : ∑ i, a i = s) (bit : ∀ i, a i = 0 ∨ a i = 1) :
    ∀ i, a i = if i.rev.val < s then 1 else 0 := by
  let t := fun i : Fin k => if i.rev.val < s then (1:ℤ) else 0
  have ht : ∑ i, t i = ∑ i, a i := by
    have h := charge_sum (0:ℤ) hs
    simp only [charge, zero_add, sum_add_distrib, mul_zero, tri] at h
    rw [mass]
    exact add_left_cancel h
  intro i
  change a i = t i
  by_cases hi : i.rev.val < s
  · have ti : t i = 1 := by unfold t; split <;> omega
    by_contra ne
    have hle (j : Fin k) (_ : j ∈ univ) : a j ≤ t j := by
      have := bit j
      unfold t
      split
      · omega
      · have := ha (show j ≤ i by have := Fin.val_rev i; have := Fin.val_rev j; omega)
        have := bit i
        omega
    exact ne ((sum_eq_sum_iff_of_le hle).mp ht.symm i (mem_univ _))
  · have ti : t i = 0 := by unfold t; split <;> omega
    by_contra ne
    have hle (j : Fin k) (_ : j ∈ univ) : t j ≤ a j := by
      have := bit j
      unfold t
      split
      · have := ha (show i ≤ j by have := Fin.val_rev i; have := Fin.val_rev j; omega)
        have := bit i
        omega
      · omega
    exact ne ((sum_eq_sum_iff_of_le hle).mp ht i (mem_univ _)).symm
theorem square_rigidity {s : ℕ} (hs : 0 < s) (hsk : s < k)
    {B : ℤ} (big : (2*(k:ℤ)*(k+1)+3)*(tri k+k) ≤ B)
    (x : Idx k → ℤ) (hx : ∀ i, 0 ≤ x i)
    (mass : ∑ i, x i = k*k*B+(s:ℤ)^2)
    (cap : ∀ u : Finset (Idx k), MonotoneOn x ↑u ∨ AntitoneOn x ↑u →
      ∑ i ∈ u, x i ≤ k*B+tri k+s) :
    ∃ e : Cell k ≃ Idx k, (∀ p q, up x (e p) (e q) → p.1 < q.1) ∧
      (∀ p q, down x (e p) (e q) → p.2 < q.2) ∧
      ∀ i j : Fin k, x (e (i,j)) = B+i.val-j.val+
        (if i.rev.val < s ∧ j.val < s then 1 else 0) := by
  have hk : 0 < k := by omega
  have c : Cap x (k*B+tri k+s) :=
    fun u h => cap u (h.imp (up_iff x u).mp (down_iff x u).mp)
  have ht : 0 ≤ tri k := by rw [tri_eq]; positivity
  have c' : Cap x (k*B+(tri k+k)) := fun u h => (c u h).trans (by omega)
  obtain ⟨e,u,d⟩ := ranks x (short hk (by omega) (by positivity) big x hx mass c')
  refine ⟨e,u,d,?_⟩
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
  let y := fun i j : Fin k => f i j-i.val+j.val-B
  let a := fun i => y i z
  let b := fun j => y l j
  have hz : z.val = 0 := rfl
  have hl : l.val = k-1 := rfl
  have inc (j : Fin k) : Monotone (fun i => y i j) := by
    intro i i' h
    have := rise (fun t => f t j) (fun p q g => (col j p q g).2) i i' h
    dsimp [y]; omega
  have dec (i : Fin k) : Antitone (fun j => y i j) := by
    intro j j' h
    have := rise (fun t => -f i t) (fun p q g => neg_lt_neg (row i p q g).2) j j' h
    dsimp [y]; omega
  have ha : ∑ i, a i ≤ s := by
    have h := edge c (fun i => e (i,z)) (fun i j he => congrArg Prod.fst (e.injective he))
      (.inl fun i j hij => (col z i j hij).1)
    simp only [a,y,f,hz,Nat.cast_zero,add_zero,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,tri] at h ⊢
    linarith
  have hb : ∑ j, b j ≤ s := by
    have h := edge c (fun j => e (l,j)) (fun i j he => congrArg Prod.snd (e.injective he))
      (.inr fun i j hij => (row l i j hij).1)
    have he : (l.val : ℤ) = k-1 := by omega
    have tw := twice hk
    simp only [b,y,f,he,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,tri] at h tw ⊢
    linarith
  have bound (i j : Fin k) : y i j ≤ min (a i) (b j) :=
    le_min (dec i (show z ≤ j by omega)) (inc j (show i ≤ l by omega))
  have hm : ∑ i, ∑ j, y i j = (s:ℤ)^2 := by
    rw [← e.sum_comp x, Fintype.sum_prod_type] at mass
    simp only [y,f,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum]
    linarith
  obtain ⟨ma,ba⟩ := edge_binary (by omega) (by omega) a b y ha hb bound hm
  obtain ⟨mb,bb⟩ := edge_binary (by omega) (by omega) b a (fun j i => y i j) hb ha
    (fun j i => by rw [min_comm]; exact bound i j) (by rw [sum_comm]; exact hm)
  have fa := final_segment hsk.le a (inc z) ma ba
  have fb := final_segment hsk.le (fun j => b j.rev)
    (fun i j h => dec l (by exact Fin.rev_le_rev.mpr h))
    (by simpa using (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k)) b).trans mb)
    (fun j => bb j.rev)
  have le (i j : Fin k) : y i j ≤ a i*b j := by
    have := bound i j
    rcases ba i with g|g <;> rcases bb j with h|h <;> simp [g,h] at this ⊢ <;> omega
  have eq : ∑ i, ∑ j, y i j = ∑ i, ∑ j, a i*b j := by
    simp only [hm,← mul_sum,mb,← sum_mul,ma,sq]
  intro i j
  have roweq := (sum_eq_sum_iff_of_le (fun p _ => sum_le_sum (fun q _ => le p q))).mp
    eq i (mem_univ _)
  have cellEq := (sum_eq_sum_iff_of_le (fun q _ => le i q)).mp roweq j (mem_univ _)
  have fj := fb j.rev
  simp only [Fin.rev_rev] at fj
  rw [fa i,fj] at cellEq
  unfold y f at cellEq
  by_cases hi : i.rev.val < s <;> by_cases hj : j.val < s <;>
    simp only [hi,hj,↓reduceIte,true_and,false_and] at cellEq ⊢ <;> omega
end Piles

#print axioms Piles.square_rigidity
