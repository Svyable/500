import Init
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

theorem remainder (k Q t r : Int) (hk : 0 < k) (ht : 0 ≤ t) (hu : t < k)
    (a b : List Int) (ha : ∀ x ∈ a, 0 ≤ x ∧ x ≤ k) (hb : ∀ x ∈ b, 0 ≤ x ∧ x ≤ k)
    (ca : a.sum ≤ Q*k+t) (cb : b.sum ≤ Q*k+t)
    (cover : 2*(Q*k*k+r) ≤ squares a + squares b) : r ≤ t*t := by
  have := cap k Q t hk ht hu a ha ca
  have := cap k Q t hk ht hu b hb cb
  omega
#print axioms remainder
end CoinSquare
