import Init
namespace CoinSquare
theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

-- d_i = k * side_i - D. The energy E is the sum of the d_i squared.
-- A compressed container of side t has candidate sides t + d_i.
-- At the least feasible t, a shorter chain or a negative side blocks t-1.
theorem compression (k δ E t : Int) (hk : 2 ≤ k) (hd : 0 ≤ δ) (ht : 0 ≤ t)
    (area : E ≤ 2*k*δ*t) (block : t*t ≤ (k-1)*E) :
    E ≤ 4*k^2*(k-1)*δ^2 := by
  have hp : 0 ≤ 2*k*δ := Int.mul_nonneg (by omega) hd
  have h : t ≤ (k-1)*(2*k*δ) := by
    have ha := Int.mul_le_mul_of_nonneg_left area (show 0 ≤ k-1 by omega)
    apply Classical.byContradiction; intro hn; have h : (k-1)*(2*k*δ) < t := by omega
    have h0 := Int.mul_nonneg (show 0 ≤ k-1 by omega) hp
    have hh := Int.mul_lt_mul_of_pos_right h (show 0 < t by omega)
    grind
  have := Int.mul_le_mul_of_nonneg_left h hp
  grind

def energy (l : List Int) := (l.map fun x => x*x).sum

theorem tangent (l : List Int) (a b : Int) :
    0 ≤ a*a*energy l - 2*a*b*l.sum + (l.length : Int)*b*b := by
  induction l with
  | nil => simp [energy]
  | cons x l ih =>
    have h : 0 ≤ (a*x-b)*(a*x-b) := sq _
    have he : energy (x::l) = x*x + energy l := by simp [energy]
    rw [he, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind

theorem chain (l : List Int) (m E t : Int)
    (hm : (l.length : Int) ≤ m) (he : energy l ≤ E)
    (ht : 0 < t) (hs : t ≤ l.sum) : t*t ≤ m*E := by
  have h := tangent l m l.sum
  have hm' : 0 < m := by
    cases l with
    | nil => simp at hs; omega
    | cons x xs => simp at hm; omega
  have h1 := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ l.sum*l.sum from sq _)
  have h2 := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ m*m from sq _)
  have h3 := Int.mul_self_le_mul_self (by omega : 0 ≤ t) hs
  apply Classical.byContradiction; intro hn; have h4 : m*E < t*t := by omega
  have hh := Int.mul_le_mul_of_nonneg_left h3 (show 0 ≤ m by omega)
  have := Int.mul_lt_mul_of_pos_left h4 hm'
  grind

-- The area inequality is needed only on the interval of feasible compressions.
theorem stability (k δ E : Int) (D : Nat) (hk : 2 ≤ k) (hd : 0 ≤ δ) (hnn : 0 ≤ E)
    (area : ∀ t : Nat, t ≤ D →
      (∀ l : List Int, (l.length : Int) ≤ k-1 → energy l ≤ E → l.sum ≤ t) →
      E ≤ 2*k*δ*t) (original : E ≤ 2*k*δ*D) :
    E ≤ 4*k^2*(k-1)*δ^2 := by
  induction D with
  | zero =>
    apply compression k δ E 0 hk hd (by omega) original
    exact Int.mul_nonneg (by omega) hnn
  | succ D ih =>
    by_cases h : ∀ l : List Int, (l.length : Int) ≤ k-1 → energy l ≤ E → l.sum ≤ D
    · exact ih (fun t ht => area t (by omega)) (area D (by omega) h)
    · apply Classical.byContradiction
      intro bad
      apply h
      intro l hm he
      apply Classical.byContradiction
      intro hs
      exact bad (compression k δ E (D+1) hk hd (by omega) (by simpa using original)
        (chain l (k-1) E (D+1) hm he (by omega) (by omega)))

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

-- Rows are indexed by increasing rank. Each column strictly increases.
theorem grid (k : Nat) (B S : Int) (r : Nat → Int) (hk : 0 < k)
    (mass : total r k = k*k*B)
    (rows : ∀ i, i < k → r i + (k : Int)*↑(k-1-i : Nat) ≤ S) :
    2*k*B + (k : Int)*(k-1) ≤ 2*S := by
  have aux : ∀ n : Nat, n ≤ k →
      2*total r n + (k : Int)*n*(n-1) ≤ 2*n*(S-(k : Int)*(k-n : Nat)) := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      intro hn
      have ha := ih (by omega)
      have hb := rows n hn
      have hc : (↑(k-n : Nat) : Int) = k - (n : Int) := by omega
      have hd : (↑(k-1-n : Nat) : Int) = k - (n : Int) - 1 := by omega
      have he : (↑(k-(n+1) : Nat) : Int) = k - (n : Int) - 1 := by omega
      rw [hc] at ha
      rw [hd] at hb
      rw [total, he, Int.natCast_add, Int.natCast_one]
      grind
  have h := aux k (by omega)
  rw [mass, Nat.sub_self] at h
  apply Classical.byContradiction
  intro hn
  have := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge hn) (show (0 : Int) < k by omega)
  grind

def Safe (k E : Int) (t : Nat) : Prop :=
  ∀ l : List Int, (l.length : Int) ≤ k-1 → energy l ≤ E → l.sum ≤ t

theorem packing (k δ E : Int) (D : Nat) (hk : 2 ≤ k) (hd : 0 ≤ δ) (hn : 0 ≤ E)
    (orig : E ≤ 2*k*δ*D)
    (cases' : (∃ l : List Int, (l.length : Int) ≤ k+1 ∧ energy l ≤ E ∧ (D : Int) ≤ l.sum) ∨
      (∀ t : Nat, t ≤ D → Safe k E t → E ≤ 2*k*δ*t)) :
    E ≤ 4*k^2*(k+1)*δ^2 := by
  rcases cases' with ⟨l, hm, he, hs⟩ | ha
  · by_cases h : (D : Int) = 0
    · rw [h] at orig
      have := Int.mul_nonneg (sq (2*k*δ)) (show 0 ≤ k+1 by omega)
      grind
    have hb := chain l (k+1) E D hm he (by omega) hs
    have hp := Int.mul_nonneg (show 0 ≤ 2*k by omega) hd
    have hD : (D : Int) ≤ (k+1)*(2*k*δ) := by
      have := Int.mul_le_mul_of_nonneg_left orig (show 0 ≤ k+1 by omega)
      apply Classical.byContradiction
      intro bad
      have h' := Int.mul_lt_mul_of_pos_right (Int.lt_of_not_ge bad) (show (0 : Int) < D by omega)
      grind
    have := Int.mul_le_mul_of_nonneg_left hD hp
    grind
  · have := stability k δ E D hk hd hn ha orig
    have h := sq (k*δ)
    grind

-- Either a full rank grid, or the B-x deficits on a long subsequence.
theorem coins (k : Nat) (B S C : Int) (hk : 0 < k)
    (hc : 2*C = (k : Int)*(k-1)) (hp : 0 ≤ C)
    (large : (2*(k : Int)*(k+1)+3)*C ≤ B)
    (cases' : (∃ r : Nat → Int, total r k = k*k*B ∧
        ∀ i, i < k → r i + (k : Int)*↑(k-1-i : Nat) ≤ S) ∨
      (∃ l : List Int, (l.length : Int) ≤ (k : Int)+1 ∧
        energy l ≤ S*S - ((k : Int)*B)*((k : Int)*B) ∧
        ((k : Int)+1)*B - S ≤ l.sum)) (hs : 0 ≤ S) :
    k*B+C ≤ S := by
  rcases cases' with ⟨r, mass, rows⟩ | ⟨l, hm, he, hl⟩
  · have := grid k B S r hk mass rows
    grind
  apply Classical.byContradiction
  intro bad
  have h1 := Int.mul_nonneg (show (0 : Int) ≤ k by omega) hp
  have h2 := Int.mul_nonneg (show (0 : Int) ≤ k by omega) h1
  have h3 : (k : Int)*C ≤ B ∧ C ≤ B := by grind
  have h4 := Int.mul_self_le_mul_self hs (show S ≤ (k : Int)*B+C by omega)
  have h5 := chain l ((k : Int)+1) (S*S - ((k : Int)*B)*((k : Int)*B))
    (B-C+1) hm he (by omega) (by grind)
  have h6 := Int.mul_le_mul_of_nonneg_left h4 (show (0 : Int) ≤ k+1 by omega)
  have h7 := Int.mul_le_mul_of_nonneg_right large (show 0 ≤ B by omega)
  have h8 := Int.mul_le_mul_of_nonneg_right h3.1 hp
  grind

#print axioms packing
#print axioms stability
#print axioms coins
end CoinSquare
