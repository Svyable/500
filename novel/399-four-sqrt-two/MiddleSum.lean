module

public import MiddleArithmetic

@[expose] public section

namespace ProjectionBridge

def w (n j : Nat) : Int := ((j:Int)-4)*(fastChoose n j : Int)
def s (n j : Nat) : Int := if j < 4 then 3^(cutoff n) else 3^(cutoff n-j)
def term (n : Nat) (m : Int) (j : Nat) : Int :=
  w n j * (s n j * m^2 - 3^(cutoff n)*m)

theorem sum_le_of {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem term_sum (n : Nat) (m : Int) (xs : List Nat) :
    (xs.map (term n m)).sum =
      (xs.map (fun j => w n j*s n j)).sum * m^2 -
      3^(cutoff n)*(xs.map (w n)).sum*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold term
    ring

theorem scaled_sum (xs : List Nat) (c : Int) (g : Nat → Int) :
    (xs.map (fun j => c*g j)).sum = c*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem per_projection (n j : Nat) (m z : Int)
    (hj : j ≤ cutoff n)
    (hsmall : j < 4 → z ≤ (n.choose j : Int)*(m^2-m))
    (hlarge : 4 ≤ j → (3:Int)^j*z ≥ (n.choose j : Int)*(m^2-3^j*m)) :
    term n m j ≤ (3:Int)^(cutoff n) * (((j:Int)-4)*z) := by
  unfold term w s
  rw [fastChoose_eq]
  by_cases h : j < 4
  · rw [if_pos h]
    have hn : (j:Int)-4 ≤ 0 := by omega
    have hh := mul_le_mul_of_nonpos_left (hsmall h) hn
    have q := mul_le_mul_of_nonneg_left hh (pow_nonneg (by norm_num : (0:Int) ≤ 3) (cutoff n))
    nlinarith only [q]
  · rw [if_neg h]
    have hj4 : 4 ≤ j := by omega
    have hn : 0 ≤ (j:Int)-4 := by omega
    have hp := mul_le_mul_of_nonneg_left (hlarge hj4) (pow_nonneg (by norm_num : (0:Int)≤3) (cutoff n-j))
    have he : (3:Int)^(cutoff n-j) * 3^j = 3^(cutoff n) := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have p : (n.choose j : Int) * ((3:Int)^(cutoff n-j)*m^2 - 3^(cutoff n)*m)
        ≤ (3:Int)^(cutoff n)*z := by
      calc
        _ = (3:Int)^(cutoff n-j) * ((n.choose j : Int)*(m^2-3^j*m)) := by
          rw [← he]
          ring
        _ ≤ (3:Int)^(cutoff n-j)* (3^j*z) := hp
        _ = _ := by rw [← mul_assoc, he]
    have q := mul_le_mul_of_nonneg_left p hn
    nlinarith only [q]

/-- The integer cardinality projection counts imply the exact quadratic
tested by strict_middle. The omitted positive-tail terms can be dropped. -/
theorem projection_polynomial (n : Nat) (m : Int) (z : Nat → Int)
    (hsmall : ∀ j ≤ cutoff n, j < 4 → z j ≤ (n.choose j : Int)*(m^2-m))
    (hlarge : ∀ j ≤ cutoff n, 4 ≤ j →
      (3:Int)^j*z j ≥ (n.choose j : Int)*(m^2-3^j*m))
    (hmoment : ((List.range (cutoff n+1)).map (fun j : Nat => ((j:Int)-4)*z j)).sum ≤
      8*3^n-8*m*2^n) : Q n m ≤ 0 := by
  let xs := List.range (cutoff n+1)
  have hle := sum_le_of xs (term n m) (fun j => (3:Int)^(cutoff n)*(((j:Int)-4)*z j))
    (by
      intro j hj
      have hj' : j ≤ cutoff n := by
        have hh := List.mem_range.mp hj
        omega
      exact per_projection n j m (z j) hj' (hsmall j hj') (hlarge j hj'))
  rw [term_sum, scaled_sum] at hle
  have hscaled := mul_le_mul_of_nonneg_left hmoment (pow_nonneg (by norm_num : (0:Int)≤3) (cutoff n))
  change A n*m^2 - 3^(cutoff n)*(xs.map (w n)).sum*m ≤
    3^(cutoff n)*(xs.map (fun j : Nat => ((j:Int)-4)*z j)).sum at hle
  have hb : B n = 8*2^n*3^(cutoff n) - 3^(cutoff n)*(xs.map (w n)).sum := rfl
  unfold Q C
  rw [hb]
  nlinarith only [hle,hscaled]

theorem projection_middle (n : Nat) (m : Int) (z : Nat → Int)
    (hn : 25 ≤ n) (hn' : n ≤ 38) (hm : 0 ≤ m)
    (hcap : m*2^n ≤ 2*3^n)
    (hsmall : ∀ j ≤ cutoff n, j < 4 → z j ≤ (n.choose j : Int)*(m^2-m))
    (hlarge : ∀ j ≤ cutoff n, 4 ≤ j →
      (3:Int)^j*z j ≥ (n.choose j : Int)*(m^2-3^j*m))
    (hmoment : ((List.range (cutoff n+1)).map (fun j : Nat => ((j:Int)-4)*z j)).sum ≤
      8*3^n-8*m*2^n) : (n:Int)*4^n*m^2 < 32*9^n :=
  strict_middle n m hn hn' hm hcap (projection_polynomial n m z hsmall hlarge hmoment)

end ProjectionBridge
#print axioms ProjectionBridge.projection_polynomial
#print axioms ProjectionBridge.projection_middle
