import Mesoscopic
import Mathlib.Data.Fin.VecNotation

/-! # Six-cycle obstruction to stronger high-label pruning

An exact parametric product pattern fits six distinct high-prime pair
products in a shell of width just over twice one prime. Unlike the four
cycle, equal alternating cofactor products do not force equal opposite
triples of offsets. Primality and distinctness are conditional; no infinite
prime family is asserted. The concrete cycle is in the raw divisibility
graph, not asserted to be a cycle of selected greedy prefix owners.
-/

namespace HighBlockerCycle
namespace Six

/-- Alternating clusters of nearly proportional prime candidates. -/
def labels (b t u : ℕ) : Fin 6 → ℕ :=
  ![(b+2)*t+1, b*u+1, (b+1)*t+1, (b+2)*u+1, b*t+1, (b+1)*u+1]

/-- Opposite sets have the same three cofactors. -/
def cofactors (b : ℕ) : Fin 6 → ℕ := ![b+1,b+2,b,b+1,b+2,b]

/-- Actual translates that will become edges of the high-label graph. -/
def products (b t u : ℕ) (i : Fin 6) : ℕ :=
  cofactors b i * labels b t u i * labels b t u (i+1)

/-- The six consecutive differences, represented without truncated subtraction,
and the two comparisons locating the extreme products. -/
theorem adjacent_differences (b t u : ℕ) :
    let p := labels b t u
    let V := products b t u
    V 0 = V 5 + p 0 ∧
      V 1 = V 0 + p 1 ∧
      V 1 = V 2 + 2*p 2 ∧
      V 3 = V 2 + p 3 ∧
      V 4 = V 3 + p 4 ∧
      V 4 = V 5 + 2*p 5 ∧
      V 2 + b*t = V 5 + b*u ∧
      V 4 + (b+2)*t = V 1 + (b+2)*u := by
  dsimp
  norm_num [products,cofactors,labels]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The exact diameter of the six translates is twice the final prime
candidate, not a coarse sum of all six gaps. -/
theorem product_span (b t u : ℕ) (htu : t ≤ u) :
    (∀ i : Fin 6, products b t u 5 ≤ products b t u i ∧
      products b t u i ≤ products b t u 4) ∧
    products b t u 4 = products b t u 5 + 2*labels b t u 5 := by
  obtain ⟨e0,e1,e2,e3,e4,e5,h₂,h₄⟩ := adjacent_differences b t u
  have h2 : products b t u 5 ≤ products b t u 2 := by
    have hm := Nat.mul_le_mul_left b htu
    omega
  have h4 : products b t u 1 ≤ products b t u 4 := by
    have hm := Nat.mul_le_mul_left (b+2) htu
    omega
  refine ⟨?_,e5⟩
  intro i
  fin_cases i
  · change products b t u 5 ≤ products b t u 0 ∧ products b t u 0 ≤ products b t u 4
    omega
  · change products b t u 5 ≤ products b t u 1 ∧ products b t u 1 ≤ products b t u 4
    omega
  · change products b t u 5 ≤ products b t u 2 ∧ products b t u 2 ≤ products b t u 4
    omega
  · change products b t u 5 ≤ products b t u 3 ∧ products b t u 3 ≤ products b t u 4
    omega
  · change products b t u 5 ≤ products b t u 4 ∧ products b t u 4 ≤ products b t u 4
    omega
  · change products b t u 5 ≤ products b t u 5 ∧ products b t u 5 ≤ products b t u 4
    omega

/-- Choosing the endpoint at the maximum translate plus X realizes every
product inside [X,2X) as soon as the exact diameter is smaller than X. -/
theorem shell_realization (b t u X : ℕ) (htu : t ≤ u)
    (hwidth : 2*labels b t u 5 < X) :
    let n := products b t u 4+X
    ∀ i : Fin 6, Shell X (n-products b t u i) ∧
      n-(n-products b t u i) = products b t u i := by
  dsimp
  obtain ⟨hs,hd⟩ := product_span b t u htu
  intro i
  have hi := hs i
  change (X ≤ products b t u 4+X-products b t u i ∧
      products b t u 4+X-products b t u i < 2*X) ∧ _
  omega

/-- The same actual incidence predicate as #553 and #555. -/
def RawSixCycle (X n : ℕ) : Prop :=
  ∃ p : Fin 6 → ℕ, Function.Injective p ∧
    (∀ i, High X (p i)) ∧ ∀ i, Edge X n (p i) (p (i+1))

/-- A conditional parametric actual six-cycle. Only primality, highness and
distinctness must be checked; the translations and scale can be checked
independently. No claim that infinitely many parameters give all primes. -/
theorem parametric_six_cycle (b t u X : ℕ) (htu : t ≤ u)
    (hwidth : 2*labels b t u 5 < X)
    (hinj : Function.Injective (labels b t u))
    (hhigh : ∀ i, High X (labels b t u i)) :
    RawSixCycle X (products b t u 4+X) := by
  refine ⟨labels b t u,hinj,hhigh,?_⟩
  intro i
  have hne : i ≠ i+1 := by fin_cases i <;> decide
  let n := products b t u 4+X
  obtain ⟨ha,he⟩ := shell_realization b t u X htu hwidth i
  refine ⟨fun h => hne (hinj h),n-products b t u i,ha,?_,?_⟩
  · change labels b t u i ∣ n-(n-products b t u i)
    rw [show n-(n-products b t u i)=products b t u i from he,products]
    exact ⟨cofactors b i * labels b t u (i+1),by ring⟩
  · change labels b t u (i+1) ∣ n-(n-products b t u i)
    rw [show n-(n-products b t u i)=products b t u i from he,products]
    exact ⟨cofactors b i * labels b t u i,by ring⟩

/-- Exact alternating cancellation, even with all six translates distinct. -/
theorem alternating_equal (b t u : ℕ) :
    (cofactors b 0)*(cofactors b 2)*(cofactors b 4) =
      (cofactors b 1)*(cofactors b 3)*(cofactors b 5) ∧
    (products b t u 0)*(products b t u 2)*(products b t u 4) =
      (products b t u 1)*(products b t u 3)*(products b t u 5) := by
  norm_num [products,cofactors,labels]
  constructor <;> ring

/-- The actual graph has no four-cycle under the already certified
mesoscopic scale, using the preserved native theorem. -/
def RawFourCycle (X n : ℕ) : Prop :=
  ∃ p : Fin 4 → ℕ, Function.Injective p ∧
    (∀ i, High X (p i)) ∧ ∀ i, Edge X n (p i) (p (i+1))

theorem no_raw_four_mesoscopic {X n : ℕ} (hx : 1300 ≤ X) (hn : 2*X*X ≤ n)
    (hscale : 162*n ≤ X*X*X) : ¬RawFourCycle X n := by
  rintro ⟨p,hi,hp,he⟩
  exact no_four_cycle_mesoscopic hx hn hscale (hp 0) (hp 1) (hp 2) (hp 3)
    (fun h => (by decide : (0:Fin 4) ≠ 2) (hi h))
    (fun h => (by decide : (1:Fin 4) ≠ 3) (hi h))
    (by simpa using he 0) (by simpa using he 1)
    (by simpa using he 2) (by simpa using he 3)

set_option maxRecDepth 10000 in
/-- All six labels and actual translates are distinct. Explicit prime
checks use the native kernel arithmetic tactic. -/
theorem concrete_packet :
    Function.Injective (labels 10 570 588) ∧
    (∀ i, High 12939 (labels 10 570 588 i)) ∧
    Function.Injective (products 10 570 588) ∧
    products 10 570 588 4 + 12939 = 442570167 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [labels] at h
  · intro i
    fin_cases i <;> norm_num [labels,High]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [products,cofactors,labels] at h
  · norm_num [products,cofactors,labels]

/-- The offsets are exactly the advertised six-cycle, in cyclic label order. -/
theorem concrete_offsets (i : Fin 6) :
    442570167-products 10 570 588 i =
      (![19036,13155,25697,18640,12939,25877] : Fin 6 → ℕ) i := by
  fin_cases i <;> norm_num [products,cofactors,labels]

/-- Genuine six-cycle inside both the original square band and its
mesoscopic extension, while a four-cycle is impossible. -/
theorem concrete_six_not_four :
    1300 ≤ (12939:ℕ) ∧ 2*12939*12939 ≤ (442570167:ℕ) ∧
    442570167 ≤ 4*12939*12939 ∧ 162*442570167 ≤ 12939*12939*12939 ∧
    RawSixCycle 12939 442570167 ∧ ¬RawFourCycle 12939 442570167 := by
  obtain ⟨hi,hp,_,he⟩ := concrete_packet
  have hs := parametric_six_cycle 10 570 588 12939 (by decide) (by norm_num [labels]) hi hp
  rw [he] at hs
  exact ⟨by decide,by decide,by decide,by decide,hs,no_raw_four_mesoscopic (by decide) (by decide) (by decide)⟩

/-- Concrete falsifier to extending four-cycle exclusion to every six-cycle. -/
theorem blanket_six_exclusion_false :
    ¬(∀ X n : ℕ, 1300 ≤ X → 2*X*X ≤ n → n ≤ 4*X*X →
      ¬RawSixCycle X n) := by
  intro h
  obtain ⟨hx,hn,hu,_,hs,_⟩ := concrete_six_not_four
  exact h _ _ hx hn hu hs

end Six
end HighBlockerCycle

#print axioms HighBlockerCycle.Six.adjacent_differences
#print axioms HighBlockerCycle.Six.product_span
#print axioms HighBlockerCycle.Six.shell_realization
#print axioms HighBlockerCycle.Six.parametric_six_cycle
#print axioms HighBlockerCycle.Six.alternating_equal
#print axioms HighBlockerCycle.Six.no_raw_four_mesoscopic
#print axioms HighBlockerCycle.Six.concrete_packet
#print axioms HighBlockerCycle.Six.concrete_offsets
#print axioms HighBlockerCycle.Six.concrete_six_not_four
#print axioms HighBlockerCycle.Six.blanket_six_exclusion_false
