import Family

/-! A fractional obstruction to any larger integral gap. A nonempty list of
labels represents a common denominator distribution, allowing repetitions. -/
namespace Warning.Moments
open Warning.Seven Warning.Third

variable {P Q : Type} {n : Nat}

def tot (l : List P) (f : P → Int) := (l.map f).sum

private theorem add (l : List P) (f g : P → Int) :
    tot l (fun p => f p + g p) = tot l f + tot l g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    unfold tot at *
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem scale (l : List P) (c : Int) (f : P → Int) :
    tot l (fun p => c * f p) = c * tot l f := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    unfold tot at *
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem constant (l : List P) (c : Int) :
    tot l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    unfold tot at *
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Int.natCast_add,Int.natCast_one]
    grind

private theorem mono (l : List P) (f g : P → Int) (h : ∀ p, f p ≤ g p) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    unfold tot at *
    simp only [List.map_cons,List.sum_cons]
    exact Int.add_le_add (h a) ih

private theorem swap (l : List P) (r : List Q) (f : P → Q → Int) :
    tot l (fun p => tot r (f p)) = tot r (fun q => tot l (fun p => f p q)) := by
  induction l with
  | nil =>
    have zero (f : P → Int) : tot [] f = 0 := rfl
    simp only [zero,constant,Int.mul_zero]
  | cons a l ih =>
    have step (g : P → Int) : tot (a::l) g = g a + tot l g := by simp [tot]
    simp only [step,add,ih]

def eqv (a b : Mode) : Int := if a = b then 1 else 0

private theorem parts (a b : Mode) : eqv a b =
    eqv a 0 * eqv b 0 + eqv a 1 * eqv b 1 + eqv a 2 * eqv b 2 + eqv a 3 * eqv b 3 := by
  revert a b
  decide +kernel

private theorem unitMass (a : Mode) :
    eqv a 0 + eqv a 1 + eqv a 2 + eqv a 3 = 1 := by
  revert a
  decide +kernel

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    rw [show x*x = (-x)*(-x) by grind]
    exact Int.mul_nonneg hn hn

private theorem atom (a b c d m : Int) (h : a+b+c+d=m) :
    16*m*a ≤ 16*(a*a+b*b+c*c+d*d)+3*m*m := by
  have h1 := square (8*a-5*m)
  have h2 := square (8*b-m)
  have h3 := square (8*c-m)
  have h4 := square (8*d-m)
  have e : (8*a-5*m)*(8*a-5*m)+(8*b-m)*(8*b-m)+(8*c-m)*(8*c-m)+(8*d-m)*(8*d-m)
      = 4*(16*(a*a+b*b+c*c+d*d)+3*m*m-16*m*a) := by
    subst m
    grind
  omega

private theorem four (f : Mode → Int) (m : Int) (h : f 0+f 1+f 2+f 3=m) (a : Mode) :
    16*m*f a ≤ 16*(f 0*f 0+f 1*f 1+f 2*f 2+f 3*f 3)+3*m*m := by
  have h0 := atom (f 0) (f 1) (f 2) (f 3) m h
  have h1 := atom (f 1) (f 0) (f 2) (f 3) m (by omega)
  have h2 := atom (f 2) (f 1) (f 0) (f 3) m (by omega)
  have h3 := atom (f 3) (f 1) (f 2) (f 0) m (by omega)
  have u : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide +kernel
  rcases u with rfl|rfl|rfl|rfl <;> omega

private theorem column (l : List P) (v : P → Mode) (a : Mode) :
    16*(l.length : Int)*tot l (fun p => eqv (v p) a) ≤
    16*tot l (fun p => tot l (fun q => eqv (v p) (v q))) + 3*(l.length : Int)*l.length := by
  let f := fun i => tot l (fun p => eqv (v p) i)
  have mass := constant l 1
  have m : f 0+f 1+f 2+f 3 = (l.length : Int) := by
    unfold f
    rw [← add,← add,← add]
    simp only [unitMass,mass,Int.mul_one]
  have diag (i : Mode) :
      tot l (fun p => eqv (v p) i * f i) = f i * f i := by
    rw [show (fun p => eqv (v p) i * f i) = (fun p => f i * eqv (v p) i)
        from funext fun _ => Int.mul_comm _ _,scale]
  have e (p : P) : tot l (fun q => eqv (v p) (v q)) =
      eqv (v p) 0*f 0 + eqv (v p) 1*f 1 + eqv (v p) 2*f 2 + eqv (v p) 3*f 3 := by
    have hx : (fun q => eqv (v p) (v q)) = (fun q =>
        eqv (v p) 0 * eqv (v q) 0 + eqv (v p) 1 * eqv (v q) 1 +
        eqv (v p) 2 * eqv (v q) 2 + eqv (v p) 3 * eqv (v q) 3) :=
      funext fun q => parts (v p) (v q)
    rw [hx]
    simp only [add,scale,f]
  simp only [e,add,diag]
  exact four f l.length m a

abbrev Matrix (P : Type) (n : Nat) := P → Fin n → Mode

def utility (x y : Fin n → Mode) : Int :=
  tot (List.finRange n) (fun i => eqv (x i) (y i))

theorem utility_eq (x y : Fin n → Mode) :
    utility x y = (agreements x y : Int) := by
  have aux (l : List (Fin n)) :
      tot l (fun i => eqv (x i) (y i)) =
        (l.countP (fun i => decide (x i = y i)) : Int) := by
    induction l with
    | nil => simp [tot]
    | cons i t ih =>
      unfold tot at *
      simp only [List.map_cons,List.sum_cons,ih,List.countP_cons]
      by_cases h : x i = y i <;> simp [eqv,h] <;> omega
  exact aux _

private theorem aggregate (l : List P) (A : Matrix P n) (x : Fin n → Mode) :
    16*(l.length : Int)*tot l (fun p => utility (A p) x) ≤
    16*tot l (fun p => tot l (fun q => utility (A p) (A q))) + (n : Int)*(3*(l.length : Int)*l.length) := by
  let row := fun i => tot l (fun p => eqv (A p i) (x i))
  let pair := fun i => tot l (fun p => tot l (fun q => eqv (A p i) (A q i)))
  let sites := List.finRange n
  have h := mono sites (fun i => 16*(l.length : Int)*row i)
    (fun i => 16*pair i + 3*(l.length : Int)*l.length) (fun i => column l (fun p => A p i) (x i))
  have first : tot sites row = tot l (fun p => utility (A p) x) :=
    swap sites l (fun i p => eqv (A p i) (x i))
  have second : tot sites pair = tot l (fun p => tot l (fun q => utility (A p) (A q))) := by
    unfold pair
    rw [swap sites l (fun i p => tot l (fun q => eqv (A p i) (A q i)))]
    apply congrArg (tot l)
    funext p
    exact swap sites l (fun i q => eqv (A p i) (A q i))
  rw [scale,first,add,scale,second,constant,show sites.length = n from List.length_finRange] at h
  exact h

/-- Any nonempty multiset of labels is a rational mixture. If menu A
can force a matches, one of the attacks taken from B's own plans scores
at least a−3n/16 on average against that mixture. -/
theorem mixture (A B : Matrix P n) (a : Nat) (l : List P) (hl : 0 < l.length)
    (same : ∀ p q, agreements (A p) (A q) = agreements (B p) (B q))
    (force : ∃ x, ∀ p, a ≤ agreements x (A p)) :
    ∃ p, (16*(a : Int)-3*n)*l.length ≤ 16*tot l (fun q => utility (B p) (B q)) := by
  obtain ⟨x,hx⟩ := force
  have ha := mono l (fun _ => (a : Int)) (fun p => utility (A p) x) (by
    intro p
    have symm : utility (A p) x = utility x (A p) := by
      unfold utility
      apply congrArg (tot _)
      funext i
      simp [eqv,eq_comm]
    rw [symm,utility_eq]
    exact Int.ofNat_le.mpr (hx p))
  rw [constant] at ha
  have e (p q : P) : utility (A p) (A q) = utility (B p) (B q) := by
    rw [utility_eq,utility_eq,same]
  have h := aggregate l A x
  simp only [e] at h
  have pos : (0 : Int) < l.length := by omega
  have low := Int.mul_le_mul_of_nonneg_left ha (by omega : (0 : Int) ≤ 16*l.length)
  apply Classical.byContradiction
  intro no
  have ub := mono l (fun p => 16*tot l (fun q => utility (B p) (B q)))
    (fun _ => (16*(a : Int)-3*n)*l.length - 1) (by
      intro p
      have hn : ¬ (16*(a : Int)-3*n)*l.length ≤ 16*tot l (fun q => utility (B p) (B q)) :=
        fun he => no ⟨p,he⟩
      omega)
  rw [scale,constant] at ub
  have iden : (l.length : Int)*((16*(a : Int)-3*n)*l.length - 1) +
      (n : Int)*(3*(l.length : Int)*l.length) + l.length =
      16*(l.length : Int)*((l.length : Int)*a) := by grind
  omega
end Warning.Moments
