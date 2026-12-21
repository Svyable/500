import Init

/-! Six-point integer tiles in CRT coordinates. See Universal.md. -/
namespace Six
abbrev Grid := Int → Int → Fin 2 → Fin 3 → Int
def mass (f : Fin 3 → Int) := f 0 + f 1 + f 2
def E (C : Grid) (a x y : Int) (i : Fin 2) (j : Fin 3) :=
  C x y i j + C (x+a) y (1-i) j
def Exact (C : Grid) (a : Int) := ∀ x y i j,
  mass (E C a x y i) - E C a x y i j + E C a x (y+1) i j = 1
def PerX (C : Grid) (s : Int) := ∀ x y i j, C (x+s) y i j = C x y i j
def PerY (C : Grid) (s : Int) := ∀ x y i j, C x (y+s) i j = C x y i j
def Generates (m : Int) (S : Int → Prop) := ∀ f : Int → Int,
  (∀ x, f (x+m) = f x) → (∀ a, S a → ∀ x, f (x+a) = f x) → ∀ x, f x = f 0

variable {C : Grid} {a : Int}

theorem unitMass (pos : ∀ x y i j, 0 ≤ C x y i j) (t : Exact C a)
    (x y : Int) (i : Fin 2) : mass (E C a x y i) = 1 := by
  have bounds (z : Int) : 0 ≤ mass (E C a x z i) ∧ mass (E C a x z i) ≤ 1 := by
    have nn (w : Int) (j : Fin 3) : 0 ≤ E C a x w i j :=
      Int.add_nonneg (pos ..) (pos ..)
    have h := t x z i 0
    have k := t x z i 1
    have l := t x z i 2
    have := nn z 0
    have b := nn z 1
    have c := nn z 2
    have d := nn (z+1) 0
    have e := nn (z+1) 1
    have f := nn (z+1) 2
    unfold mass at *
    omega
  have h := t x y i 0
  have k := t x y i 1
  have l := t x y i 2
  have b := bounds (y+1)
  have c := bounds y
  unfold mass at *
  omega

theorem oddStep {n : Nat} {f : Int → Int} (per : ∀ x, f (x+(2*(n:Int)+1)) = f x)
    (dbl : ∀ x, f (x+a+a) = f x) (x : Int) : f (x+a) = f x := by
  have step (u : Int) (k : Nat) : f (u + (2*(k:Int))*a) = f u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.add_mul, Int.mul_one,
        show u + (2*(k:Int)*a + 2*a) = u + 2*(k:Int)*a + a + a by omega, dbl, ih]
  let m := 2*(n:Int)+1
  have walk (u : Int) (k : Nat) : f (u + m*k) = f u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, per, ih]
  have w : f (x + m*a) = f x := by
    by_cases h : 0 ≤ a
    · simpa [Int.toNat_of_nonneg h] using walk x a.toNat
    have z := walk (x+m*a) (-a).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -a), Int.mul_neg, Int.add_neg_cancel_right] at z
    exact z.symm
  unfold m at w
  rw [Int.add_mul, Int.one_mul, show x + (2*(n:Int)*a+a) = x+a+2*(n:Int)*a by omega,
    step] at w
  exact w

def row (C : Grid) (x y : Int) (i : Fin 2) := mass (C x y i)
theorem rows {n : Nat} (per : PerX C (2*(n:Int)+1))
    (pos : ∀ x y i j, 0 ≤ C x y i j) (t : Exact C a)
    (x y : Int) (i : Fin 2) : row C (x+a) y i = row C x y i := by
  have eq (u : Int) (b : Fin 2) : row C u y b + row C (u+a) y (1-b) = 1 := by
    have h := unitMass pos t u y b
    unfold row mass E at *
    omega
  refine oddStep (n:=n) (f:=fun u => row C u y i) (a:=a) ?_ ?_ x
  · intro u
    simp only [row,mass,per u y i]
  · intro u
    have h := eq u i
    have k := eq (u+a) (1-i)
    rw [show (1:Fin 2)-(1-i)=i by exact (by decide : ∀ b : Fin 2, 1-(1-b)=b) i] at k
    omega

theorem constant {f : Int → Int} (h : ∀ y, f (y+1) = f y) (y : Int) : f y = f 0 := by
  have walk (z : Int) (k : Nat) : f (z+k) = f z := by
    induction k with
    | zero => simp
    | succ k ih => rw [Int.natCast_succ, ← Int.add_assoc, h, ih]
  by_cases e : 0 ≤ y
  · simpa [Int.toNat_of_nonneg e] using walk 0 y.toNat
  have g := walk y (-y).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -y), Int.add_right_neg] at g
  exact g.symm

/-- If the horizontal shifts generate, every common cover repeats along an axis. -/
theorem obstruction {n : Nat} {S : Int → Prop}
    (per : PerX C (2*(n:Int)+1)) (pos : ∀ x y i j, 0 ≤ C x y i j)
    (ne : ∃ a, S a) (gen : Generates (2*(n:Int)+1) S)
    (tiles : ∀ a, S a → Exact C a) : PerY C 1 ∨ PerX C 1 := by
  obtain ⟨b,hb⟩ := ne
  have flat (x y : Int) (i : Fin 2) : row C x y i = row C 0 y i := by
    refine gen (fun u => row C u y i) ?_ ?_ x
    · intro u
      simp only [row,mass,per u y i]
    · intro a ha u
      exact rows per pos (tiles a ha) u y i
  have total (y : Int) (i : Fin 2) : row C 0 y i + row C 0 y (1-i) = 1 := by
    rw [← flat (0+b) y (1-i)]
    have h := unitMass pos (tiles b hb) 0 y i
    unfold row mass E at *
    omega
  have zero (y : Int) (i : Fin 2) (e : row C 0 y i = 0) (x : Int) (j : Fin 3) :
      C x y i j = 0 := by
    have h := (flat x y i).trans e
    unfold row mass at h
    have h0 := pos x y i 0
    have h1 := pos x y i 1
    have h2 := pos x y i 2
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;> omega
  have fixed (a : Int) (ha : S a) (x y z : Int) (i j) :
      E C a x y i j = E C a x z i j := by
    have h (u : Int) : E C a x (u+1) i j = E C a x u i j := by
      have k := tiles a ha x u i j
      rw [unitMass pos (tiles a ha)] at k
      omega
    exact (constant (f:=fun w => E C a x w i j) h y).trans
      (constant (f:=fun w => E C a x w i j) h z).symm
  have alt (y : Int) (i : Fin 2) : row C 0 y i = 0 ∨ row C 0 y (1-i) = 0 := by
    have nn (k : Fin 2) : 0 ≤ row C 0 y k :=
      Int.add_nonneg (Int.add_nonneg (pos ..) (pos ..)) (pos ..)
    have h := total y i
    have l := nn i
    have r := nn (1-i)
    omega
  by_cases same : ∀ y z i, row C 0 y i = row C 0 z i
  · left
    intro x y i j
    rcases alt y i with e|e
    · rw [zero y i e, zero (y+1) i ((same _ _ _).trans e)]
    have h := fixed b hb x (y+1) y i j
    unfold E at h
    rw [zero y _ e, zero (y+1) _ ((same _ _ _).trans e)] at h
    omega
  right
  intro x y i j
  rcases alt y i with e|e
  · rw [zero y i e, zero y i e]
  have ex : ∃ z, row C 0 z i = 0 := by
    apply Classical.byContradiction
    intro bad
    apply same
    intro u v k
    have aux (w : Int) := (alt w i).resolve_left (fun h => bad ⟨w,h⟩)
    have g := aux u
    have h := aux v
    have l := total u i
    have r := total v i
    rcases (show k = i ∨ k = 1-i from (by decide : ∀ b c : Fin 2, b = c ∨ b = 1-c) k i) with rfl|rfl <;> omega
  obtain ⟨z,hz⟩ := ex
  have rigid (u : Int) : C u y i j = C 0 y i j := by
    refine gen (fun w => C w y i j) (fun w => per w y i j) ?_ u
    intro a ha w
    refine oddStep (f:=fun t => C t y i j) (n:=n) (a:=a) (fun t => per t y i j) ?_ w
    intro t
    have h := fixed a ha t y z i j
    have k := fixed a ha (t+a) z y (1-i) j
    unfold E at h k
    rw [show (1:Fin 2)-(1-i)=i by exact (by decide : ∀ d : Fin 2, 1-(1-d)=d) i] at k
    rw [zero y _ e, zero z _ hz] at h k
    omega
  exact (rigid _).trans (rigid _).symm

#print axioms obstruction
end Six
