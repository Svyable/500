module

public import Init

@[expose] public section

/-! Exact discrepancy for words made from independently stretched Däubel blocks.
Units are sixteenths. A cut at either end is included. -/
namespace RingParity
/-- The two nonnegative split magnitudes, in units of 1/16. -/
abbrev Demand := Int × Int
/-- An ordered list of split demands. -/
abbrev Word := List Demand
/-- Independent numbers of extra pairs in the three full demands. -/
abbrev Shape := Nat × Nat × Nat

/-- Alternate the split with its reverse, ending with the original. -/
def run (u v : Int) : Nat → Word
  | 0 => [(u,v)]
  | k+1 => (u,v) :: (v,u) :: run u v k

/-- One stretched six-demand block. -/
def block (p : Shape) : Word :=
  [(4,4)] ++ run 5 11 p.1 ++ [(12,2)] ++ run 8 8 p.2.1 ++ [(2,12)] ++ run 11 5 p.2.2

/-- Concatenate independently chosen blocks. -/
def word (ps : List Shape) : Word := (ps.map block).flatten

/-- Choose minus the first or plus the second part at each position. -/
def Legal : Word → List Int → Prop
  | [], [] => True
  | (u,v)::ds, z::zs => (z = -u ∨ z = v) ∧ Legal ds zs
  | _, _ => False

/-- One choice meets the bound on the absolute cut difference at every cut. -/
def Feasible (ds : Word) (b : Int) : Prop :=
  ∃ zs, Legal ds zs ∧ ∀ k : Nat, -b ≤ (zs.take k).sum - (zs.drop k).sum ∧
    (zs.take k).sum - (zs.drop k).sum ≤ b

/-- The least feasible integer bound. -/
def Optimum (ds : Word) (b : Int) : Prop :=
  Feasible ds b ∧ ∀ c, Feasible ds c → b ≤ c

-- Target: for ps ≠ [], Optimum (word ps) (if ps.length % 2 = 0 then 18 else 14).

def Fits (b : Int) : Word → Int → Int → Prop
  | [], x, y => -b ≤ x ∧ x ≤ b ∧ x = y
  | (u,v)::ds, x, y => -b ≤ x ∧ x ≤ b ∧
    (Fits b ds (x-2*u) y ∨ Fits b ds (x+2*v) y)

theorem cuts (b : Int) (ds : Word) (x y : Int) :
    Fits b ds x y ↔ ∃ zs, Legal ds zs ∧ x + 2*zs.sum = y ∧
      ∀ k : Nat, -b ≤ x + 2*(zs.take k).sum ∧ x + 2*(zs.take k).sum ≤ b := by
  induction ds generalizing x with
  | nil =>
    constructor
    · rintro ⟨h,l,rfl⟩
      exact ⟨[], trivial, by simp, fun k => by simp; omega⟩
    · rintro ⟨_|⟨z,zs⟩,hz,e,h⟩
      · specialize h 0
        simp [Fits] at *
        omega
      · cases hz
  | cons d ds ih =>
    obtain ⟨u,v⟩ := d
    constructor
    · rintro ⟨l,h,r⟩
      have aux : ∃ z, (z = -u ∨ z = v) ∧ Fits b ds (x+2*z) y := by
        cases r with
        | inl a => exact ⟨-u, .inl rfl, by rwa [show x+2*(-u) = x-2*u by omega]⟩
        | inr a => exact ⟨v, .inr rfl, a⟩
      obtain ⟨z,hz,f⟩ := aux
      obtain ⟨zs,leg,e,a⟩ := (ih _).mp f
      refine ⟨z::zs, ⟨hz,leg⟩, by rw [List.sum_cons]; omega, ?_⟩
      rintro (_|k)
      · simp; omega
      · specialize a k
        rw [List.take_succ_cons, List.sum_cons]
        omega
    · rintro ⟨_|⟨z,zs⟩,hz,e,h⟩
      · cases hz
      · obtain ⟨ch,leg⟩ := hz
        have a := h 0
        simp at a
        have f : Fits b ds (x+2*z) y := by
          apply (ih _).mpr
          refine ⟨zs,leg,by rw [List.sum_cons] at e; omega, fun k => ?_⟩
          specialize h (k+1)
          rw [List.take_succ_cons, List.sum_cons] at h
          omega
        refine ⟨a.1,a.2,?_⟩
        rcases ch with rfl | rfl
        · left; rwa [show x-2*u = x+2*(-u) by omega]
        · exact .inr f

theorem endpoints (ds : Word) (b : Int) : Feasible ds b ↔ ∃ x, Fits b ds x (-x) := by
  have splitSum (zs : List Int) (k : Nat) :
      (zs.take k).sum + (zs.drop k).sum = zs.sum := by
    rw [← List.sum_append, List.take_append_drop]
  constructor
  · rintro ⟨zs,h,a⟩
    refine ⟨-zs.sum, (cuts ..).mpr ⟨zs,h,by omega,fun k => ?_⟩⟩
    specialize a k
    have := splitSum zs k
    omega
  · rintro ⟨x,h⟩
    obtain ⟨zs,l,e,a⟩ := (cuts ..).mp h
    refine ⟨zs,l,fun k => ?_⟩
    specialize a k
    have := splitSum zs k
    omega

theorem bounds {b x y : Int} {ds : Word} (h : Fits b ds x y) :
    -b ≤ x ∧ x ≤ b ∧ -b ≤ y ∧ y ≤ b := by
  induction ds generalizing x with
  | nil => simp [Fits] at h; omega
  | cons d ds ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨l,r,t⟩ := h
    exact ⟨l,r,t.elim (fun f => (ih f).2.2) (fun f => (ih f).2.2)⟩

theorem join (b : Int) (ds es : Word) (x y : Int) :
    Fits b (ds ++ es) x y ↔ ∃ z, Fits b ds x z ∧ Fits b es z y := by
  induction ds generalizing x with
  | nil =>
    simp only [List.nil_append, Fits]
    constructor
    · intro f; exact ⟨x, ⟨(bounds f).1,(bounds f).2.1,rfl⟩,f⟩
    · rintro ⟨_,⟨_,_,rfl⟩,f⟩; exact f
  | cons d ds ih =>
    obtain ⟨u,v⟩ := d
    simp only [List.cons_append, Fits, ih]
    constructor
    · rintro ⟨l,r,(⟨z,f,g⟩|⟨z,f,g⟩)⟩
      · exact ⟨z,⟨l,r,.inl f⟩,g⟩
      · exact ⟨z,⟨l,r,.inr f⟩,g⟩
    · rintro ⟨z,⟨l,r,f|f⟩,g⟩
      · exact ⟨l,r,.inl ⟨z,f,g⟩⟩
      · exact ⟨l,r,.inr ⟨z,f,g⟩⟩

/-- At these widths an alternating run cannot introduce a third endpoint. -/
theorem collapse (b u v : Int) (w : b ≤ 18) (d : u+v=16) (l : 5 ≤ u) (r : 5 ≤ v)
    (k : Nat) (x y : Int) : Fits b (run u v k) x y ↔ Fits b [(u,v)] x y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [run, Fits, ih]
    omega

def base : Word := [(4,4),(5,11),(12,2),(8,8),(2,12),(11,5)]

theorem reduceBlock (p : Shape) (b x y : Int) (w : b ≤ 18) :
    Fits b (block p) x y ↔ Fits b base x y := by
  change _ ↔ Fits b ([(4,4)] ++ [(5,11)] ++ [(12,2)] ++ [(8,8)] ++ [(2,12)] ++ [(11,5)]) x y
  simp only [block, join, collapse b 5 11 w (by decide) (by decide) (by decide),
    collapse b 8 8 w (by decide) (by decide) (by decide),
    collapse b 11 5 w (by decide) (by decide) (by decide)]

def level (x : Int) : Nat :=
  if x.natAbs = 4 then 4 else if x.natAbs = 8 then 3 else
  if x.natAbs = 0 ∨ x.natAbs = 16 then 2 else
  if x.natAbs = 2 ∨ x.natAbs = 6 then 1 else 0

def allEnds (b : Int) (q : Int → Bool) : Word → Int → Bool
  | [], x => if -b ≤ x ∧ x ≤ b then q x else true
  | (u,v)::ds, x => if -b ≤ x ∧ x ≤ b then
      allEnds b q ds (x-2*u) && allEnds b q ds (x+2*v) else true

theorem sound {b x y : Int} {ds : Word} {q : Int → Bool}
    (h : Fits b ds x y) (a : allEnds b q ds x = true) : q y = true := by
  induction ds generalizing x with
  | nil =>
    obtain ⟨l,r,rfl⟩ := h
    simpa [allEnds,l,r] using a
  | cons d ds ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨l,r,f|f⟩ := h <;> simp [allEnds,l,r] at a
    · exact ih f a.1
    · exact ih f a.2

def rule (x y : Int) : Prop :=
  y%4 = x%4 ∧ (x%2 = 0 →
    level y < level x ∨ (level y = level x ∧ x ≠ 0 ∧ y ≠ 0 ∧ (x > 0 ↔ y < 0)))

instance (x y : Int) : Decidable (rule x y) := by unfold rule; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem table : ∀ i : Fin 35, let x := (i.val : Int)-17
    allEnds 17 (fun y => decide (rule x y)) base x = true := by decide +kernel

def low (x y : Int) : Prop := x%2 = 0 → x.natAbs = 2 ∧ y.natAbs = 10
instance (x y : Int) : Decidable (low x y) := by unfold low; infer_instance

theorem small : ∀ i : Fin 27, let x := (i.val : Int)-13
    allEnds 13 (fun y => decide (low x y)) base x = true := by decide +kernel

theorem step {x y : Int} (f : Fits 17 base x y) : rule x y := by
  have h := bounds f
  have a := table ⟨(x+17).toNat,by omega⟩
  dsimp only at a
  rw [show ((x+17).toNat : Int)-17=x by omega] at a
  exact of_decide_eq_true (sound f a)

theorem shortStep {x y : Int} (f : Fits 13 base x y) : low x y := by
  have h := bounds f
  have a := small ⟨(x+13).toNat,by omega⟩
  dsimp only at a
  rw [show ((x+13).toNat : Int)-13=x by omega] at a
  exact of_decide_eq_true (sound f a)

theorem wider {a b x y : Int} {ds : Word} (f : Fits a ds x y) (w : a ≤ b) :
    Fits b ds x y := by
  induction ds generalizing x with
  | nil => simp [Fits] at *; omega
  | cons d ds ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨l,r,t⟩ := f
    exact ⟨by omega,by omega,Or.imp ih ih t⟩

theorem first (p : Shape) (ps : List Shape) (b x y : Int) (w : b ≤ 18) :
    Fits b (word (p::ps)) x y ↔ ∃ z, Fits b base x z ∧ Fits b (word ps) z y := by
  change Fits b (block p ++ word ps) x y ↔ _
  simp only [join, reduceBlock _ _ _ _ w]

theorem residue {ps : List Shape} {x y : Int} (f : Fits 17 (word ps) x y) :
    y%4 = x%4 := by
  induction ps generalizing x with
  | nil => simp [word,Fits] at f; rw [f.2.2]
  | cons p ps ih =>
    obtain ⟨z,g,h⟩ := (first p ps _ _ _ (by decide)).mp f
    exact (ih h).trans (step g).1

theorem pairRule {x z y : Int}
    (g : Fits 17 base x z) (h : Fits 17 base z y)
    (e : x%2 = 0) :
    y%2 = 0 ∧ (level y < level x ∨
      (level y = level x ∧ x ≠ 0 ∧ y ≠ 0 ∧ (x > 0 ↔ y > 0))) := by
  obtain ⟨a,t⟩ := step g
  obtain ⟨b,u⟩ := step h
  specialize t e
  specialize u (by omega)
  omega

theorem evenWalk (p q : Shape) (ps : List Shape) (x y : Int)
    (e : x%2 = 0) (n : ps.length%2 = 0) (f : Fits 17 (word (p::q::ps)) x y) :
    level y < level x ∨ (level y = level x ∧ x ≠ 0 ∧ y ≠ 0 ∧ (x > 0 ↔ y > 0)) := by
  obtain ⟨z,g,f'⟩ := (first p _ _ _ _ (by decide)).mp f
  obtain ⟨t,h,f''⟩ := (first q _ _ _ _ (by decide)).mp f'
  obtain ⟨a,b⟩ := pairRule g h e
  match ps with
  | [] =>
    have k : t = y := (show Fits 17 [] t y from f'').2.2
    rwa [← k]
  | [_] => simp at n
  | r::s::rs =>
    simp only [List.length_cons] at n
    have c := evenWalk r s rs t y a (by omega) f''
    omega
termination_by ps.length

theorem upA : Fits 14 base 12 (-12) := by simp [base,Fits]
theorem upB : Fits 14 base (-12) 12 := by simp [base,Fits]
theorem enter : Fits 18 base 12 16 := by simp [base,Fits]
theorem leave : Fits 18 base 16 (-12) := by simp [base,Fits]

theorem returnEven (ps : List Shape) (n : ps.length%2 = 0) :
    Fits 14 (word ps) (-12) (-12) := by
  match ps with
  | [] => simp [word,Fits]
  | [_] => simp at n
  | p::q::rs =>
    simp only [List.length_cons] at n
    simp only [first _ _ 14 _ _ (by decide)]
    exact ⟨12,upB,-12,upA,returnEven rs (by omega)⟩
termination_by ps.length

/-- The optimum in sixteenths is 18 on positive even block counts and 14 on odd counts. -/
theorem derive_exactParity (ps : List Shape) (hne : ps ≠ []) :
    Optimum (word ps) (if ps.length % 2 = 0 then 18 else 14) := by
  cases ps with
  | nil => contradiction
  | cons p ps =>
    split
    · rename_i n
      cases ps with
      | nil => simp at n
      | cons q rs =>
        simp only [List.length_cons] at n
        constructor
        · apply (endpoints ..).mpr
          simp only [first _ _ 18 _ _ (by decide)]
          exact ⟨12,16,enter,-12,leave,wider (returnEven rs (by omega)) (by decide)⟩
        · intro c f
          obtain ⟨x,h⟩ := (endpoints ..).mp f
          apply Classical.byContradiction
          intro t
          have a := wider h (show c ≤ 17 by omega)
          have b := residue a
          have g := evenWalk p q rs x (-x) (by omega) (by omega) a
          have k : level (-x) = level x := by simp [level]
          omega
    · rename_i n
      constructor
      · simp only [List.length_cons] at n
        apply (endpoints ..).mpr
        rw [show word (p::ps) = block p ++ word ps from rfl]
        exact ⟨12,(join ..).mpr ⟨-12,(reduceBlock _ _ _ _ (by decide)).mpr upA,
          returnEven ps (by omega)⟩⟩
      · intro c f
        obtain ⟨x,h⟩ := (endpoints ..).mp f
        apply Classical.byContradiction
        intro t
        have a := wider h (show c ≤ 13 by omega)
        have b := residue (wider a (by decide))
        obtain ⟨z,g,l⟩ := (first p _ _ _ _ (by decide)).mp a
        have s := shortStep g (by omega)
        cases ps with
        | nil =>
          have k : z = -x := (show Fits 13 [] z (-x) from l).2.2
          omega
        | cons q rs =>
          obtain ⟨y,j,_⟩ := (first q _ _ _ _ (by decide)).mp l
          have u := shortStep j (by omega)
          omega


/-! ## Statements for comparison -/
/-- For any nonempty word of blocks, the number of blocks alone determines the minimum. -/
theorem exactParity (ps : List Shape) (hne : ps ≠ []) :
    Optimum (word ps) (if ps.length % 2 = 0 then 18 else 14) :=
  derive_exactParity ps hne

end RingParity
