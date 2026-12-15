import Density

/-!
For two parallel planes of size nine, determine all forcing cardinality
profiles at every ambient length at least seven, including eleven.
-/
namespace TernaryDensity.Plane
set_option maxHeartbeats 2000000
abbrev Point := Fin 3 × Fin 3
local instance (p : Point → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x y, p (x,y)) ⟨fun h z => h z.1 z.2,fun h x y => h (x,y)⟩
def diff (x y : Point) : Point := (x.1-y.1,x.2-y.2)
def plane : List Point := [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2),(2,2)]

theorem enumeration : plane.length = 9 ∧ plane.Nodup ∧ ∀ x : Point, x ∈ plane := by decide

theorem left : ∀ x, (plane.map (diff x)).Perm plane := by decide
theorem right : ∀ x, (plane.map (fun t => diff t x)).Perm plane := by decide

def Affine {I : Type} (f : Bool → Word I) (u : Point → Word I) : Prop :=
  (∀ x t i, u (diff x t) i = u x i - u t i) ∧
  ∀ a x b y, word f u a x = word f u b y → a = b ∧ x = y

def Forces (n a b : Nat) : Prop :=
  ∀ (f : Bool → Word (Fin n)) (u : Point → Word (Fin n)), Affine f u →
    ∀ keep, size plane keep false = a → size plane keep true = b →
    Good f u keep → Good f u (fun _ _ => true)

/-- The seven coordinates are c+y, c-y, c+x, c+x+y, c+x-y, c-x, y. -/
def offset (c : Bool) (i : Fin 7) : Fin 3 := if c && i.val < 6 then 1 else 0
def dir (p : Point) (i : Fin 7) : Fin 3 :=
  match i.val with
  | 0 => p.2
  | 1 => 0-p.2
  | 2 => p.1
  | 3 => p.1+p.2
  | 4 => p.1-p.2
  | 5 => 0-p.1
  | _ => p.2

def rank (c : Bool) (p : Point) : Nat :=
  if p.1 = 2 then (if c then 6+p.2.val else 8-p.2.val)
  else 2*p.2.val+p.1.val

def take (a b : Nat) (c : Bool) (p : Point) : Bool :=
  decide (rank c p < if c then b else a)

private theorem counts :
    ∀ a b : Fin 10, size plane (take a.val b.val) false = a.val ∧
      size plane (take a.val b.val) true = b.val := by decide

private theorem affine_linear : ∀ x t i, dir (diff x t) i = dir x i - dir t i := by decide

private theorem affine_disjoint :
    ∀ a x b y, (∀ i, word offset dir a x i = word offset dir b y i) → a = b ∧ x = y := by
  decide +kernel

def single (a : Bool) (x : Point) (b : Bool) (y : Point) (c : Bool) (z : Point) : Prop :=
  ∃ i, word offset dir a x i ≠ word offset dir b y i ∧
       word offset dir a x i ≠ word offset dir c z i ∧
       word offset dir b y i ≠ word offset dir c z i

instance (a : Bool) (x : Point) (b : Bool) (y : Point) (c : Bool) (z : Point) :
    Decidable (single a x b y c z) := by unfold single; infer_instance

/-- Deleting the last s points of the first plane allows keeping the
first 2s of the second, for each s from zero through three. -/
private theorem frontier :
    ∀ (s : Fin 4) a x b y c z, take (9-s.val) (2*s.val) a x →
      take (9-s.val) (2*s.val) b y → take (9-s.val) (2*s.val) c z →
      (a,x) ≠ (b,y) → (a,x) ≠ (c,z) → (b,y) ≠ (c,z) → single a x b y c z := by
  decide +kernel

private theorem fails : ¬single false (0,0) false (1,0) true (2,0) := by decide

private theorem restricted (a b : Nat) (order : b ≤ a) (hi : a ≤ 9) (bd : 2*a + b ≤ 18) :
    Good offset dir (take a b) := by
  let s : Fin 4 := ⟨min 3 (9-a),by omega⟩
  have incl (c : Bool) (x : Point) (h : take a b c x) : take (9-s.val) (2*s.val) c x := by
    cases c <;> simp [take,s] at h ⊢ <;> omega
  intro c x d y e z hx hy hz xy xz yz
  exact frontier s c x d y e z (incl _ _ hx) (incl _ _ hy) (incl _ _ hz)
    (fun h => xy (by cases Prod.mk.inj h; subst_vars; rfl))
    (fun h => xz (by cases Prod.mk.inj h; subst_vars; rfl))
    (fun h => yz (by cases Prod.mk.inj h; subst_vars; rfl))

private def idx {n : Nat} (j : Fin n) : Fin 7 := ⟨j.val % 7,by omega⟩
private theorem index {n : Nat} (hn : 7 ≤ n) (i : Fin 7) :
    ∃ j : Fin n, idx j = i := by
  exact ⟨⟨i.val,by omega⟩,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

theorem lower (n a b : Nat) (hn : 7 ≤ n) (order : b ≤ a) (hi : a ≤ 9) (bd : 2*a+b ≤ 18) :
    ¬Forces n a b := by
  let f := fun c (i : Fin n) => offset c (idx i)
  let u := fun x (i : Fin n) => dir x (idx i)
  have embed : Affine f u := by
    refine ⟨fun x t i => affine_linear x t (idx i),?_⟩
    intro c x d y eq
    apply affine_disjoint c x d y
    intro i
    obtain ⟨j,rfl⟩ := index hn i
    exact congrFun eq j
  have small : Good f u (take a b) := by
    intro c x d y e z hx hy hz xy xz yz
    obtain ⟨i,h,k,v⟩ := restricted a b order hi bd c x d y e z hx hy hz
      (fun h => xy (funext fun j => congrFun h (idx j)))
      (fun h => xz (funext fun j => congrFun h (idx j)))
      (fun h => yz (funext fun j => congrFun h (idx j)))
    obtain ⟨j,rfl⟩ := index hn i
    exact ⟨j,h,k,v⟩
  intro force
  have sizes := counts ⟨a,by omega⟩ ⟨b,by omega⟩
  have all := force f u embed (take a b) sizes.1 sizes.2 small
  obtain ⟨i,h,k,v⟩ := all false (0,0) false (1,0) true (2,0) rfl rfl rfl
    (fun e => (by decide : (0,0) ≠ ((1,0) : Point)) (embed.2 _ _ _ _ e).2)
    (fun e => Bool.noConfusion (embed.2 _ _ _ _ e).1)
    (fun e => Bool.noConfusion (embed.2 _ _ _ _ e).1)
  exact fails ⟨idx i,h,k,v⟩

theorem upper (n a b : Nat) (large : 18 < 2*a+b) : Forces n a b := by
  intro f u affine keep ha hb good
  apply completion f u plane diff affine.1 left right keep good
  · exact (show ∀ a : Bool, ∃ b, a ≠ b by decide)
  · intro i j ne
    have h := enumeration.1
    cases i <;> cases j <;> first | exact False.elim (ne rfl) | omega

/-- Complete answer for every sorted pair of occupancies, including all
profiles at length eleven. The upper bound imposes no length restriction. -/
theorem sharp (n a b : Nat) (hn : 7 ≤ n) (order : b ≤ a) (hi : a ≤ 9) :
    Forces n a b ↔ 18 < 2*a+b := by
  constructor
  · intro force
    exact Nat.lt_of_not_ge (fun bd => lower n a b hn order hi bd force)
  exact upper n a b

theorem eleven (a b : Nat) (order : b ≤ a) (hi : a ≤ 9) :
    Forces 11 a b ↔ 18 < 2*a+b := sharp 11 a b (by decide) order hi

end TernaryDensity.Plane
#print axioms TernaryDensity.Plane.lower
#print axioms TernaryDensity.Plane.upper
#print axioms TernaryDensity.Plane.sharp
#print axioms TernaryDensity.Plane.eleven
