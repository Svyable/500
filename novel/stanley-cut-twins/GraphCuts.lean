import Twins

namespace CutTwins.Graph
open CutTwins

/-- Ordinary vertices of the recursively constructed, unlabelled tree.
Tags are addresses, not part of the graph structure. -/
inductive V : Tree → Type where
  | tip : V .leaf
  | top : V (.fork l r)
  | left : V l → V (.fork l r)
  | right : V r → V (.fork l r)

/-- Number addresses left-to-right, independent of any edge deletion. -/
def rank : {t : Tree} → V t → Nat
  | _, .tip => 0
  | _, .top => 0
  | _, .left v => rank v + 1
  | .fork l _, .right v => size l + rank v + 1

theorem rank_lt_size (x : V t) : rank x < size t := by
  induction x <;> simp [rank, size] at * <;> omega

theorem rank_injective {t : Tree} {x y : V t} (e : rank x = rank y) : x = y := by
  induction x with
  | tip => cases y; rfl
  | top => cases y <;> simp_all [rank] <;> omega
  | left x ih =>
    cases y with
    | top => simp only [rank] at e; omega
    | left y =>
      exact congrArg V.left (ih (by simp only [rank] at e; omega))
    | right y =>
      have b := rank_lt_size x
      simp only [rank] at e
      omega
  | right x ih =>
    cases y with
    | top => simp only [rank] at e; omega
    | left y =>
      have b := rank_lt_size y
      simp only [rank] at e
      omega
    | right y =>
      exact congrArg V.right (ih (by simp only [rank] at e; omega))

theorem rank_surj (t : Tree) (i : Nat) (hi : i < size t) : ∃ v : V t, rank v = i := by
  induction t generalizing i with
  | leaf =>
    exact ⟨.tip, by simp [rank, size] at *; omega⟩
  | fork l r il ir =>
    by_cases hz : i = 0
    · exact ⟨.top, by rw [hz]; rfl⟩
    · by_cases hl : i ≤ size l
      · obtain ⟨v,e⟩ := il (i-1) (by omega)
        exact ⟨.left v, by simp only [rank, e]; omega⟩
      · obtain ⟨v,e⟩ := ir (i-size l-1) (by simp only [size] at hi; omega)
        exact ⟨.right v, by simp only [rank, e]; omega⟩

/-- The ordinary vertex type has exactly the claimed tree size. -/
theorem vertex_numbering (t : Tree) : ∃ f : V t → Fin (size t),
    (∀ x y, f x = f y → x = y) ∧ (∀ i, ∃ x, f x = i) := by
  refine ⟨fun x => ⟨rank x, rank_lt_size x⟩, ?_, ?_⟩
  · intro x y e
    exact rank_injective (congrArg Fin.val e)
  · intro i
    obtain ⟨x,hx⟩ := rank_surj t i.val i.isLt
    exact ⟨x, Fin.ext hx⟩

def root : (t : Tree) → V t
  | .leaf => .tip
  | .fork .. => .top

def atRoot : V t → Bool
  | .tip => true
  | .top => true
  | .left _ => false
  | .right _ => false

theorem atRoot_iff (x : V t) : atRoot x = true ↔ x = root t := by
  cases x <;> simp [atRoot, root]

/-- A cut mask, with true denoting a kept child edge. -/
inductive Mask : Tree → Type where
  | tip : Mask .leaf
  | fork : Mask l → Mask r → Bool → Bool → Mask (.fork l r)

/-- Parent edges of the forest left after deleting the specified edges. -/
inductive Up : {t : Tree} → Mask t → V t → V t → Prop where
  | left {m : Mask l} {n : Mask r} {x y : V l} :
      Up m x y → Up (.fork m n k h) (.left x) (.left y)
  | right {m : Mask l} {n : Mask r} {x y : V r} :
      Up n x y → Up (.fork m n k h) (.right x) (.right y)
  | leftRoot {m : Mask l} {n : Mask r} :
      Up (.fork m n true h) (.left (root l)) .top
  | rightRoot {m : Mask l} {n : Mask r} :
      Up (.fork m n k true) (.right (root r)) .top

/-- Undirected adjacency of the ordinary edge-deletion graph. -/
def Adj (m : Mask t) (x y : V t) : Prop := Up m x y ∨ Up m y x

def height : V t → Nat
  | .tip => 0
  | .top => 0
  | .left x => height x + 1
  | .right x => height x + 1

@[simp] theorem height_root (t : Tree) : height (root t) = 0 := by
  cases t <;> rfl

theorem up_height (h : Up m x y) : height y < height x := by
  induction h <;> simp [height] at * <;> omega

theorem adj_symm (h : Adj m x y) : Adj m y x := h.elim Or.inr Or.inl

theorem adj_irrefl (m : Mask t) (x : V t) : ¬ Adj m x x :=
  fun h => Nat.lt_irrefl _ (up_height (h.elim id id))

/-- Ordinary graph connectivity, without reference to recursive component sizes. -/
inductive Reach (m : Mask t) : V t → V t → Prop where
  | refl (x) : Reach m x x
  | edge : Adj m x y → Reach m x y
  | trans : Reach m x y → Reach m y z → Reach m x z

theorem reach_symm (e : Reach m x y) : Reach m y x := by
  induction e with
  | refl v => exact .refl v
  | edge h => exact .edge (adj_symm h)
  | trans _ _ h j => exact .trans j h

theorem reach_left {m : Mask l} {n : Mask r} {x y : V l} (e : Reach m x y) :
    Reach (.fork m n k h) (.left x) (.left y) := by
  induction e with
  | refl v => exact .refl _
  | edge h => exact .edge (h.elim (Or.inl ∘ Up.left) (Or.inr ∘ Up.left))
  | trans _ _ h j => exact .trans h j

theorem reach_right {m : Mask l} {n : Mask r} {x y : V r} (e : Reach n x y) :
    Reach (.fork m n k h) (.right x) (.right y) := by
  induction e with
  | refl v => exact .refl _
  | edge h => exact .edge (h.elim (Or.inl ∘ Up.right) (Or.inr ∘ Up.right))
  | trans _ _ h j => exact .trans h j

def leftRep (k : Bool) (v : V l) : V (.fork l r) :=
  if (k && atRoot v) = true then .top else .left v

def rightRep (k : Bool) (v : V r) : V (.fork l r) :=
  if (k && atRoot v) = true then .top else .right v

/-- The highest vertex still reachable from a vertex after the cuts. -/
def representative : {t : Tree} → Mask t → V t → V t
  | _, .tip, .tip => .tip
  | _, .fork _ _ _ _, .top => .top
  | _, .fork m _ k _, .left v => leftRep k (representative m v)
  | _, .fork _ n _ h, .right v => rightRep h (representative n v)

@[simp] theorem representative_root (m : Mask t) : representative m (root t) = root t := by
  cases m <;> rfl

theorem representative_up (e : Up m x y) : representative m x = representative m y := by
  induction e with
  | left e ih => exact congrArg (leftRep _) ih
  | right e ih => exact congrArg (rightRep _) ih
  | leftRoot => simp [representative, leftRep, atRoot_iff]
  | rightRoot => simp [representative, rightRep, atRoot_iff]

theorem representative_of_reach (e : Reach m x y) : representative m x = representative m y := by
  induction e with
  | refl v => rfl
  | edge h => exact h.elim representative_up (fun e => (representative_up e).symm)
  | trans _ _ h j => exact h.trans j

theorem reach_representative (m : Mask t) (v : V t) : Reach m v (representative m v) := by
  induction m with
  | tip =>
    cases v
    exact .refl _
  | @fork l r m n k h il ir =>
    cases v with
    | top => exact .refl _
    | left x =>
      change Reach (.fork m n k h) (.left x) (leftRep k (representative m x))
      unfold leftRep
      split
      · rename_i e
        have hk : k = true := by cases k <;> simp_all
        have hr : atRoot (representative m x) = true := by simpa [hk] using e
        subst k
        rw [atRoot_iff] at hr
        refine .trans (reach_left (il x)) (.edge (Or.inl ?_))
        rw [hr]
        exact Up.leftRoot
      · exact reach_left (il x)
    | right y =>
      change Reach (.fork m n k h) (.right y) (rightRep h (representative n y))
      unfold rightRep
      split
      · rename_i e
        have hh : h = true := by cases h <;> simp_all
        have hr : atRoot (representative n y) = true := by simpa [hh] using e
        subst h
        rw [atRoot_iff] at hr
        refine .trans (reach_right (ir y)) (.edge (Or.inl ?_))
        rw [hr]
        exact Up.rightRoot
      · exact reach_right (ir y)

/-- Exact identification of the ordinary connected-component partition. -/
theorem reach_iff_representative_eq (m : Mask t) (x y : V t) :
    Reach m x y ↔ representative m x = representative m y := by
  constructor
  · exact representative_of_reach
  · intro e
    refine .trans (reach_representative m x) ?_
    rw [e]
    exact reach_symm (reach_representative m y)

/-- The original tree, before deleting any of its edges. -/
def full : (t : Tree) → Mask t
  | .leaf => .tip
  | .fork l r => .fork (full l) (full r) true true

theorem full_representative (x : V t) : representative (full t) x = root t := by
  induction x with
  | tip => rfl
  | top => rfl
  | left x ih =>
    change leftRep true (representative (full _) x) = .top
    rw [ih]
    simp [leftRep, atRoot_iff]
  | right y ih =>
    change rightRep true (representative (full _) y) = .top
    rw [ih]
    simp [rightRep, atRoot_iff]

theorem full_connected (x y : V t) : Reach (full t) x y :=
  (reach_iff_representative_eq _ _ _).2 ((full_representative x).trans (full_representative y).symm)

/-- A nonroot vertex records the status of its unique parent edge. -/
def parentKept : {t : Tree} → Mask t → V t → Bool
  | _, .tip, .tip => false
  | _, .fork _ _ _ _, .top => false
  | _, .fork m _ k _, .left x => if atRoot x then k else parentKept m x
  | _, .fork _ n _ h, .right y => if atRoot y then h else parentKept n y

theorem up_nonroot (e : Up m x y) : atRoot x = false := by
  cases e <;> rfl

theorem up_full (e : Up (t := t) m x y) : Up (full t) x y := by
  induction e with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | leftRoot => exact .leftRoot
  | rightRoot => exact .rightRoot

theorem up_parentKept (e : Up m x y) : parentKept m x = true := by
  induction e with
  | left e ih => simpa [parentKept, up_nonroot e] using ih
  | right e ih => simpa [parentKept, up_nonroot e] using ih
  | leftRoot => simp [parentKept, atRoot_iff]
  | rightRoot => simp [parentKept, atRoot_iff]

theorem up_of_full {t : Tree} (m : Mask t) {x y : V t}
    (e : Up (full t) x y) (h : parentKept m x = true) : Up m x y := by
  induction m with
  | tip => cases e
  | @fork l r m n k j il ir =>
    change Up (.fork (full l) (full r) true true) x y at e
    cases e with
    | left e =>
      exact Up.left (il e (by simpa [parentKept, up_nonroot e] using h))
    | right e =>
      exact Up.right (ir e (by simpa [parentKept, up_nonroot e] using h))
    | leftRoot =>
      have hk : k = true := by simpa [parentKept, atRoot_iff] using h
      subst k
      exact Up.leftRoot
    | rightRoot =>
      have hj : j = true := by simpa [parentKept, atRoot_iff] using h
      subst j
      exact Up.rightRoot

/-- A directed edge survives exactly when it is an original edge not deleted. -/
theorem up_iff_kept (m : Mask t) (x y : V t) :
    Up m x y ↔ Up (full t) x y ∧ parentKept m x = true :=
  ⟨fun e => ⟨up_full e, up_parentKept e⟩, fun ⟨e,h⟩ => up_of_full m e h⟩

@[simp] theorem atRoot_root (t : Tree) : atRoot (root t) = true :=
  (atRoot_iff _).2 rfl

/-- The orientation of every original edge is fixed by the addresses. -/
def parent : {t : Tree} → V t → V t
  | _, .tip => .tip
  | _, .top => .top
  | _, .left x => if atRoot x then .top else .left (parent x)
  | _, .right y => if atRoot y then .top else .right (parent y)

theorem up_parent (e : Up m x y) : parent x = y := by
  induction e with
  | left e ih => simp [parent, up_nonroot e, ih]
  | right e ih => simp [parent, up_nonroot e, ih]
  | leftRoot => simp [parent]
  | rightRoot => simp [parent]

/-- A vertex has only one neighbor nearer the root. In particular, the
highest-depth vertex of a purported simple cycle cannot have two cycle neighbors. -/
theorem lighter_neighbor_unique {m : Mask t} {x y z : V t}
    (h : Adj m x y) (j : Adj m x z)
    (hy : height y ≤ height x) (hz : height z ≤ height x) : y = z := by
  have e := h.elim id (fun h' => False.elim (Nat.not_lt_of_ge hy (up_height h')))
  have f := j.elim id (fun j' => False.elim (Nat.not_lt_of_ge hz (up_height j')))
  exact (up_parent e).symm.trans (up_parent f)

/-- Convert a freely chosen per-edge keep predicate to the recursive mask. -/
def ofKeep : (t : Tree) → (V t → Bool) → Mask t
  | .leaf, _ => .tip
  | .fork l r, f => .fork (ofKeep l (fun x => f (.left x)))
      (ofKeep r (fun y => f (.right y))) (f (.left (root l))) (f (.right (root r)))

theorem ofKeep_spec (t : Tree) (f : V t → Bool) (x : V t) (e : atRoot x = false) :
    parentKept (ofKeep t f) x = f x := by
  induction t with
  | leaf => cases x; cases e
  | fork l r il ir =>
    cases x with
    | top => cases e
    | left x =>
      change (if atRoot x then f (.left (root l))
        else parentKept (ofKeep l (fun v => f (.left v))) x) = f (.left x)
      split
      · rename_i e'
        rw [atRoot_iff] at e'
        rw [e']
      · rename_i e'
        exact il _ x (by cases h : atRoot x <;> simp_all)
    | right x =>
      change (if atRoot x then f (.right (root r))
        else parentKept (ofKeep r (fun v => f (.right v))) x) = f (.right x)
      split
      · rename_i e'
        rw [atRoot_iff] at e'
        rw [e']
      · rename_i e'
        exact ir _ x (by cases h : atRoot x <;> simp_all)

theorem ofKeep_congr (t : Tree) {f g : V t → Bool}
    (e : ∀ x, atRoot x = false → f x = g x) : ofKeep t f = ofKeep t g := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    unfold ofKeep
    rw [il (fun x _ => e (.left x) rfl), ir (fun x _ => e (.right x) rfl),
      e (.left (root l)) rfl, e (.right (root r)) rfl]

/-- There are no duplicate edge-deletion choices hidden in the recursive masks. -/
theorem ofKeep_parentKept (m : Mask t) : ofKeep t (parentKept m) = m := by
  induction m with
  | tip => rfl
  | @fork l r m n k h il ir =>
    have el : ofKeep l (fun x => parentKept (.fork m n k h) (.left x)) = ofKeep l (parentKept m) :=
      ofKeep_congr l (fun x hx => by simp [parentKept, hx])
    have er : ofKeep r (fun x => parentKept (.fork m n k h) (.right x)) = ofKeep r (parentKept n) :=
      ofKeep_congr r (fun x hx => by simp [parentKept, hx])
    unfold ofKeep
    rw [el, er, il, ir]
    simp [parentKept]

/-- Ordinary edge deletion by any symmetric filter on the original graph. -/
def restrictEdges (t : Tree) (f : V t → V t → Bool) : Mask t :=
  ofKeep t (fun x => f x (parent x))

theorem adj_restrictEdges {t : Tree} (f : V t → V t → Bool)
    (symm : ∀ x y, f x y = f y x) (x y : V t) :
    Adj (restrictEdges t f) x y ↔ Adj (full t) x y ∧ f x y = true := by
  unfold Adj
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨a,b⟩ := (up_iff_kept _ _ _).mp h
      rw [restrictEdges, ofKeep_spec t _ x (up_nonroot a), up_parent a] at b
      exact ⟨Or.inl a,b⟩
    · obtain ⟨a,b⟩ := (up_iff_kept _ _ _).mp h
      rw [restrictEdges, ofKeep_spec t _ y (up_nonroot a), up_parent a, symm y x] at b
      exact ⟨Or.inr a,b⟩
  · rintro ⟨h,b⟩
    rcases h with a | a
    · apply Or.inl
      apply (up_iff_kept _ _ _).mpr
      refine ⟨a, ?_⟩
      rw [restrictEdges, ofKeep_spec t _ x (up_nonroot a), up_parent a]
      exact b
    · apply Or.inr
      apply (up_iff_kept _ _ _).mpr
      refine ⟨a, ?_⟩
      rw [restrictEdges, ofKeep_spec t _ y (up_nonroot a), up_parent a, symm y x]
      exact b

/-- Equality on surviving adjacency is equivalent to a colouring of the
ordinary connected components. The inverse evaluates a vertex colouring
on the canonical representative. -/
theorem component_colour_iff {m : Mask t} (f : V t → α) :
    (∀ x y, Adj m x y → f x = f y) ↔
      (∀ x, f x = f (representative m x)) := by
  constructor
  · intro h x
    have byReach {a b : V t} (e : Reach m a b) : f a = f b := by
      induction e with
      | refl v => rfl
      | edge e => exact h _ _ e
      | trans _ _ ih ih' => exact ih.trans ih'
    exact byReach (reach_representative m x)
  · intro h x y e
    rw [h x, h y, representative_of_reach (.edge e)]

#print axioms reach_iff_representative_eq
#print axioms up_iff_kept
#print axioms component_colour_iff
#print axioms adj_restrictEdges
#print axioms ofKeep_parentKept
#print axioms vertex_numbering
#print axioms full_connected
#print axioms lighter_neighbor_unique

end CutTwins.Graph
