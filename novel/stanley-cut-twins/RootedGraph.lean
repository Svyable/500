import WeightedCuts

namespace CutTwins.Graph
open CutTwins

set_option maxHeartbeats 5000000

private theorem nd_map {L : List α} (n : L.Nodup) (f : α → β)
    (hi : ∀ a b, f a = f b → a = b) : (L.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact n.imp (fun h e => h (hi _ _ e))

/-- The ordinary children of a vertex, retaining only vertex addresses. -/
def children : {t : Tree} → V t → List (V t)
  | _, .tip => []
  | .fork l r, .top => [.left (root l), .right (root r)]
  | _, .left x => (children x).map V.left
  | _, .right x => (children x).map V.right

theorem child_of_up (e : Up (full t) x y) : x ∈ children y := by
  induction t with
  | leaf => cases e
  | fork l r il ir =>
    change Up (.fork (full l) (full r) true true) x y at e
    cases e with
    | left e => exact List.mem_map.mpr ⟨_,il e,rfl⟩
    | right e => exact List.mem_map.mpr ⟨_,ir e,rfl⟩
    | leftRoot => simp [children]
    | rightRoot => simp [children]

theorem up_of_child (x y : V t) (e : x ∈ children y) : Up (full t) x y := by
  induction y with
  | tip => simp [children] at e
  | @top l r =>
    simp only [children, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with rfl | rfl
    · exact .leftRoot
    · exact .rightRoot
  | left y ih =>
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp e
    exact .left (ih z h)
  | right y ih =>
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp e
    exact .right (ih z h)

theorem parentKept_full (x : V t) :
    parentKept (full t) x = !atRoot x := by
  induction x with
  | tip => rfl
  | top => rfl
  | left x ih =>
    change (if atRoot x then true else parentKept (full _) x) = true
    rw [ih]
    cases atRoot x <;> rfl
  | right x ih =>
    change (if atRoot x then true else parentKept (full _) x) = true
    rw [ih]
    cases atRoot x <;> rfl

/-- Every ordinary neighbour is the unique parent, when present, or a child. -/
def neighbours (x : V t) : List (V t) :=
  if atRoot x then children x else parent x :: children x

theorem mem_neighbours (x y : V t) :
    y ∈ neighbours x ↔ Adj (full t) x y := by
  by_cases h : atRoot x = true
  · simp only [neighbours,h,if_true]
    exact ⟨fun e => Or.inr (up_of_child _ _ e), fun e => e.elim
      (fun a => False.elim (by have h' := up_nonroot a; simp_all)) child_of_up⟩
  · rw [neighbours, if_neg h, List.mem_cons]
    have hp : Up (full t) x (parent x) :=
      Painted.up_if_parentKept _ _ (by rw [parentKept_full]; cases hx : atRoot x <;> simp_all)
    constructor
    · rintro (rfl | e)
      · exact Or.inl hp
      · exact Or.inr (up_of_child _ _ e)
    · exact fun e => e.elim (fun a => Or.inl (up_parent a).symm) (Or.inr ∘ child_of_up)

theorem children_nodup (x : V t) : (children x).Nodup := by
  induction x with
  | tip => exact List.Pairwise.nil
  | top => simp [children]
  | left x ih =>
    exact nd_map ih _ (by intro a b e; injection e)
  | right x ih =>
    exact nd_map ih _ (by intro a b e; injection e)

theorem neighbours_nodup (x : V t) : (neighbours x).Nodup := by
  unfold neighbours
  split
  · exact children_nodup x
  · rename_i hx
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, children_nodup x⟩
    have h1 := up_of_child (parent x) x h
    have h2 := Painted.up_if_parentKept (full t) x
      (by rw [parentKept_full]; cases ht : atRoot x <;> simp_all)
    have h3 := up_height h1
    have h4 := up_height h2
    omega

theorem children_arity (x : V t) :
    (children x).length = 0 ∨ (children x).length = 2 := by
  induction x with
  | tip => exact Or.inl rfl
  | top => exact Or.inr rfl
  | left x ih => simpa only [children,List.length_map] using ih
  | right x ih => simpa only [children,List.length_map] using ih

/-- In a nontrivial full binary tree, its root is the unique degree-two vertex.
This gives a much shorter unrooted-to-rooted seam than centroid counting. -/
theorem degree_two_iff_root {l r : Tree} (x : V (.fork l r)) :
    (neighbours x).length = 2 ↔ x = V.top := by
  cases x with
  | top => simp [neighbours,atRoot,children]
  | left x =>
    have h := children_arity x
    simp only [neighbours, atRoot, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      children, List.length_map]
    constructor
    · omega
    · intro e; cases e
  | right x =>
    have h := children_arity x
    simp only [neighbours, atRoot, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      children, List.length_map]
    constructor
    · omega
    · intro e; cases e

private theorem count_of_nodup [DecidableEq α] {L : List α} (h : L.Nodup) (x : α) :
    L.count x = if x ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    by_cases e : a = x
    · subst a
      rw [List.count_cons_self, List.count_eq_zero.mpr hx]
      simp
    · rw [List.count_cons_of_ne e, ih hn]
      simp [List.mem_cons, Ne.symm e]

/-- An isomorphism of the ordinary undirected graphs, with no root hypothesis. -/
structure UnrootedIso (a b : Tree) where
  toFun : V a → V b
  injective : ∀ x y, toFun x = toFun y → x = y
  surjective : ∀ y, ∃ x, toFun x = y
  adjacent : ∀ x y, Adj (full a) x y ↔ Adj (full b) (toFun x) (toFun y)

theorem UnrootedIso.degree (e : UnrootedIso a b) (x : V a) :
    (neighbours (e.toFun x)).length = (neighbours x).length := by
  letI : DecidableEq (V b) := fun _ _ => Classical.propDecidable _
  let L := (neighbours x).map e.toFun
  let M := neighbours (e.toFun x)
  have p : L.Perm M := by
    apply List.perm_iff_count.mpr
    intro y
    have nl : L.Nodup := nd_map (neighbours_nodup x) _ e.injective
    rw [count_of_nodup nl, count_of_nodup (neighbours_nodup _)]
    have em : y ∈ L ↔ y ∈ M := by
      obtain ⟨z,ez⟩ := e.surjective y
      subst y
      constructor
      · intro h
        obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
        have ev := e.injective q z eq
        subst q
        exact (mem_neighbours _ _).mpr ((e.adjacent x z).mp ((mem_neighbours _ _).mp hq))
      · intro h
        exact List.mem_map.mpr ⟨z,(mem_neighbours _ _).mpr
          ((e.adjacent x z).mpr ((mem_neighbours _ _).mp h)),rfl⟩
    change (if y ∈ L then 1 else 0) = (if y ∈ M then 1 else 0)
    by_cases h : y ∈ L
    · simp [h,em.mp h]
    · have h' : y ∉ M := fun hm => h (em.mpr hm)
      simp [h,h']
  exact p.length_eq.symm.trans (List.length_map _)

theorem UnrootedIso.root_preserved (e : UnrootedIso (.fork l r) (.fork u v)) :
    e.toFun V.top = V.top := by
  apply (degree_two_iff_root _).mp
  rw [e.degree]
  exact (degree_two_iff_root _).mpr rfl

def atSide (l r : Tree) : Bool → Tree
  | false => l
  | true => r

def inSide : (b : Bool) → V (atSide l r b) → V (.fork l r)
  | false, x => .left x
  | true, x => .right x

theorem inSide_injective (b : Bool) (x y : V (atSide l r b))
    (h : inSide b x = (inSide b y : V (.fork l r))) : x = y := by
  cases b <;> injection h

theorem inSide_not_top (b : Bool) (x : V (atSide l r b)) :
    (inSide b x : V (.fork l r)) ≠ .top := by
  cases b <;> intro e <;> cases e

theorem inSide_adj (b : Bool) (x y : V (atSide l r b)) :
    Adj (full (atSide l r b)) x y ↔
      Adj (full (.fork l r)) (inSide b x) (inSide b y) := by
  cases b
  · constructor
    · exact fun e => e.elim (Or.inl ∘ Up.left) (Or.inr ∘ Up.left)
    · intro e
      rcases e with e | e
      · cases e with | left e => exact Or.inl e
      · cases e with | left e => exact Or.inr e
  · constructor
    · exact fun e => e.elim (Or.inl ∘ Up.right) (Or.inr ∘ Up.right)
    · intro e
      rcases e with e | e
      · cases e with | right e => exact Or.inl e
      · cases e with | right e => exact Or.inr e

def sideLabel : V (.fork l r) → Option Bool
  | .top => none
  | .left _ => some false
  | .right _ => some true

theorem inSide_label (b : Bool) (x : V (atSide l r b)) :
    sideLabel (inSide b x : V (.fork l r)) = some b := by cases b <;> rfl

theorem label_inSide (x : V (.fork l r)) (b : Bool) (e : sideLabel x = some b) :
    ∃ y, (inSide b y : V (.fork l r)) = x := by
  cases x with
  | top => cases e
  | left x =>
    cases b
    · exact ⟨x,rfl⟩
    · cases e
  | right x =>
    cases b
    · cases e
    · exact ⟨x,rfl⟩

def rootCut (l r : Tree) : Mask (.fork l r) := .fork (full l) (full r) false false

theorem adj_rootCut_iff (x y : V (.fork l r)) :
    Adj (rootCut l r) x y ↔ Adj (full (.fork l r)) x y ∧ x ≠ .top ∧ y ≠ .top := by
  constructor
  · intro e
    rcases e with h | h
    · cases h with
      | left h => exact ⟨Or.inl (Up.left h), (by intro e; cases e), (by intro e; cases e)⟩
      | right h => exact ⟨Or.inl (Up.right h), (by intro e; cases e), (by intro e; cases e)⟩
    · cases h with
      | left h => exact ⟨Or.inr (Up.left h), (by intro e; cases e), (by intro e; cases e)⟩
      | right h => exact ⟨Or.inr (Up.right h), (by intro e; cases e), (by intro e; cases e)⟩
  · rintro ⟨e,hx,hy⟩
    rcases e with h | h
    · cases h with
      | left h => exact Or.inl (Up.left h)
      | right h => exact Or.inl (Up.right h)
      | leftRoot => exact False.elim (hy rfl)
      | rightRoot => exact False.elim (hy rfl)
    · cases h with
      | left h => exact Or.inr (Up.left h)
      | right h => exact Or.inr (Up.right h)
      | leftRoot => exact False.elim (hx rfl)
      | rightRoot => exact False.elim (hx rfl)

theorem reach_rootCut_label {x y : V (.fork l r)} (e : Reach (rootCut l r) x y) :
    sideLabel x = sideLabel y := by
  induction e with
  | refl v => rfl
  | edge e =>
    rcases e with h | h <;> cases h <;> rfl
  | trans _ _ e f => exact e.trans f

theorem rootCut_connect (b : Bool) (x y : V (atSide l r b)) :
    Reach (rootCut l r) (inSide b x) (inSide b y) := by
  cases b
  · exact reach_left (full_connected x y)
  · exact reach_right (full_connected x y)

theorem adj_top_child (x : V (.fork l r)) (h : Adj (full (.fork l r)) .top x) :
    ∃ b, (inSide b (root (atSide l r b)) : V (.fork l r)) = x := by
  rcases h with e | e
  · cases e
  · cases e with
    | leftRoot => exact ⟨false,rfl⟩
    | rightRoot => exact ⟨true,rfl⟩

theorem child_adj_top (b : Bool) :
    Adj (full (.fork l r)) .top (inSide b (root (atSide l r b))) := by
  cases b
  · exact Or.inr Up.leftRoot
  · exact Or.inr Up.rightRoot

theorem UnrootedIso.reach_rootCut (e : UnrootedIso (.fork l r) (.fork u v))
    {x y : V (.fork l r)} (h : Reach (rootCut l r) x y) :
    Reach (rootCut u v) (e.toFun x) (e.toFun y) := by
  induction h with
  | refl x => exact .refl _
  | trans _ _ a b => exact .trans a b
  | edge h =>
    obtain ⟨hh,hx,hy⟩ := (adj_rootCut_iff _ _).mp h
    apply Reach.edge
    apply (adj_rootCut_iff _ _).mpr
    have er := e.root_preserved
    exact ⟨(e.adjacent _ _).mp hh, fun eq => hx (e.injective _ _ (eq.trans er.symm)),
      fun eq => hy (e.injective _ _ (eq.trans er.symm))⟩

noncomputable def UnrootedIso.inverse (e : UnrootedIso a b) : UnrootedIso b a := by
  let g y := Classical.choose (e.surjective y)
  have gspec (y : V b) : e.toFun (g y) = y := Classical.choose_spec (e.surjective y)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y h
    exact (gspec x).symm.trans ((congrArg e.toFun h).trans (gspec y))
  · intro x
    exact ⟨e.toFun x,e.injective _ _ (gspec _)⟩
  · intro x y
    exact ⟨fun h => (e.adjacent _ _).mpr (by simpa only [gspec] using h),
      fun h => (by simpa only [gspec] using (e.adjacent _ _).mp h)⟩

@[simp] theorem UnrootedIso.inverse_left (e : UnrootedIso a b) (x : V a) :
    e.inverse.toFun (e.toFun x) = x :=
  e.injective _ _ (Classical.choose_spec (e.surjective _))

@[simp] theorem UnrootedIso.inverse_right (e : UnrootedIso a b) (y : V b) :
    e.toFun (e.inverse.toFun y) = y := Classical.choose_spec (e.surjective _)

theorem UnrootedIso.sideMap_exists (e : UnrootedIso (.fork l r) (.fork u v))
    (b c : Bool)
    (h : e.toFun (inSide b (root (atSide l r b))) = inSide c (root (atSide u v c)))
    (x : V (atSide l r b)) :
    ∃ y : V (atSide u v c), inSide c y = e.toFun (inSide b x) := by
  apply label_inSide
  have t := reach_rootCut_label (e.reach_rootCut (rootCut_connect b x (root (atSide l r b))))
  rw [h, inSide_label] at t
  exact t

noncomputable def UnrootedIso.restrictSide (e : UnrootedIso (.fork l r) (.fork u v))
    (b c : Bool)
    (h : e.toFun (inSide b (root (atSide l r b))) = inSide c (root (atSide u v c))) :
    UnrootedIso (atSide l r b) (atSide u v c) := by
  let f x := Classical.choose (e.sideMap_exists b c h x)
  have spec (x : V (atSide l r b)) : inSide c (f x) = e.toFun (inSide b x) :=
    Classical.choose_spec (e.sideMap_exists b c h x)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y z
    apply inSide_injective b
    apply e.injective
    rw [← spec, ← spec, z]
  · intro y
    have hi : e.inverse.toFun (inSide c (root (atSide u v c))) = inSide b (root (atSide l r b)) := by
      rw [← h, e.inverse_left]
    obtain ⟨x, hx⟩ := e.inverse.sideMap_exists c b hi y
    refine ⟨x,inSide_injective c _ _ ?_⟩
    rw [spec,hx,e.inverse_right]
  · intro x y
    rw [inSide_adj b, inSide_adj c, spec, spec]
    exact e.adjacent _ _

theorem UnrootedIso.to_tree_iso (e : UnrootedIso a b) : CutTwins.iso a b := by
  induction a generalizing b with
  | leaf =>
    cases b with
    | leaf => exact True.intro
    | fork u v =>
      obtain ⟨x, ex⟩ := e.surjective V.top
      obtain ⟨y, ey⟩ := e.surjective (V.left (root u))
      cases x; cases y
      rw [ex] at ey
      cases ey
  | fork l r il ir =>
    cases b with
    | leaf =>
      have singleton (x y : V .leaf) : x = y := by cases x; cases y; rfl
      have h := e.injective V.top (V.left (root l)) (singleton _ _)
      cases h
    | fork u v =>
      have er := e.root_preserved
      have el := (e.adjacent (V.top) _).mp (child_adj_top (l := l) (r := r) false)
      have eh := (e.adjacent (V.top) _).mp (child_adj_top (l := l) (r := r) true)
      rw [er] at el eh
      obtain ⟨c,hc⟩ := adj_top_child _ el
      obtain ⟨d,hd⟩ := adj_top_child _ eh
      have dif : c ≠ d := by
        intro q
        subst d
        have h := e.injective _ _ (hc.symm.trans hd)
        cases h
      cases c <;> cases d
      · exact False.elim (dif rfl)
      · exact Or.inl ⟨il (e.restrictSide false false hc.symm),
          ir (e.restrictSide true true hd.symm)⟩
      · exact Or.inr ⟨il (e.restrictSide false true hc.symm),
          ir (e.restrictSide true false hd.symm)⟩
      · exact False.elim (dif rfl)

theorem twins_unrooted_noniso (n : Nat) : ¬ Nonempty (UnrootedIso (twins n).1 (twins n).2) :=
  fun ⟨e⟩ => twinsApart n e.to_tree_iso

#print axioms twins_unrooted_noniso
#print axioms UnrootedIso.to_tree_iso
#print axioms UnrootedIso.root_preserved
#print axioms degree_two_iff_root
#print axioms mem_neighbours
#print axioms neighbours_nodup

end CutTwins.Graph
