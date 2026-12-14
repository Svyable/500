import Orientation
import Atlas
set_option autoImplicit false
namespace Difference.Switch

-- Two hubs, a marker on just one of them and an arbitrary family of pairs.
inductive Point (I : Type) where
  | A | B | Z | l (i : I) | r (i : I)
  deriving DecidableEq
open Point
variable {I : Type} {K : List I}

def arrow : Point I → Point I → Prop
  | A, Z | A, r _ | B, r _ => True
  | l i, r j => i = j
  | _, _ => False

def R (x y : Point I) := x = y ∨ arrow x y

def flip : Point I → Point I
  | l i => r i
  | r i => l i
  | p => p

theorem invol (x : Point I) : flip (flip x) = x := by cases x <;> rfl

theorem order : OrderLaw (R (I := I)) := by
  have no : ∀ x y z : Point I, arrow x y → arrow y z → False := by
    intro x y z
    cases y <;> simp [arrow] <;> intros <;> first | (cases x <;> simp_all [arrow]) | (cases z <;> simp_all [arrow])
  refine ⟨fun x => Or.inl rfl,?_,?_⟩
  · rintro x y z (rfl|u) (rfl|v)
    · exact Or.inl rfl
    · exact Or.inr v
    · exact Or.inr u
    · exact False.elim (no _ _ _ u v)
  · rintro x y (e|u) (f|v)
    · exact e
    · exact e
    · exact f.symm
    · exact False.elim (no _ _ _ u v)

def base (I : Type) : List (Point I) := [A,B,Z]
def blocks (K : List I) := K.flatMap fun i => [l i,r i]
def inventory (K : List I) := base I ++ blocks K

theorem inv_cover (all : Covers K) : Covers (inventory K) := by
  intro x
  cases x <;> simp [inventory,base,blocks,show ∀ i, i ∈ K from all]

theorem inv_size (K : List I) : (inventory K).length = 3 + 2*K.length := by
  have h : (blocks K).length = 2*K.length := by
    induction K with
    | nil => rfl
    | cons i t ih =>
      change ([l i,r i] ++ blocks t).length = _
      rw [List.length_append,List.length_cons,ih]
      simp; omega
  simp [inventory,base,h]; omega

theorem inv_nodup (nd : K.Nodup) : (inventory K).Nodup := by
  have h : (blocks K).Nodup := by
    induction K with
    | nil => exact List.nodup_nil
    | cons i t ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp nd
      change (l i :: r i :: blocks t).Nodup
      simp [List.nodup_cons,ih b,show l i ∉ blocks t by simp [blocks,a],
        show r i ∉ blocks t by simp [blocks,a]]
  change (A :: B :: Z :: blocks K).Nodup
  simp [List.nodup_cons,h,show A ∉ blocks K by simp [blocks],
    show B ∉ blocks K by simp [blocks],show Z ∉ blocks K by simp [blocks]]

theorem inv_perm (K : List I) : ((inventory K).map flip).Perm (inventory K) := by
  have h : ((blocks K).map flip).Perm (blocks K) := by
    induction K with
    | nil => exact .nil
    | cons i t ih => exact (List.Perm.swap (l i) (r i) []).append ih
  rw [inventory,List.map_append]
  exact List.Perm.append (List.Perm.refl _) h

-- The switch preserves the three distinguished coordinates as a group
-- and the two coordinates of every matched pair as a group.
theorem flip_base (x y : Point I) :
    dist (base I) R (flip x) (flip y) = dist (base I) R x y := by
  cases x <;> cases y <;> simp [base,dist,deficit,loss,count,past,R,arrow,flip]

set_option maxHeartbeats 800000 in
theorem flip_pair (i : I) (x y : Point I) :
    dist [l i,r i] R (flip x) (flip y) = dist [l i,r i] R x y := by
  cases x <;> cases y <;>
    simp [dist,deficit,loss,count,past,R,arrow,flip] <;> grind

theorem preserved (K : List I) (x y : Point I) :
    dist (inventory K) R (flip x) (flip y) = dist (inventory K) R x y := by
  have h : dist (blocks K) R (flip x) (flip y) = dist (blocks K) R x y := by
    induction K with
    | nil => rfl
    | cons i t ih =>
      change dist ([l i,r i] ++ blocks t) R _ _ = dist ([l i,r i] ++ blocks t) R _ _
      rw [dist_append,dist_append,flip_pair,ih]
  rw [inventory,dist_append,dist_append,flip_base,h]

def S (x y : Point I) := R (flip x) (flip y)

theorem switched_order : OrderLaw (S (I := I)) := by
  refine ⟨fun _ => order.1 _,fun _ _ _ u v => order.2.1 _ _ _ u v,?_⟩
  intro x y p q
  have h : flip x = flip y := order.2.2 _ _ p q
  simpa only [invol] using congrArg flip h

theorem identical (K : List I) : dist (inventory K) S = dist (inventory K) R := by
  funext x y
  exact (relabel_metric R flip (inv_perm K) x y).trans (preserved K x y)

theorem collision (K : List I) (i : I) :
    Realizes (inventory K) (dist (inventory K) R) R ∧
    Realizes (inventory K) (dist (inventory K) R) S ∧
    S (I := I) ≠ R ∧ S (I := I) ≠ rev R := by
  refine ⟨⟨order,rfl⟩,⟨switched_order,identical K⟩,?_,?_⟩
  · intro e
    have h : S A (l i) := Or.inr trivial
    rw [e] at h
    simp [R,arrow] at h
  · intro e
    have h : S (I := I) A Z := Or.inr trivial
    rw [e] at h
    simp [rev,R,arrow] at h

def Linked (T : Point I → Point I → Prop) (x y : Point I) := T x y ∨ T y x

theorem connected (i : I) : Connected (Linked (R (I := I))) ∧
    Connected (Linked (S (I := I))) := by
  have h : ∀ x : Point I, Path (Linked R) x A := by
    intro x
    cases x with
    | A => exact .stay
    | B => exact .step (.step (y := B) (z := r i) .stay (.inl (.inr trivial))) (.inr (.inr trivial))
    | Z => exact .step .stay (.inr (.inr trivial))
    | r j => exact .step .stay (.inr (.inr trivial))
    | l j => exact .step (.step (z := r j) .stay (.inl (.inr rfl))) (.inr (.inr trivial))
  have c : Connected (Linked (R (I := I))) := by
    intro x y
    have k := reverse_path (h y)
    have e : rev (Linked (R (I := I))) = Linked R := by
      funext a b
      exact propext or_comm
    rw [e] at k
    exact (h x).join k
  refine ⟨c,?_⟩
  have f : ∀ x y : Point I, Path (Linked R) x y → Path (Linked S) (flip x) (flip y) := by
    intro x y p
    induction p with
    | stay => exact .stay
    | step _ e ih =>
      apply Path.step ih
      simpa only [Linked,S,invol] using e
  intro x y
  simpa only [invol] using f _ _ (c (flip x) (flip y))

end Difference.Switch
