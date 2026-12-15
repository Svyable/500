import Boundary

/-!
All dimensions. A ternary space of order m acquires one additional
dimension, giving a pair of disjoint cosets each of cardinality 3m.
-/
namespace TernaryDensity.Tower
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
open Plane
abbrev F := Fin 3
def field : List F := [0,1,2]

structure Space (m : Nat) where
  X : Type
  I : Type
  L : List X
  nz : X
  i0 : I
  fin : ∃ l : List I, ∀ i, i ∈ l
  len : L.length = m
  nd : L.Nodup
  all : ∀ x, x ∈ L
  op : X → X → X
  u : X → Word I
  lin : ∀ x y i, u (op x y) i = u x i - u y i
  left : ∀ x, (L.map (op x)).Perm L
  right : ∀ x, (L.map (fun y => op y x)).Perm L
  inj : ∀ x y, u x = u y → x = y
  tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → sep (u x) (u y) (u z)

variable {m : Nat} (S : Space m)

abbrev Pt := F × S.X
abbrev Co := Fin 7 × S.I
def f (a : Bool) (i : Co S) := offset a i.1
def u (x : Pt S) (i : Co S) := dir (x.1,S.u x.2 i.2) i.1
def minus (x y : Pt S) : Pt S := (x.1-y.1,S.op x.2 y.2)
def pts : List (Pt S) := field.flatMap (fun a => S.L.map (fun x => (a,x)))
def retained (p : S.X → Bool) (a : Bool) (x : Pt S) : Bool :=
  if p x.2 then x.1 != 2 else !a

private theorem lin7 : ∀ x y j, dir (diff x y) j = dir x j - dir y j := by
  apply (show (∀ a b c d i, dir (diff (a,b) (c,d)) i = dir (a,b) i - dir (c,d) i) →
    ∀ x y j, dir (diff x y) j = dir x j - dir y j from
    fun h x y => h x.1 x.2 y.1 y.2)
  decide

private theorem distinct7 :
    ∀ a p q b r s, (∀ j, word offset dir a (p,q) j = word offset dir b (r,s) j) →
    a=b ∧ p=r ∧ q=s := by decide +kernel

private theorem same7 : ∀ (t : Bool) q a b c p r s,
    (if t then p != (2:F) else !a) = true →
    (if t then r != (2:F) else !b) = true →
    (if t then s != (2:F) else !c) = true →
    (a,p) ≠ (b,r) → (a,p) ≠ (c,s) → (b,r) ≠ (c,s) →
    single a (p,q) b (r,q) c (s,q) := by decide +kernel

private theorem two7 : ∀ a b c p q r s t,
    q ≠ t → (a,p) ≠ (b,r) → single a (p,q) b (r,q) c (s,t) := by decide +kernel

theorem linear (x y : Pt S) (i : Co S) : u S (minus S x y) i = u S x i - u S y i := by
  unfold u minus
  dsimp
  rw [S.lin]
  exact lin7 (x.1,S.u x.2 i.2) (y.1,S.u y.2 i.2) i.1

theorem inject (a : Bool) (x : Pt S) (b : Bool) (y : Pt S)
    (eq : word (f S) (u S) a x = word (f S) (u S) b y) :
    a=b ∧ x=y := by
  have h (i : S.I) := distinct7 a x.1 (S.u x.2 i) b y.1 (S.u y.2 i)
    (fun j => congrFun eq (j,i))
  exact ⟨(h S.i0).1,Prod.ext (h S.i0).2.1 (S.inj _ _ (funext fun i => (h i).2.2))⟩

theorem selected (p : S.X → Bool) : Good (f S) (u S) (retained S p) := by
  have twice (a b c : Bool) (x y z : Pt S) (same : x.2 = y.2) (ne : x.2 ≠ z.2)
      (xy : word (f S) (u S) a x ≠ word (f S) (u S) b y) :
      sep (word (f S) (u S) a x) (word (f S) (u S) b y) (word (f S) (u S) c z) := by
    have v : ∃ i, S.u x.2 i ≠ S.u z.2 i := by
      apply Classical.byContradiction; intro h
      exact ne (S.inj _ _ (funext fun i => Classical.byContradiction (fun n => h ⟨i,n⟩)))
    obtain ⟨i,hi⟩ := v
    have nr : (a,x.1) ≠ (b,y.1) := by
      intro e
      have g := Prod.ext (Prod.mk.inj e).2 same
      exact xy (by rw [(Prod.mk.inj e).1,g])
    have w := two7 a b c x.1 (S.u x.2 i) y.1 z.1 (S.u z.2 i) hi nr
    have w' : single a (x.1,S.u x.2 i) b (y.1,S.u y.2 i) c (z.1,S.u z.2 i) := by
      rw [← same]
      exact w
    obtain ⟨j,h,k,t⟩ := w'
    exact ⟨(j,i),h,k,t⟩
  intro a x b y c z hx hy hz xy xz yz
  by_cases e : x.2 = y.2
  · by_cases d : x.2 = z.2
    · have ne (a b : Bool) (v w : Pt S) (t : v.2=w.2)
          (h : word (f S) (u S) a v ≠ word (f S) (u S) b w) : (a,v.1) ≠ (b,w.1) := by
        intro k
        exact h (by rw [(Prod.mk.inj k).1,show v=w from Prod.ext (Prod.mk.inj k).2 t])
      unfold retained at hx hy hz
      rw [← e] at hy
      rw [← d] at hz
      have w := same7 (p x.2) (S.u x.2 S.i0) a b c x.1 y.1 z.1 hx hy hz
        (ne a b x y e xy) (ne a c x z d xz) (ne b c y z (e.symm.trans d) yz)
      have w' : single a (x.1,S.u x.2 S.i0) b (y.1,S.u y.2 S.i0) c (z.1,S.u z.2 S.i0) := by
        rw [← e,← d]
        exact w
      obtain ⟨j,h,k,t⟩ := w'
      exact ⟨(j,S.i0),h,k,t⟩
    exact twice a b c x y z e d xy
  by_cases d : x.2 = z.2
  · obtain ⟨j,h,k,t⟩ := twice a c b x z y d e xz
    exact ⟨j,k,h,t.symm⟩
  by_cases l : y.2 = z.2
  · obtain ⟨j,h,k,t⟩ := twice b c a y z x l (Ne.symm e) yz
    exact ⟨j,k.symm,t.symm,h⟩
  obtain ⟨i,h,k,t⟩ := S.tri x.2 y.2 z.2 e d l
  have last (a : Bool) (x : Pt S) : word (f S) (u S) a x (6,i) = S.u x.2 i := by
    cases a <;> exact (show ∀ a : F, 0+a=a by decide) _
  exact ⟨(6,i),by rw [last,last]; exact h,by rw [last,last]; exact k,by rw [last,last]; exact t⟩

theorem fail : ¬Good (f S) (u S) (fun _ _ => true) := by
  intro h
  obtain ⟨⟨j,i⟩,a,b,c⟩ := h false (0,S.nz) false (1,S.nz) true (2,S.nz) rfl rfl rfl
    (fun e => (by decide : (0:F) ≠ 1) (Prod.mk.inj (inject S _ _ _ _ e).2).1)
    (fun e => Bool.noConfusion (inject S _ _ _ _ e).1)
    (fun e => Bool.noConfusion (inject S _ _ _ _ e).1)
  exact (show ∀ q, ¬single false (0,q) false (1,q) true (2,q) by decide)
    (S.u S.nz i) ⟨j,a,b,c⟩

private theorem perm (g : F → F) (w : S.X → S.X)
    (a : (field.map g).Perm field) (b : (S.L.map w).Perm S.L) :
    ((pts S).map fun x => (g x.1,w x.2)).Perm (pts S) := by
  have e : (pts S).map (fun x => (g x.1,w x.2)) =
      (field.map g).flatMap (fun i => (S.L.map w).map (fun x => (i,x))) := by
    simp [pts,field, List.map_map, Function.comp_def]
  rw [e]
  apply (a.flatMap_right _).trans
  unfold pts
  simp only [field,List.flatMap_cons,List.flatMap_nil]
  exact (b.map _).append ((b.map _).append ((b.map _).append (.refl _)))

theorem nodup : (pts S).Nodup := by
  have nd (a : F) : (S.L.map (fun x => (a,x))).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (Prod.mk.inj e).2) S.nd
  simp [pts,field,List.nodup_append,nd]
  grind

theorem list_product {α β : Type}
    (L : List α) (M : List β) (a : ∀ x, x ∈ L) (b : ∀ y, y ∈ M) :
    ∀ p : α × β, p ∈ L.flatMap (fun i => M.map (fun j => (i,j))) := by
  intro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,a x,List.mem_map.mpr ⟨y,b y,rfl⟩⟩

theorem pts_card : (pts S).length = 3*m := by
  simp [pts,field,S.len]
  omega

def step : Space (3*m) where
  X := Pt S
  I := Co S
  L := pts S
  nz := (0,S.nz)
  i0 := (0,S.i0)
  fin := by
    obtain ⟨M,h⟩ := S.fin
    exact ⟨_,list_product ([0,1,2,3,4,5,6] : List (Fin 7)) M (by decide) h⟩
  len := pts_card S
  nd := nodup S
  all := list_product field S.L (by decide) S.all
  op := minus S
  u := u S
  lin := linear S
  left := fun x => perm S (fun d => x.1-d) (S.op x.2)
    ((show ∀ d : F, (field.map (fun a => d-a)).Perm field by decide) x.1) (S.left _)
  right := fun x => perm S (fun d => d-x.1) (fun y => S.op y x.2)
    ((show ∀ d : F, (field.map (fun a => a-d)).Perm field by decide) x.1) (S.right _)
  inj := fun x y e => (inject S false x false y (by unfold word; rw [e])).2
  tri := by
    intro x y z xy xz yz
    have k (w : Pt S) : word (f S) (u S) false w = u S w := by
      funext i
      exact (show ∀ a : F, 0+a=a by decide) _
    rw [← k x,← k y,← k z]
    exact selected S (fun _ => false) false x false y false z rfl rfl rfl
      (fun e => xy (inject S _ _ _ _ e).2) (fun e => xz (inject S _ _ _ _ e).2)
      (fun e => yz (inject S _ _ _ _ e).2)

def base : Space 1 where
  X := Unit
  I := Unit
  L := [()]
  nz := ()
  i0 := ()
  fin := ⟨[()],fun _ => by simp⟩
  len := rfl
  nd := by decide
  all := fun _ => by simp
  op := fun _ _ => ()
  u := fun _ _ => 0
  lin := fun _ _ _ => rfl
  left := fun _ => by decide
  right := fun _ => by decide
  inj := fun _ _ _ => rfl
  tri := fun _ _ _ h => False.elim (h rfl)

def tower (k : Nat) : Space (3^k) :=
  match k with
  | 0 => base
  | k+1 => (show 3*(3^k) = 3^(k+1) by rw [Nat.pow_succ, Nat.mul_comm]) ▸ step (tower k)

theorem thin {α : Type} (L : List α) (h : L.Nodup) (q : α → Bool) (n : Nat)
    (hn : n ≤ (L.filter q).length) :
    ∃ p : α → Bool, (L.filter p).length = n ∧ (∀ x, p x → q x) := by
  classical
  let T := (L.filter q).take n
  let p := fun x => decide (x ∈ T)
  have sub (x : α) (hx : p x) : q x := by
    have mem := of_decide_eq_true hx
    exact (List.mem_filter.mp (List.mem_of_mem_take mem)).2
  refine ⟨p,?_,sub⟩
  have eq : L.filter p = (L.filter q).filter p := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    cases e : p x
    · simp
    · simp [sub x e]
  rw [eq]
  have k := List.Pairwise.filter q h
  rw [← List.take_append_drop n (L.filter q)]
  rw [List.filter_append]
  have nd : (T ++ (L.filter q).drop n).Nodup := by
    unfold T
    rw [List.take_append_drop]
    exact k
  have t : T.filter p = T := List.filter_eq_self.mpr fun a ha => by simp [p,ha]
  have d : ((L.filter q).drop n).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx px
    exact (List.nodup_append.mp nd).2.2 _ (of_decide_eq_true px) _ hx rfl
  rw [t,d,List.append_nil]
  exact List.length_take.trans (Nat.min_eq_left hn)

private theorem kept_counts (p : S.X → Bool) :
    size (pts S) (retained S p) false + (S.L.filter p).length = 3*m ∧
    size (pts S) (retained S p) true = 2*(S.L.filter p).length := by
  have split (L : List S.X) :
      (L.filter fun x => !(p x)).length + (L.filter p).length = L.length := by
    induction L with
    | nil => rfl
    | cons x l ih => cases h : p x <;> simp [h] <;> omega
  have h := split S.L
  rw [S.len] at h
  have full : (S.L.filter fun _ => true) = S.L := List.filter_eq_self.mpr (fun _ _ => rfl)
  have empty : (S.L.filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  have ident : (fun x => p x) = p := rfl
  simp [size,pts,field,List.filter_map,Function.comp_def,retained,full,empty,ident,S.len]
  omega

/-- A pair of parallel cosets in a finite ambient space. The parameter
map has disjoint, injective translates and sends subtraction to subtraction.
No separation property of the common direction is required. -/
def Forces (M a b : Nat) : Prop :=
  ∀ (X I : Type), (∃ l : List I, ∀ i, i ∈ l) →
    ∀ (L : List X), L.length = M → L.Nodup → (∀ x, x ∈ L) →
    ∀ (op : X → X → X) (v : X → Word I) (g : Bool → Word I),
      (∀ x y i, v (op x y) i = v x i - v y i) →
      (∀ x, (L.map (op x)).Perm L) → (∀ x, (L.map (fun t => op t x)).Perm L) →
      (∀ c x d y, word g v c x = word g v d y → c = d ∧ x = y) →
      ∀ keep, size L keep false = a → size L keep true = b →
      Good g v keep → Good g v (fun _ _ => true)

theorem upper (M a b : Nat) (bound : 2*M < 2*a+b) : Forces M a b := by
  intro X I _ L len _ _ op v g lin left right _ keep ha hb good
  apply completion g v L op lin left right keep good
  · exact (show ∀ c : Bool, ∃ d, c ≠ d by decide)
  · intro c d ne
    cases c <;> cases d <;> first | exact False.elim (ne rfl) | omega

include S in
theorem selected_profile (a b : Nat) (order : b ≤ a) (hi : a ≤ 3*m) (small : 2*a+b ≤ 2*(3*m)) :
    ∃ keep, size (pts S) keep false = a ∧ size (pts S) keep true = b ∧ Good (f S) (u S) keep := by
  let s := min m (3*m-a)
  have h : s ≤ (S.L.filter fun _ => true).length := by
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),S.len]
    exact Nat.min_le_left _ _
  obtain ⟨p,hp,_⟩ := thin S.L S.nd _ _ h
  obtain ⟨l,r⟩ := kept_counts S p
  change ((pts S).filter (retained S p false)).length + _ = _ at l
  change ((pts S).filter (retained S p true)).length = _ at r
  have low : a ≤ ((pts S).filter (retained S p false)).length := by unfold s at hp; omega
  have high : b ≤ ((pts S).filter (retained S p true)).length := by unfold s at hp; omega
  obtain ⟨pa,ha,suba⟩ := thin (pts S) (nodup S) _ _ low
  obtain ⟨pb,hb,subb⟩ := thin (pts S) (nodup S) _ _ high
  let keep : Bool → Pt S → Bool := fun c => if c then pb else pa
  have sub (c : Bool) (x : Pt S) : keep c x → retained S p c x := by
    cases c
    · exact suba x
    · exact subb x
  have good : Good (f S) (u S) keep := by
    intro c x d y e z hx hy hz
    exact selected S p c x d y e z (sub _ _ hx) (sub _ _ hy) (sub _ _ hz)
  exact ⟨keep,ha,hb,good⟩

include S in
theorem counterexample (a b : Nat) (order : b ≤ a) (hi : a ≤ 3*m) (small : 2*a+b ≤ 2*(3*m)) :
    ¬Forces (3*m) a b := by
  obtain ⟨keep,ha,hb,good⟩ := selected_profile S a b order hi small
  intro force
  let D := step S
  exact fail S (force D.X D.I D.fin D.L D.len D.nd D.all D.op D.u (f S)
    D.lin D.left D.right (inject S) keep ha hb good)

/-- The exact two-coset criterion in every positive dimension, allowing arbitrary finite length. -/
theorem exact_threshold (k a b : Nat) (order : b ≤ a) (hi : a ≤ 3^(k+1)) :
    Forces (3^(k+1)) a b ↔ 2*(3^(k+1)) < 2*a+b := by
  rw [Nat.pow_succ,Nat.mul_comm (3^k) 3] at hi ⊢
  constructor
  · intro force
    exact Nat.lt_of_not_ge (fun h => counterexample (tower k) a b order hi h force)
  exact upper _ _ _

end TernaryDensity.Tower

#print axioms TernaryDensity.Tower.upper
#print axioms TernaryDensity.Tower.counterexample
#print axioms TernaryDensity.Tower.exact_threshold
