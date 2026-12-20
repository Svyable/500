module

public import Spider.Obstruction

@[expose] public section

namespace Mixed

/-- Enumerate the legs consecutively after vertex zero. The first vertex of
each leg attaches to zero. All other vertices attach to their predecessor. -/
def begins : List Nat → Nat → Bool
  | [], _ => false
  | n::ns, i => if i≤n then i==1 else begins ns (i-n)

def edge (ns : List Nat) (f : Lab) (i : Nat) :=
  dist (f (if begins ns i then 0 else i-1)) (f i)

def Graceful (ns : List Nat) (f : Lab) :=
  (∀ i, i≤ns.sum → f i≤ns.sum) ∧
  (∀ i j, i≤ns.sum → j≤ns.sum → f i=f j → i=j) ∧
  (∀ i j, 0<i → 0<j → i≤ns.sum → j≤ns.sum → edge ns f i=edge ns f j → i=j)

def ZeroRotatable (ns : List Nat) :=
  ∀ d, d≤ns.sum → ∃ f, Graceful ns f ∧ f d=0

def UnequalSpider (ns : List Nat) :=
  3≤ns.length ∧ (∀ x ∈ ns, 0<x) ∧ ∃ x ∈ ns, ∃ y ∈ ns, x≠y

theorem noFirst : ¬ ∃ f, Graceful [3,1,1] f ∧ f 1=0 := by
  rintro ⟨f,⟨b,u,w⟩,z⟩
  have e (i) (lo : 0<i) (hi : i≤5) : weight 3 1 f i=edge [3,1,1] f i := by
    have : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
  apply smallestWitness
  refine ⟨f,⟨b,u,?_⟩,z⟩
  intro i j pi pj hi hj eq
  rw [e i pi hi,e j pj hj] at eq
  exact w i j pi pj hi hj eq

theorem notAllSpiders : ¬ ∀ ns, UnequalSpider ns → ZeroRotatable ns := by
  intro h
  have ok : UnequalSpider [3,1,1] :=
    ⟨by decide,by simp,3,by simp,1,by simp,by decide⟩
  exact noFirst (h _ ok 1 (by decide))

def Small (ns : List Nat) (f : Lab) :=
  (∀ i : Fin 5, f i≤4) ∧
  (∀ i j : Fin 5, f i=f j → i=j) ∧
  (∀ i j : Fin 5, 0<i.val → 0<j.val → edge ns f i=edge ns f j → i=j)
instance (ns f) : Decidable (Small ns f) := by unfold Small; infer_instance

theorem smallSound {ns : List Nat} {f} (s : ns.sum=4) (h : Small ns f) : Graceful ns f := by
  unfold Graceful
  rw [s]
  exact ⟨fun i hi => h.1 ⟨i,by omega⟩,fun i j hi hj q =>
    congrArg Fin.val (h.2.1 ⟨i,by omega⟩ ⟨j,by omega⟩ q),fun i j pi pj hi hj q =>
    congrArg Fin.val (h.2.2 ⟨i,by omega⟩ ⟨j,by omega⟩ pi pj q)⟩

theorem smaller (ns : List Nat) (h : UnequalSpider ns) (s : ns.sum<5) :
    ZeroRotatable ns := by
  have ge (xs : List Nat) (p : ∀ x ∈ xs, 0<x) : xs.length≤xs.sum := by
    induction xs with
    | nil => decide
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at p
      have := ih p.2
      simp only [List.length_cons,List.sum_cons]; omega
  obtain ⟨len,pos,dif⟩ := h
  have types : ns=[2,1,1] ∨ ns=[1,2,1] ∨ ns=[1,1,2] := by
    match ns with
    | [] | [_] | [_,_] => simp at len
    | x::y::z::u::xs =>
      simp only [List.forall_mem_cons] at pos
      have := ge xs pos.2.2.2.2
      simp only [List.sum_cons] at s
      have e : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      have : x=1 ∧ y=1 ∧ z=1 ∧ u=1 := by omega
      obtain ⟨rfl,rfl,rfl,rfl⟩ := this
      simp at dif
    | [x,y,z] =>
      simp only [List.forall_mem_cons] at pos
      simp only [List.sum_cons,List.sum_nil] at s
      by_cases t : x=1 ∧ y=1 ∧ z=1
      · obtain ⟨rfl,rfl,rfl⟩ := t; simp at dif
      simp; omega
  intro d hd
  have t : ns.sum=4 := by rcases types with rfl|rfl|rfl <;> decide
  have v : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases types with rfl|rfl|rfl <;> rcases v with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,smallSound (f:=fun j => [0, 2, 1, 3, 4][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [3, 0, 4, 1, 2][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [1, 4, 0, 2, 3][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [4, 2, 3, 0, 1][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [4, 2, 3, 1, 0][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [0, 1, 4, 2, 3][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [4, 0, 2, 3, 1][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [3, 1, 0, 4, 2][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [1, 2, 4, 0, 3][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [4, 1, 2, 3, 0][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [0, 1, 3, 4, 2][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [4, 0, 1, 2, 3][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [4, 1, 0, 2, 3][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [3, 1, 2, 0, 4][j]!) t (by decide +kernel),rfl⟩
  · exact ⟨_,smallSound (f:=fun j => [1, 2, 3, 4, 0][j]!) t (by decide +kernel),rfl⟩
