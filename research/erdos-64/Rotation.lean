import Init

/-! Longest paths for the unrestricted minimum-degree problem.
Lengths of paths and cycles in this file count vertices. -/
namespace Rotation

structure Graph (n : Nat) where
  E : Fin n → Fin n → Prop
  symm : ∀ {x y}, E x y → E y x
  loopless : ∀ x, ¬ E x x
  degree : ∀ x a b, ∃ y, E x y ∧ y ≠ a ∧ y ≠ b

variable {n : Nat} {G : Graph n} {p : Nat → Fin n} {m k : Nat}

structure Path (G : Graph n) (p : Nat → Fin n) (m : Nat) : Prop where
  adj : ∀ i, i+1 < m → G.E (p i) (p (i+1))
  inj : ∀ i j, i < j → j < m → p i ≠ p j

def Cycle (G : Graph n) (k : Nat) := 3 ≤ k ∧
  ∃ p, Path G p k ∧ G.E (p 0) (p (k-1))

def Longest (G : Graph n) (m : Nat) := ∀ q l, Path G q l → l ≤ m

def Span (G : Graph n) (m k : Nat) :=
  k ≤ m ∧ 2 ≤ k ∧ ∃ p, Path G p m ∧ G.E (p 0) (p (k-1))

theorem maxExists (P : Nat → Prop) (b : Nat) (e : ∃ i, i ≤ b ∧ P i) :
    ∃ i, i ≤ b ∧ P i ∧ ∀ j, j ≤ b → P j → j ≤ i := by
  induction b with
  | zero =>
    obtain ⟨i,h,t⟩ := e
    exact ⟨i,h,t,by intros; omega⟩
  | succ b ih =>
    by_cases h : P (b+1)
    · exact ⟨_,Nat.le_refl _,h,fun _ hj _ => hj⟩
    obtain ⟨i,hi,t⟩ := e
    have small (j) (a : j ≤ b+1) (u : P j) : j ≤ b := by
      have : j ≠ b+1 := fun eq => h (eq ▸ u)
      omega
    obtain ⟨l,hl,s,z⟩ := ih ⟨i,small i hi t,t⟩
    exact ⟨l,by omega,s,fun j a u => z j (small j a u) u⟩

theorem Path.bound (w : Path G p m) : m ≤ n := by
  have d : ((List.range m).map p).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    exact w.inj _ _ lt (by simpa using hj)
  have := d.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa using this

theorem longest (G : Graph n) (hn : 0 < n) :
    ∃ m k, Longest G m ∧ Span G m k ∧ ∀ j, Span G m j → j ≤ k := by
  let x : Fin n := ⟨0,hn⟩
  obtain ⟨y,e,ne,_⟩ := G.degree x x x
  have w : Path G (fun i => if i=0 then x else y) 2 := by
    constructor
    · intro i hi;rw [show i=0 by omega];exact e
    · intro i j h l;rw [show i=0 by omega,show j=1 by omega];exact ne.symm
  obtain ⟨m,_,⟨p,t⟩,h⟩ := maxExists (fun l => ∃ q, Path G q l) n ⟨2,w.bound,_,w⟩
  have u := h 2 w.bound ⟨_,w⟩
  have s : Span G m 2 := ⟨u,by decide,p,t,t.adj 0 (by omega)⟩
  obtain ⟨k,_,d,f⟩ := maxExists (Span G m) m ⟨2,u,s⟩
  exact ⟨m,k,fun q l r => h l r.bound ⟨q,r⟩,d,fun j r => f j r.1 r⟩

structure Cap (G : Graph n) (m k : Nat) (bad : List Nat) : Prop where
  longest : Longest G m
  span : Span G m k
  top : ∀ j, Span G m j → j ≤ k
  forbid : ∀ j ∈ bad, ¬ Cycle G j

variable {bad : List Nat}

theorem Cap.closed (h : Cap G m k bad) (w : Path G p m) {y} (e : G.E (p 0) y) :
    ∃ i, i < k ∧ p i = y := by
  by_cases a : ∃ i, i < m ∧ p i = y
  · obtain ⟨i,r,t⟩ := a
    have pos : i ≠ 0 := by intro b;subst i;rw [← t] at e;exact G.loopless _ e
    have b := h.top (i+1) ⟨r,by omega,p,w,by simpa [t]⟩
    exact ⟨i,by omega,t⟩
  let q : Nat → Fin n := fun i => match i with | 0 => y | j+1 => p j
  have w' : Path G q (m+1) := by
    constructor
    · intro i hi
      cases i with
      | zero => exact G.symm e
      | succ i => exact w.adj i (by omega)
    · intro i j lt hj
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact fun z => a ⟨j,by omega,z.symm⟩
        | succ i => exact w.inj i j (by omega) (by omega)
  have := h.longest _ _ w'
  omega

abbrev Edges := Nat → Nat → Bool
def index (l : List Nat) (i : Nat) := l.getD i 0

def valid (k : Nat) (E : Edges) (l : List Nat) : Bool :=
  decide l.Nodup && l.all (fun x => x < k) &&
    (List.range (l.length-1)).all (fun i => E (index l i) (index l (i+1)))

def Model (G : Graph n) (p : Nat → Fin n) (E : Edges) :=
  ∀ i j, E i j = true → G.E (p i) (p j)

theorem index_eq {l : List Nat} {i} (h : i < l.length) : index l i = l[i] := by
  simp [index,List.getD,List.getElem?_eq_getElem h]

theorem liftPath {E : Edges} {l} (w : Path G p m) (le : k ≤ m) (t : Model G p E)
    (a : valid k E l = true) : Path G (fun i => p (index l i)) l.length ∧
      ∀ i, i < l.length → index l i < k := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at a
  have lt (i) (hi : i < l.length) : index l i < k := by
    rw [index_eq hi];exact a.1.2 _ (List.getElem_mem hi)
  refine ⟨⟨fun i hi => t _ _ (a.2 i (by omega)),?_⟩,lt⟩
  intro i j ij hj
  have hi : i < l.length := by omega
  have u := lt i hi
  have v := lt j hj
  have ne : index l i ≠ index l j := by
    rw [index_eq hi,index_eq hj]
    exact List.pairwise_iff_getElem.mp a.1.1 i j hi hj ij
  by_cases r : index l i < index l j
  · exact w.inj _ _ r (by omega)
  exact (w.inj _ _ (by omega : index l j < index l i) (by omega)).symm

theorem reorder {E : Edges} {l} (w : Path G p m) (le : k ≤ m) (t : Model G p E)
    (a : valid k E l = true) (len : l.length = k) (last : index l (k-1) = k-1) :
    Path G (fun i => if i < k then p (index l i) else p i) m := by
  obtain ⟨s,b⟩ := liftPath w le t a
  constructor
  · intro i hi
    by_cases d : i+1 < k
    · rw [ite_eq_left (by omega),ite_eq_left d]
      exact s.adj i (by omega)
    rw [ite_eq_right d]
    by_cases f : i < k
    · have r : index l i = i := by rw [show i=k-1 by omega,last]
      rw [ite_eq_left f,r];exact w.adj i hi
    rw [ite_eq_right f];exact w.adj i hi
  · intro i j h hj
    by_cases d : j < k
    · rw [ite_eq_left (by omega),ite_eq_left d]; exact s.inj i j h (by omega)
    rw [ite_eq_right d]
    by_cases f : i < k
    · rw [ite_eq_left f]
      exact w.inj _ j (by have := b i (by omega);omega) hj
    rw [ite_eq_right f];exact w.inj i j h hj

inductive Cert where
  | cycle (l : List Nat)
  | pivot (l : List Nat) (a b : Nat) (children : List Cert)

def add (E : Edges) (x y : Nat) : Edges :=
  fun i j => (i == x && j == y) || (i == y && j == x) || E i j

def verify (bad : List Nat) (k : Nat) : Nat → Edges → Cert → Bool
  | 0, _, _ => false
  | _+1, E, .cycle l =>
    (decide (3 ≤ l.length) && decide (l.length ∈ bad)) && valid k E l && E (index l 0) (index l (l.length-1))
  | f+1, E, .pivot l a b cs =>
    let x := index l 0
    l.length == k && index l (k-1) == k-1 && valid k E l &&
      (List.range k).all fun j => j == x || j == a || j == b ||
        verify bad k f (add E x j) (cs.getD j (.cycle []))

theorem sound (h : Cap G m k bad) (w : Path G p m) (f : Nat) (E : Edges) (c : Cert)
    (t : Model G p E) (ok : verify bad k f E c = true) : False := by
  induction f generalizing E c with
  | zero => contradiction
  | succ f ih =>
    cases c with
    | cycle l =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact h.forbid l.length ok.1.1.2
        ⟨ok.1.1.1,_,(liftPath w h.span.1 t ok.1.2).1,t _ _ ok.2⟩
    | pivot l a b cs =>
      simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
      have s := reorder w h.span.1 t ok.1.2 ok.1.1.1 ok.1.1.2
      let x := index l 0
      obtain ⟨y,e,ya,yb⟩ := G.degree (p x) (p a) (p b)
      have pos : 0 < k := Nat.lt_of_lt_of_le (by decide) h.span.2.1
      obtain ⟨i,r,u⟩ := h.closed s (y:=y) (by rw [ite_eq_left pos];exact e)
      rw [ite_eq_left r] at u
      let j := index l i
      have lt : j < k := (liftPath w h.span.1 t ok.1.2).2 i (by omega)
      have edge : G.E (p x) (p j) := by change p j = y at u; rwa [u]
      have a' : j ≠ a := fun z => ya (u.symm.trans (congrArg p z))
      have b' : j ≠ b := fun z => yb (u.symm.trans (congrArg p z))
      have x' : j ≠ x := fun z => G.loopless _ (z ▸ edge : G.E (p x) (p x))
      have d := ok.2 j lt
      simp only [Bool.or_eq_true,beq_iff_eq,show index l 0 = x from rfl,x',a',b',false_or] at d
      apply ih _ _ _ d
      intro v z r
      simp only [add,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at r
      rcases r with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|r)
      · exact edge
      · exact G.symm edge
      exact t _ _ r

def ring (k : Nat) := add (fun i j => (i+1 == j || j+1 == i) && i < k && j < k) 0 (k-1)

theorem reject (h : Cap G m k bad) (f : Nat) (c : Cert) (ok : verify bad k f (ring k) c = true) :
    False := by
  obtain ⟨le,_,p,w,e⟩ := h.span
  apply sound h w f _ c _ ok
  intro i j t
  simp only [ring,add,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  rcases t with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨⟨d|d,_⟩,_⟩)
  · exact e
  · exact G.symm e
  · subst j;exact w.adj i (by omega)
  · subst i;exact G.symm (w.adj j (by omega))
end Rotation
