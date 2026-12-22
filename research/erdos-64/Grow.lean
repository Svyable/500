import Roots
namespace Grow
open Eight
variable {n : Nat} {G : Graph n}

structure State where
  even : Nat
  odd : Nat
  mask : Nat

def size (s : State) (b : Nat) := if b = 0 then s.even else s.odd
def Old (s : State) (i : Nat) := i / 2 < size s (i%2)
instance (s : State) (i : Nat) : Decidable (Old s i) := inferInstanceAs (Decidable (_ < _))
def edge (s : State) (i j : Nat) := s.mask.testBit (128*i+j)
def link (s : State) (i j : Nat) : State :=
  { s with mask := s.mask ||| 2^(128*i+j) ||| 2^(128*j+i) }
def fresh (s : State) (b : Nat) := 2*size s b+b
def grow (s : State) (b : Nat) : State :=
  if b = 0 then {s with even := s.even+1} else {s with odd := s.odd+1}

def colour (c : Bool) (i : Nat) := if i%2=0 then c else !c

structure Realizes (G : Graph n) (s : State) (p : Nat → V n) (c : Bool) : Prop where
  inj : ∀ i j, Old s i → Old s j → p i = p j → i = j
  side : ∀ i, Old s i → (p i).1 = colour c i
  adj : ∀ i j, j < 128 → edge s i j = true → Old s i ∧ Old s j ∧ G.E (p i) (p j)

variable {s : State} {p : Nat → V n} {c : Bool} {b i j : Nat}

theorem Realizes.bound (r : Realizes G s p c) (hb : b < 2) : size s b ≤ n := by
  let f := fun i => (p (2*i+b)).2
  have old (i) (h : i < size s b) : Old s (2*i+b) := by
    unfold Old;rw [show (2*i+b)%2=b by omega];omega
  have d : ((List.range (size s b)).map f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    simp only [List.length_map,List.length_range] at hi hj
    intro eq
    have h := r.inj _ _ (old i hi) (old j hj) (Prod.ext (by
      rw [r.side _ (old i hi),r.side _ (old j hj)]
      unfold colour
      rw [show (2*i+b)%2=b by omega,show (2*j+b)%2=b by omega]) eq)
    omega
  have := d.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa using this

theorem Realizes.linked (r : Realizes G s p c) (cap : n ≤ 50)
    (oi : Old s i) (oj : Old s j) (e : G.E (p i) (p j)) : Realizes G (link s i j) p c := by
  refine ⟨r.inj,r.side,?_⟩
  intro a b v h
  have lt (t) (o : Old s t) : t < 128 := by
    have := r.bound (b:=t%2) (by omega)
    unfold Old at o
    omega
  have t := lt i oi
  have u := lt j oj
  simp only [edge,link,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|h
  · exact r.adj _ _ v h
  · rw [show a=i by omega,show b=j by omega];exact ⟨oi,oj,e⟩
  · rw [show a=j by omega,show b=i by omega];exact ⟨oj,oi,G.symm e⟩

theorem added (s : State) (hb : b < 2) (i : Nat) :
    Old (grow s b) i ↔ i = fresh s b ∨ Old s i := by
  unfold Old grow fresh size
  split <;> split <;> simp <;> omega

theorem Realizes.extend (r : Realizes G s p c) (hb : b < 2) {y : V n}
    (col : y.1 = colour c b) (new : ∀ i, Old s i → p i ≠ y) :
    ∃ q, Realizes G (grow s b) q c ∧ q (fresh s b) = y ∧ ∀ i, Old s i → q i = p i := by
  let a := fresh s b
  let q := fun i => if i = a then y else p i
  have back (i) (hi : Old s i) : q i = p i := by
    have ne : i ≠ a := by
      intro eq
      subst i
      unfold Old at hi
      rw [show a%2=b by unfold a fresh;omega] at hi
      unfold a fresh at hi
      omega
    exact ite_eq_right ne
  have qa : q (fresh s b) = y := ite_eq_left rfl
  refine ⟨q,⟨?_,?_,?_⟩,qa,back⟩
  · intro i j hi hj eq
    rw [added s hb] at hi hj
    rcases hi with rfl|hi <;> rcases hj with rfl|hj
    · rfl
    · rw [qa,back j hj] at eq;exact False.elim (new j hj eq.symm)
    · rw [qa,back i hi] at eq;exact False.elim (new i hi eq)
    rw [back i hi,back j hj] at eq
    exact r.inj _ _ hi hj eq
  · intro i hi
    rcases (added s hb i).mp hi with rfl|hi
    · rw [qa,col];unfold colour fresh;rw [show (2*size s b+b)%2=b%2 by omega]
    rw [back i hi];exact r.side _ hi
  · intro i j hj e
    -- Only edges between old vertices may be stored.
    have same : edge (grow s b) i j = edge s i j := by unfold grow;split <;> rfl
    rw [same] at e
    obtain ⟨a,d,h⟩ := r.adj _ _ hj e
    rw [back i a,back j d]
    exact ⟨(added s hb i).mpr (.inr a),(added s hb j).mpr (.inr d),h⟩

def other (i : Nat) := 1-i%2

theorem neighbour (r : Realizes G s p c) (cap : n ≤ 50) (oi : Old s i)
    (a d : Nat) :
    (∃ j, Old s j ∧ j%2 = other i ∧ j ≠ a ∧ j ≠ d ∧ Realizes G (link s i j) p c) ∨
    (size s (other i) < n ∧ ∃ q, Realizes G (link (grow s (other i)) i (fresh s (other i))) q c) := by
  have hb : other i < 2 := by unfold other; omega
  obtain ⟨u,e,ua,ub⟩ := third (G.adj (p i) 0) (p a)
  obtain ⟨y,ey,ya,yd⟩ : ∃ y, G.E (p i) y ∧ y ≠ p a ∧ y ≠ p d := by
    by_cases h : G.start (p i) 0 = p a
    · rw [← h];exact third (G.adj (p i) 0) (p d)
    by_cases f : G.start (p i) 0 = p d
    · exact ⟨u,e,by grind,by grind⟩
    exact ⟨_,G.adj _ _,h,f⟩
  have col : y.1 = colour c (other i) := by
    rw [G.side ey,r.side _ oi]
    unfold colour other
    split <;> split <;> first | omega | simp
  by_cases h : ∃ j, Old s j ∧ p j = y
  · obtain ⟨j,oj,hj⟩ := h
    have t := (r.side _ oj).symm.trans ((congrArg Prod.fst hj).trans col)
    have par : j%2 = other i := by
      unfold colour at t
      cases c <;> split at t <;> split at t <;> first | contradiction | omega
    exact .inl ⟨j,oj,par,fun eq => ya (hj.symm.trans (congrArg p eq)),
      fun eq => yd (hj.symm.trans (congrArg p eq)),r.linked cap oi oj (by rwa [hj])⟩
  obtain ⟨q,R,t,w⟩ := r.extend hb col (fun j oj eq => h ⟨j,oj,eq⟩)
  have le := R.bound hb
  have lt : size s (other i) < n := by
    unfold grow at le; unfold size at le ⊢
    split at le <;> simp [*] at le ⊢ <;> omega
  exact .inr ⟨lt,q,R.linked cap ((added s hb i).mpr (.inr oi))
    ((added s hb _).mpr (.inl rfl)) (by rw [t,w i oi];exact ey)⟩
