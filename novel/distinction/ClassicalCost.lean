import Init
set_option autoImplicit false
namespace Distinction.ClassicalCost
variable {k : Nat} {X : Type}

-- E is the positive transition support. Survival rules out empty rows.
def Reach (E : X → X → Prop) (x : X) : Nat → X → Prop
  | 0, y => x = y
  | n+1, y => ∃ z, E x z ∧ Reach E z n y

theorem survives (E : X → X → Prop) (live : ∀ x, ∃ y, E x y) (x : X) (n : Nat) :
    ∃ y, Reach E x n y := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨y,e⟩ := live x
    obtain ⟨z,h⟩ := ih y
    exact ⟨z,y,e,h⟩

def Exact (E : X → X → Prop) (seed : Fin k → X) (n : Nat) :=
  ∀ a b y, Reach E (seed a) n y → Reach E (seed b) n y → a = b

theorem separate (E : X → X → Prop) (seed : Fin k → X)
    (live : ∀ x, ∃ y, E x y) (n : Nat) (dec : Exact E seed (n+1))
    (a b : Fin k) (y : X) (u : E (seed a) y) (v : E (seed b) y) : a = b := by
  obtain ⟨z,h⟩ := survives E live y n
  exact dec a b z ⟨y,u,h⟩ ⟨y,v,h⟩

def Symmetric (E : X → X → Prop) (seed : Fin k → X) :=
  ∀ a b, ∃ g : X → X, g (seed a) = seed b ∧
    (∀ x y, E x y → E (g x) (g y)) ∧ (∀ x c, g x = seed c → ∃ d, x = seed d)

private theorem maximum (s : Fin k → Rat) (hk : 0 < k) : ∃ a, ∀ b, s b ≤ s a := by
  have aux (l : List (Fin k)) : ∃ a, ∀ b ∈ l, s b ≤ s a := by
    induction l with
    | nil => exact ⟨⟨0,hk⟩,by simp⟩
    | cons x l ih =>
      obtain ⟨y,hy⟩ := ih
      by_cases e : s x ≤ s y
      · exact ⟨y,by simpa using And.intro e hy⟩
      · refine ⟨x,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with eq|h
        · subst b; grind
        · have := hy b h
          grind
  obtain ⟨a,h⟩ := aux (List.finRange k)
  exact ⟨a,fun b => h b (List.mem_finRange _)⟩

-- Positive expected gain implies the weaker premise of one improving edge.
theorem doubling (hk : 0 < k) (E : X → X → Prop) (seed : Fin k → X)
    (live : ∀ x, ∃ y, E x y) (n : Nat) (dec : Exact E seed (n+1))
    (sy : Symmetric E seed) (s : X → Rat)
    (gain : ∀ a, ∃ y, E (seed a) y ∧ s (seed a) < s y)
    (l : List X) (cover : ∀ x, x ∈ l) : k+k ≤ l.length := by
  obtain ⟨a,top⟩ := maximum (fun i => s (seed i)) hk
  obtain ⟨y,edge,lt⟩ := gain a
  have fresh (b : Fin k) : ∃ z, E (seed b) z ∧ ∀ c, z ≠ seed c := by
    obtain ⟨g,ab,maps,back⟩ := sy a b
    refine ⟨g y,ab ▸ maps _ _ edge,?_⟩
    intro c eq
    obtain ⟨d,ed⟩ := back y c eq
    have h : s (seed d) ≤ s (seed a) := top d
    rw [ed] at lt
    grind
  let out := fun b => Classical.choose (fresh b)
  have spec (b) : E (seed b) (out b) ∧ ∀ c, out b ≠ seed c := Classical.choose_spec (fresh b)
  have inj (b c : Fin k) (eq : seed b = seed c) : b = c :=
    separate E seed live n dec b c (out b) (spec b).1 (eq ▸ (spec b).1)
  have inj' (b c : Fin k) (eq : out b = out c) : b = c :=
    separate E seed live n dec b c (out c) (eq ▸ (spec b).1) (spec c).1
  have nd : (((List.finRange k).map out) ++ ((List.finRange k).map seed)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun ne e => ne (inj' _ _ e))
      (List.nodup_finRange k)),List.pairwise_map.mpr (List.Pairwise.imp
        (fun ne e => ne (inj _ _ e)) (List.nodup_finRange k)),?_⟩
    intro x hx z hz
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    exact (spec b).2 c
  simpa using nd.length_le_of_subset (l₂ := l) (fun {_} _ => cover _)

-- Each label owns two states. From low, flip a fair coin to advance.
-- High is absorbing. Low probabilities evolve by this recurrence.
def low : Nat → Rat
  | 0 => 1
  | n+1 => low n / 2

theorem rising_forever (n : Nat) :
    0 < low n ∧ low n ≤ 1 ∧ 1-low n < 1-low (n+1) := by
  have h : 0 < low n ∧ low n ≤ 1 := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [low]; grind
  rw [low]
  grind

def edge (x y : Fin k × Bool) := x.1 = y.1 ∧ (x.2 = true → y.2 = true)

theorem fixed_label (n : Nat) (x y : Fin k × Bool) (h : Reach edge x n y) : x.1 = y.1 := by
  induction n generalizing x with
  | zero => exact congrArg Prod.fst h
  | succ n ih =>
    obtain ⟨z,e,h⟩ := h
    exact e.1.trans (ih z h)

theorem readable (k n : Nat) : Exact edge (fun a : Fin k => (a,false)) n := by
  intro a b y p q
  exact (fixed_label _ _ _ p).trans (fixed_label _ _ _ q).symm

theorem symmetric (k : Nat) : Symmetric edge (fun a : Fin k => (a,false)) := by
  intro a b
  let f := fun c => if c = a then b else if c = b then a else c
  refine ⟨fun x => (f x.1,x.2),by simp [f],?_,?_⟩
  · intro x y e
    exact ⟨congrArg f e.1,e.2⟩
  · intro x c h
    exact ⟨x.1,Prod.ext rfl (show x.2 = false from congrArg Prod.snd h)⟩
end Distinction.ClassicalCost

namespace Distinction.ClassicalCost
variable {k : Nat}
def coin (x y : Fin k × Bool) : Rat :=
  if x.1 = y.1 then (if x.2 then (if y.2 then 1 else 0) else 1/2) else 0

theorem support (x y : Fin k × Bool) : 0 < coin x y ↔ edge x y := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  by_cases e : a = b
  · subst b; cases i <;> cases j <;> simp only [coin,edge] <;> grind
  · simp [coin,edge,e]

theorem two_rows (a : Fin k) (b : Bool) :
    coin (a,b) (a,false) + coin (a,b) (a,true) = 1 ∧
    0 ≤ coin (a,b) (a,false) ∧ 0 ≤ coin (a,b) (a,true) := by
  cases b <;> simp [coin] <;> grind

theorem update (a : Fin k) (n : Nat) :
    low (n+1) = low n * coin (a,false) (a,false) +
      (1-low n) * coin (a,true) (a,false) ∧
    1-low (n+1) = low n * coin (a,false) (a,true) +
      (1-low n) * coin (a,true) (a,true) := by
  rw [low]
  simp [coin]
  grind
end Distinction.ClassicalCost
