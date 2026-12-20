module

public import Init

@[expose] public section

namespace Mixed

/-- Vertices 0..a form a path starting at the hub 0. The remaining k
blocks of n vertices are paths attached at 0, ordered by increasing depth.
Every nonzero vertex indexes its incoming edge. -/
def parent (a n x : Nat) :=
  if x ≤ a then x-1 else if (x-a-1)%n = 0 then 0 else x-1

def dist (x y : Nat) := x-y+(y-x)
abbrev Lab := Nat → Nat
def weight (a n : Nat) (f : Lab) (x : Nat) := dist (f (parent a n x)) (f x)

structure Grace (a k n : Nat) (f : Lab) : Prop where
  bound : ∀ x, x ≤ a+k*n → f x ≤ a+k*n
  inj : ∀ x y, x ≤ a+k*n → y ≤ a+k*n → f x = f y → x=y
  diff : ∀ x y, 0<x → 0<y → x ≤ a+k*n → y ≤ a+k*n →
    weight a n f x = weight a n f y → x=y

def Hit (a k n d : Nat) := ∃ f, Grace a k n f ∧ f d=0
def Rotates (a k n : Nat) := ∀ d, d ≤ a+k*n → Hit a k n d
def AllMixed := ∀ a k n, 0<a → 2≤k → 0<n → a≠n → Rotates a k n

theorem onto {q : Nat} {f : Lab} (b : ∀ x, x≤q → f x≤q)
    (u : ∀ x y, x≤q → y≤q → f x=f y → x=y) (z) (hz : z≤q) :
    ∃ x, x≤q ∧ f x=z := by
  let l := (List.range (q+1)).map f
  have nd : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro a c ha hc ne eq
    simp only [List.mem_range] at ha hc
    exact ne (u a c (by omega) (by omega) eq)
  by_cases h : z ∈ l
  · obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact ⟨x, Nat.le_of_lt_succ (List.mem_range.mp hx),e⟩
  have sub : z::l ⊆ List.range (q+1) := by
    intro y hy
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hy with rfl|t
    · omega
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp t
    exact Nat.lt_succ_of_le (b _ (Nat.le_of_lt_succ (List.mem_range.mp hx)))
  have := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset sub
  simp [l] at this
  omega

theorem Grace.full {a k n f} (g : Grace a k n f) :
    (∀ x, x≤a+k*n → ∃ i, i≤a+k*n ∧ f i=x) ∧
    (∀ x, 0<x → x≤a+k*n → ∃ i, 0<i ∧ i≤a+k*n ∧ weight a n f i=x) := by
  have nz (x) (hx : 0<x) (t : x≤a+k*n) : weight a n f x ≠ 0 := by
    have p : parent a n x < x := by unfold parent; split <;> (try split) <;> omega
    intro e
    unfold weight dist at e
    have := g.inj (parent a n x) x (by omega) t (by omega)
    omega
  refine ⟨onto g.bound g.inj, ?_⟩
  intro x pos hx
  have b (i) (hi : i≤a+k*n) : weight a n f i ≤ a+k*n := by
    have t := g.bound i hi
    have u := g.bound (parent a n i) (by unfold parent; split <;> (try split) <;> omega)
    unfold weight dist; omega
  have w : weight a n f 0=0 := by simp [weight,parent,dist]
  have u (i j) (hi : i≤a+k*n) (hj : j≤a+k*n) (e : weight a n f i=weight a n f j) : i=j := by
    by_cases s : i=0
    · by_cases t : j=0
      · omega
      subst i; have := nz j (by omega) hj; omega
    by_cases t : j=0
    · subst j; have := nz i (by omega) hi; omega
    exact g.diff i j (by omega) (by omega) hi hj e
  obtain ⟨i,hi,h⟩ := onto b u x hx
  exact ⟨i,by by_cases p : i=0; subst i; omega; omega,hi,h⟩

theorem Grace.complement {a k n f} (g : Grace a k n f) :
    Grace a k n (fun x => a+k*n - f x) := by
  have w (i) (hi : i≤a+k*n) :
      weight a n (fun x => a+k*n - f x) i = weight a n f i := by
    have := g.bound i hi
    have := g.bound (parent a n i) (by unfold parent; split <;> (try split) <;> omega)
    simp only [weight,dist]; omega
  constructor
  · intros; omega
  · intro i j hi hj e
    have := g.bound i hi; have := g.bound j hj
    apply g.inj i j hi hj; omega
  · intro i j pi pj hi hj e
    rw [w i hi,w j hj] at e
    exact g.diff i j pi pj hi hj e
