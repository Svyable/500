module
/-!
# Four maximal families of integer tiles at least period 210

The first Boolean picks shift 70 or 42 and the second picks label 7 or 2.
Each of four distinct tiles has fourteen points. A subfamily admits a common
unique tiling complement with period group 210ℤ precisely when it takes at
most one tile per shift. There are four maximal subfamilies, exceeding the
two prime divisors of 14. See README.md for the companion results.
-/
@[expose] public section
-- Lean 4.36.0, no dependencies beyond Init.
namespace FourCycle

abbrev I := Bool × Bool
def u (a : Bool) : Int := if a then 7 else 2
def s (q : Bool) : Int := if q then 70 else 42
def shift (q a : Bool) (i : Int) := if u a ∣ i then s q else 0
def point (j : I) (i : Int) := 15*i + shift j.1 j.2 i
def inside (i : Int) := 0 ≤ i ∧ i < 14
def Tile (j : I) (x : Int) := ∃ i, inside i ∧ x = point j i

def Tiles (A C : Int → Prop) :=
  ∀ t, ∃ x, (A x ∧ C (t-x)) ∧ ∀ y, A y → C (t-y) → y = x
def Least (C : Int → Prop) :=
  ∀ t : Int, (∀ x, C (x+t) ↔ C x) ↔ 210 ∣ t
def Works (S : I → Prop) := ∃ C, Least C ∧ ∀ j, S j → Tiles (Tile j) C

theorem residue (j : I) (i : Int) : 14 ∣ point j i - i := by
  unfold point shift s
  split <;> (try split) <;> omega

theorem size (j : I) :
    ∃ f : Fin 14 → Int, (∀ i k, f i = f k → i = k) ∧
      ∀ x, Tile j x ↔ ∃ i, x = f i := by
  refine ⟨fun i => point j i.val, ?_, ?_⟩
  · intro i k h
    change point j i.val = point j k.val at h
    have := residue j i.val
    have := residue j k.val
    apply Fin.ext
    omega
  · intro x
    constructor
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      exact ⟨⟨i.toNat,by omega⟩,by simp [Int.toNat_of_nonneg lo]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,⟨by omega,by omega⟩,rfl⟩

private def graph (f : Int → Int) (x : Int) := 14 ∣ x - f x

private theorem decode (q a : Bool) (f : Int → Int)
    (per : ∀ x y, 15 ∣ x-y → f x = f y)
    (inv : ∀ t i, u a ∣ f (t-shift q a i) - f t) :
    Tiles (Tile (q,a)) (graph f) := by
  intro t
  let b := shift q a (t-f t)
  let r := (t-f (t-b)) % 14
  have key (i : Int) (hi : inside i) : graph f (t-point (q,a) i) ↔ i = r := by
    have d := residue (q,a) i
    have eq : f (t-point (q,a) i) = f (t-shift q a i) := by
      apply per
      change 15 ∣ t-(15*i+shift q a i)-(t-shift q a i)
      omega
    have aux (j : Int) (h : 14 ∣ t-f (t-shift q a j)-i) : shift q a i = b := by
      have v := inv t j
      have e : u a ∣ i ↔ u a ∣ t-f t := by
        cases a <;> simp only [u, Bool.false_eq_true, ↓reduceIte] at v ⊢ <;> omega
      unfold b
      simp only [shift,e]
    unfold graph
    rw [eq]
    unfold inside at hi
    constructor
    · intro h
      have e := aux i (by omega)
      rw [e] at h
      unfold r
      omega
    · intro h
      unfold r at h
      have e := aux (t-f t) (by change 14 ∣ t-f (t-b)-i; omega)
      rw [e]
      omega
  have hr : inside r := by unfold inside r; omega
  refine ⟨point (q,a) r,⟨⟨r,hr,rfl⟩,(key r hr).mpr rfl⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩ h
  rw [(key i hi).mp h]

def mark (a b : Bool) (x : Int) : Int :=
  if a = b then (if 15 ∣ x then 0 else u a)
  else (if 3 ∣ x then 0 else u a) + (if 5 ∣ x then 0 else u b)

private theorem periodic (a b : Bool) (x y : Int) (h : 15 ∣ x-y) :
    mark a b x = mark a b y := by
  simp only [mark,show 3 ∣ x ↔ 3 ∣ y by omega,show 5 ∣ x ↔ 5 ∣ y by omega,
    show 15 ∣ x ↔ 15 ∣ y by omega]

private theorem least (a b : Bool) : Least (graph (mark a b)) := by
  have z (x : Int) : 14 ∣ mark a b x ↔ 15 ∣ x := by
    cases a <;> cases b <;> simp [mark,u] <;> (repeat' first | split | omega)
  intro t
  constructor
  · intro h
    have all (n : Nat) : graph (mark a b) (n*t) := by
      induction n with
      | zero => simp [graph,mark]
      | succ n ih =>
        rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
        exact (h _).mpr ih
    have x : 14 ∣ 15*t-mark a b (15*t) := all 15
    have y := (z (15*t)).mpr (by omega)
    have w : 14 ∣ t-mark a b t := by simpa [graph] using all 1
    have := (z t).mp (by omega)
    omega
  · intro h x
    unfold graph
    rw [periodic a b (x+t) x (by omega)]
    omega

theorem pair (a b : Bool) :
    ∃ C, Least C ∧ Tiles (Tile (true,a)) C ∧ Tiles (Tile (false,b)) C := by
  refine ⟨graph (mark a b),least a b,decode _ _ _ (periodic a b) ?_,
    decode _ _ _ (periodic a b) ?_⟩
  all_goals
    intro t i
    cases a <;> cases b <;> simp [mark,shift,u,s] <;> (repeat' first | split | omega)

private theorem collision {A C : Int → Prop} (h : Tiles A C) {t x y : Int}
    (hx : A x) (hy : A y) (cx : C (t-x)) (cy : C (t-y)) : x = y := by
  obtain ⟨_,_,e⟩ := h t
  exact (e _ hx cx).trans (e _ hy cy).symm

private theorem plain (q a : Bool) (i : Int) (hi : inside i) (d : ¬ u a ∣ i) :
    Tile (q,a) (15*i) := ⟨i,hi,by simp [point,shift,d]⟩

private theorem forbid {C : Int → Prop} (q a : Bool) (h : Tiles (Tile (q,a)) C)
    (x : Int) (hx : C x) (i : Int) (hi : inside i) (hy : C (x+s q-15*i)) : u a ∣ i := by
  by_cases d : u a ∣ i
  · exact d
  have h0 : Tile (q,a) (s q) := ⟨0,by unfold inside; decide,by simp [point,shift]⟩
  have e := collision (t := x+s q) h h0 (plain q a i hi d) (by simpa) hy
  cases q <;> simp [s] at e <;> omega

theorem forced {C : Int → Prop} (q : Bool)
    (h : Tiles (Tile (q,true)) C) (k : Tiles (Tile (q,false)) C)
    (x : Int) (hx : C x) : C (x+s q) := by
  obtain ⟨_,⟨⟨i,⟨lo,hi⟩,rfl⟩,hy⟩,_⟩ := h (x+s q+15)
  change C (x+s q+15-(15*i+(if (7:Int) ∣ i then s q else 0))) at hy
  split at hy
  · have e := collision (t := x+30) h (plain q true 2 (by unfold inside; decide) (by decide))
      (plain q true (i+1) (by unfold inside; omega) (by change ¬ (7:Int) ∣ i+1; omega))
      (by rw [show x+30-15*2 = x by omega]; exact hx)
      (by rw [show x+30-15*(i+1) = x+s q+15-(15*i+s q) by omega]; exact hy)
    omega
  · have h' : C (x+s q-15*(i-1)) := by
      rw [show x+s q-15*(i-1) = x+s q+15-(15*i+0) by omega]
      exact hy
    have l : inside (i-1) := by unfold inside; omega
    have d : (7:Int) ∣ i-1 := forbid q true h x hx _ l h'
    have f : (2:Int) ∣ i-1 := forbid q false k x hx _ l h'
    rwa [show x+s q-15*(i-1) = x+s q by omega] at h'

theorem impossible {C : Int → Prop} (q : Bool) (p : Least C)
    (h : Tiles (Tile (q,true)) C) (k : Tiles (Tile (q,false)) C) : False := by
  have step := forced q h k
  have per : ∀ x, C (x+s q) ↔ C x := by
    intro x
    refine ⟨fun hx => ?_,step x⟩
    have three := step _ (step _ hx)
    apply ((p 210).mpr (by decide) x).mp
    cases q
    · rw [show x+210 = x+42+42+42+42+42 by omega]
      exact step _ (step _ three)
    · rw [show x+210 = x+70+70+70 by omega]
      exact three
  have d := (p _).mp per
  cases q <;> simp [s] at d <;> omega

def facet (j i : I) := i.2 = if i.1 then j.1 else j.2
def Sub (S T : I → Prop) := ∀ i, S i → T i
def Maximal (S : I → Prop) :=
  Works S ∧ ∀ T, Works T → Sub S T → Sub T S

theorem pattern (S : I → Prop) : Works S ↔ ∃ j, Sub S (facet j) := by
  classical
  constructor
  · rintro ⟨C,p,h⟩
    have pick (q : Bool) : ∃ a : Bool, ∀ b : Bool, S (q,b) → b = a := by
      by_cases yes : S (q,true)
      · refine ⟨true,fun b hb => ?_⟩
        cases b
        · exact (impossible q p (h _ yes) (h _ hb)).elim
        · rfl
      · refine ⟨false,fun b hb => ?_⟩
        cases b
        · rfl
        · exact (yes hb).elim
    obtain ⟨a,ha⟩ := pick true
    obtain ⟨b,hb⟩ := pick false
    refine ⟨(a,b),?_⟩
    rintro ⟨q,v⟩ hv
    cases q
    · exact hb v hv
    · exact ha v hv
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨C,p,ha,hb⟩ := pair a b
    refine ⟨C,p,?_⟩
    rintro ⟨q,v⟩ hv
    have e : v = if q then a else b := h _ hv
    subst v
    cases q
    · exact hb
    · exact ha

theorem antichain (i j : I) (h : Sub (facet i) (facet j)) : i = j :=
  Prod.ext (h (true,i.1) rfl) (h (false,i.2) rfl)

theorem maximal_iff (S : I → Prop) : Maximal S ↔ ∃ j, S = facet j := by
  have good (j : I) := (pattern (facet j)).mpr ⟨j,fun _ h => h⟩
  constructor
  · rintro ⟨w,m⟩
    obtain ⟨j,h⟩ := (pattern S).mp w
    exact ⟨j,funext fun i => propext ⟨h i,m _ (good j) h i⟩⟩
  · rintro ⟨j,rfl⟩
    refine ⟨good j,fun T w h => ?_⟩
    obtain ⟨k,g⟩ := (pattern T).mp w
    have e := antichain j k (fun i hi => g i (h i hi))
    rwa [e]

def PrimeDivisor (p : Nat) :=
  p ∣ 14 ∧ 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem primes (p : Nat) : PrimeDivisor p ↔ p = 2 ∨ p = 7 := by
  have check (n : Fin 15) :
      (n.val ∣ 14 ∧ 2 ≤ n.val ∧ ∀ d : Fin 15, d.val ∣ n.val → d.val = 1 ∨ d.val = n.val)
        ↔ n.val = 2 ∨ n.val = 7 := by revert n; decide
  constructor
  · rintro ⟨h,l,r⟩
    have := Nat.le_of_dvd (by decide : 0 < 14) h
    exact (check ⟨p,by omega⟩).mp ⟨h,l,fun d => r d.val⟩
  · intro h
    obtain ⟨a,b,c⟩ := (check ⟨p,by omega⟩).mpr h
    refine ⟨a,b,fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < p) hd
    exact c ⟨d,by omega⟩ hd

/-- The maximal families cannot be assigned distinct prime divisors of 14. -/
theorem counterexample :
    (∀ j, ∃ f : Fin 14 → Int, (∀ i k, f i = f k → i = k) ∧
      ∀ x, Tile j x ↔ ∃ i, x = f i) ∧
    (∀ S, Maximal S ↔ ∃ j, S = facet j) ∧
    ¬ ∃ code : (I → Prop) → Nat,
      (∀ S, Maximal S → PrimeDivisor (code S)) ∧
      (∀ S T, Maximal S → Maximal T → code S = code T → S = T) := by
  refine ⟨size,maximal_iff,?_⟩
  rintro ⟨code,h,inj⟩
  have m (i : I) := (maximal_iff _).mpr ⟨i,rfl⟩
  let f := fun i => code (facet i)
  have v (i : I) : f i = 2 ∨ f i = 7 := (primes _).mp (h _ (m i))
  have ne (i j : I) (d : i ≠ j) : f i ≠ f j := by
    intro e
    have he := inj _ _ (m i) (m j) e
    exact d (antichain i j (by rw [he]; exact fun _ a => a))
  have := v (true,true)
  have := v (true,false)
  have := v (false,true)
  have := ne (true,true) (true,false) (by decide)
  have := ne (true,true) (false,true) (by decide)
  have := ne (true,false) (false,true) (by decide)
  omega

theorem distinct (i j : I) (e : Tile i = Tile j) : i = j := by
  have flag (k : I) : Tile k 70 ↔ k.1 = true := by
    constructor
    · rintro ⟨n,_,h⟩
      unfold point shift s at h
      split at h
      · split at h <;> omega
      · omega
    · intro h
      exact ⟨0,by unfold inside; decide,by simp [point,shift,s,h]⟩
  have other (k : I) : Tile k 30 ↔ k.2 = true := by
    constructor
    · rintro ⟨n,_,h⟩
      have z : n = 2 := by
        unfold point shift s at h
        split at h
        · split at h <;> omega
        · omega
      subst n
      cases v : k.2 <;> cases w : k.1 <;> simp [point,shift,s,u,v,w] at h ⊢
    · intro h
      exact plain k.1 k.2 2 (by unfold inside; decide) (by rw [h]; decide)
  have a := flag i
  have b := other i
  rw [e,flag] at a
  rw [e,other] at b
  exact Prod.ext (by simp_all) (by simp_all)

def enumerate (n : Fin 4) : I := (decide (n.val ≥ 2),decide (n.val % 2 = 1))

theorem four :
    (∀ i j, facet (enumerate i) = facet (enumerate j) → i = j) ∧
    ∀ S, Maximal S ↔ ∃ n : Fin 4, S = facet (enumerate n) := by
  have inj : ∀ i j, enumerate i = enumerate j → i = j := by decide
  have onto : ∀ j : I, ∃ n : Fin 4, enumerate n = j := by rintro ⟨a,b⟩; cases a <;> cases b <;> decide
  constructor
  · intro i j e
    exact inj i j (antichain _ _ (by rw [e]; exact fun _ a => a))
  · intro S
    rw [maximal_iff]
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨n,rfl⟩ := onto j
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,rfl⟩

end FourCycle
