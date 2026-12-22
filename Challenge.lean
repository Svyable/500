module

public import Init

@[expose] public section

/-! Degree–sensitivity, catalogue 37a. The first input is distinguished.
We restrict all other inputs to a sensitive subcube and normalize at zero. -/
namespace QuadraticPivot
variable {α : Type} [DecidableEq α]

/-- A Boolean map with one distinguished input and a family of other inputs. -/
abbrev Cube (α : Type) := Bool → (α → Bool) → Bool

/-- Indicator of a list of active coordinates. -/
def point (xs : List α) (i : α) : Bool := decide (i ∈ xs)

/-- One minus the first difference at the indicated support. -/
def loss (f : Cube α) (xs : List α) : Int :=
  1 + (f false (point xs)).toNat - (f true (point xs)).toNat

/-- Linear sum minus pair corrections, with each unordered pair counted once. -/
def quad (a : α → Int) (c : α → α → Int) : List α → Int
  | [] => 0
  | i::xs => a i - (xs.map (c i)).sum + quad a c xs

/-- The normalized first derivative is 1 minus this quadratic on the Boolean cube.
The sign convention makes a positive c correspond to a loss correction. -/
structure Pivot (f : Cube α) (a : α → Int) (c : α → α → Int) : Prop where
  zero : f false (point []) = false
  flip : f true (point []) = true
  other : ∀ i, f false (point [i]) = true
  symm : ∀ i j, c i j = c j i
  poly : ∀ xs : List α, xs.Nodup → loss f xs = quad a c xs

-- Targets: every Nodup list has length ≤ 6, equality forces two triples,
-- and an explicit pivot on Fin 6 attains the bound.
variable {f : Cube α} {a : α → Int} {c : α → α → Int}

theorem single (h : Pivot f a c) (i : α) : 1 ≤ a i := by
  have e := h.poly [i] (by simp)
  simp [quad,loss,h.other] at e
  cases ht : f true (point [i]) <;> simp [ht] at e <;> omega

theorem rangeQ (h : Pivot f a c) {xs : List α} (d : xs.Nodup) :
    0 ≤ quad a c xs ∧ quad a c xs ≤ 2 := by
  rw [← h.poly xs d,loss]
  cases f false (point xs) <;> cases f true (point xs) <;> decide

theorem tri (h : Pivot f a c) {i j k : α} (d : [i,j,k].Nodup) :
    a i + a j + a k - 2 ≤ c i j + c i k + c j k := by
  have r := rangeQ h d
  simp [quad] at r
  omega

set_option maxHeartbeats 2000000

/-- All six first losses must be one. Sum the twenty triple constraints:
4C ≥ 10A − 40 while nonnegative loss on the full set gives C ≤ A. -/
theorem linearSix (h : Pivot f a c) {i j k l m n : α} (d : [i,j,k,l,m,n].Nodup) :
    a i = 1 ∧ a j = 1 ∧ a k = 1 ∧ a l = 1 ∧ a m = 1 ∧ a n = 1 ∧
    c i j + c i k + c i l + c i m + c i n + c j k + c j l + c j m + c j n + c k l + c k m + c k n + c l m + c l n + c m n ≤ 6 := by
  have r := (rangeQ h d).1
  simp [quad] at r
  simp at d
  rcases d with ⟨⟨hij,hik,hil,him,hin⟩,⟨hjk,hjl,hjm,hjn⟩,⟨hkl,hkm,hkn⟩,⟨hlm,hln⟩,hmn⟩
  have tijk := tri h (show [i,j,k].Nodup by simp [*])
  have tijl := tri h (show [i,j,l].Nodup by simp [*])
  have tijm := tri h (show [i,j,m].Nodup by simp [*])
  have tijn := tri h (show [i,j,n].Nodup by simp [*])
  have tikl := tri h (show [i,k,l].Nodup by simp [*])
  have tikm := tri h (show [i,k,m].Nodup by simp [*])
  have tikn := tri h (show [i,k,n].Nodup by simp [*])
  have tilm := tri h (show [i,l,m].Nodup by simp [*])
  have tiln := tri h (show [i,l,n].Nodup by simp [*])
  have timn := tri h (show [i,m,n].Nodup by simp [*])
  have tjkl := tri h (show [j,k,l].Nodup by simp [*])
  have tjkm := tri h (show [j,k,m].Nodup by simp [*])
  have tjkn := tri h (show [j,k,n].Nodup by simp [*])
  have tjlm := tri h (show [j,l,m].Nodup by simp [*])
  have tjln := tri h (show [j,l,n].Nodup by simp [*])
  have tjmn := tri h (show [j,m,n].Nodup by simp [*])
  have tklm := tri h (show [k,l,m].Nodup by simp [*])
  have tkln := tri h (show [k,l,n].Nodup by simp [*])
  have tkmn := tri h (show [k,m,n].Nodup by simp [*])
  have tlmn := tri h (show [l,m,n].Nodup by simp [*])
  have sum := (Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add tijk
      tijl)
      (Int.add_le_add tijm
      (Int.add_le_add tijn
      tikl)))
      (Int.add_le_add (Int.add_le_add tikm
      tikn)
      (Int.add_le_add tilm
      (Int.add_le_add tiln
      timn))))
      (Int.add_le_add (Int.add_le_add (Int.add_le_add tjkl
      tjkm)
      (Int.add_le_add tjkn
      (Int.add_le_add tjlm
      tjln)))
      (Int.add_le_add (Int.add_le_add tjmn
      tklm)
      (Int.add_le_add tkln
      (Int.add_le_add tkmn
      tlmn)))))
  have ai := single h i
  have aj := single h j
  have ak := single h k
  have al := single h l
  have am := single h m
  have an := single h n
  have bound : 6 * (a i + a j + a k + a l + a m + a n) ≤ 40 := by
    clear tijk tijl tijm tijn tikl tikm tikn tilm tiln timn tjkl tjkm tjkn tjlm tjln tjmn tklm tkln tkmn tlmn
    omega
  clear sum tijk tijl tijm tijn tikl tikm tikn tilm tiln timn tjkl tjkm tjkn tjlm tjln tjmn tklm tkln tkmn tlmn
  omega

/-- Deleting one coordinate leaves ten triples, each edge counted three times. -/
theorem five (h : Pivot f a c) {i j k l m : α} (d : [i,j,k,l,m].Nodup) :
    4 ≤ c i j + c i k + c i l + c i m + c j k + c j l + c j m + c k l + c k m + c l m := by
  simp at d
  rcases d with ⟨⟨hij,hik,hil,him⟩,⟨hjk,hjl,hjm⟩,⟨hkl,hkm⟩,hlm⟩
  have tijk := tri h (show [i,j,k].Nodup by simp [*])
  have tijl := tri h (show [i,j,l].Nodup by simp [*])
  have tijm := tri h (show [i,j,m].Nodup by simp [*])
  have tikl := tri h (show [i,k,l].Nodup by simp [*])
  have tikm := tri h (show [i,k,m].Nodup by simp [*])
  have tilm := tri h (show [i,l,m].Nodup by simp [*])
  have tjkl := tri h (show [j,k,l].Nodup by simp [*])
  have tjkm := tri h (show [j,k,m].Nodup by simp [*])
  have tjlm := tri h (show [j,l,m].Nodup by simp [*])
  have tklm := tri h (show [k,l,m].Nodup by simp [*])
  have sum := (Int.add_le_add (Int.add_le_add (Int.add_le_add tijk
      tijl)
      (Int.add_le_add tijm
      (Int.add_le_add tikl
      tikm)))
      (Int.add_le_add (Int.add_le_add tilm
      tjkl)
      (Int.add_le_add tjkm
      (Int.add_le_add tjlm
      tklm))))
  have ai := single h i
  have aj := single h j
  have ak := single h k
  have al := single h l
  have am := single h m
  clear tijk tijl tijm tikl tikm tilm tjkl tjkm tjlm tklm
  omega

/-- Every vertex has weighted degree two in every six-set. -/
theorem row (h : Pivot f a c) {i j k l m n : α} (d : [i,j,k,l,m,n].Nodup) :
    c i j + c i k + c i l + c i m + c i n = 2 := by
  have b := (linearSix h d).2.2.2.2.2.2
  simp at d
  rcases d with ⟨⟨hij,hik,hil,him,hin⟩,⟨hjk,hjl,hjm,hjn⟩,⟨hkl,hkm,hkn⟩,⟨hlm,hln⟩,hmn⟩
  have di := five h (show [j,k,l,m,n].Nodup by simp [*])
  have dj := five h (show [i,k,l,m,n].Nodup by simp [*])
  have dk := five h (show [i,j,l,m,n].Nodup by simp [*])
  have dl := five h (show [i,j,k,m,n].Nodup by simp [*])
  have dm := five h (show [i,j,k,l,n].Nodup by simp [*])
  have dn := five h (show [i,j,k,l,m].Nodup by simp [*])
  have t := (Int.add_le_add (Int.add_le_add dj
      dk)
      (Int.add_le_add dl
      (Int.add_le_add dm
      dn)))
  clear dj dk dl dm dn
  omega

theorem cap (h : Pivot f a c) (xs : List α) (d : xs.Nodup) : xs.length ≤ 6 := by
  match xs with
  | i::j::k::l::m::n::o::ys =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at d
    rcases d with ⟨⟨hij,hik,hil,him,hin,hio,_⟩,⟨hjk,hjl,hjm,hjn,hjo,_⟩,
      ⟨hkl,hkm,hkn,hko,_⟩,⟨hlm,hln,hlo,_⟩,⟨hmn,hmo,_⟩,⟨hno,_⟩,_⟩
    have dj := row h (show [i,k,l,m,n,o].Nodup by simp [*])
    have dk := row h (show [i,j,l,m,n,o].Nodup by simp [*])
    have dl := row h (show [i,j,k,m,n,o].Nodup by simp [*])
    have dm := row h (show [i,j,k,l,n,o].Nodup by simp [*])
    have dn := row h (show [i,j,k,l,m,o].Nodup by simp [*])
    have dlast := row h (show [i,j,k,l,m,n].Nodup by simp [*])
    omega
  | [] => simp
  | [_] => simp
  | [_,_] => simp
  | [_,_,_] => simp
  | [_,_,_,_] => simp
  | [_,_,_,_,_] => simp
  | [_,_,_,_,_,_] => simp

/-- The off-diagonal coefficients are edges of two disjoint triangles.
The statement gives the local characterization on every ordering of the six
indices: binary edges, degree two, and every pair of neighbors is adjacent. -/
theorem derive_rigidity (h : Pivot f a c) {i j k l m n : α} (d : [i,j,k,l,m,n].Nodup) :
    a i = 1 ∧ (c i j = 0 ∨ c i j = 1) ∧
    c i j + c i k + c i l + c i m + c i n = 2 ∧
    (c i j = 1 → c i k = 1 → c j k = 1) := by
  obtain ⟨ai,aj,ak,al,am,an,b⟩ := linearSix h d
  have ri := row h d
  simp at d
  rcases d with ⟨⟨hij,hik,hil,him,hin⟩,⟨hjk,hjl,hjm,hjn⟩,⟨hkl,hkm,hkn⟩,⟨hlm,hln⟩,hmn⟩
  have rj := row h (show [j,i,k,l,m,n].Nodup by simp [*,Ne.symm hij])
  have rk := row h (show [k,i,j,l,m,n].Nodup by simp [*,Ne.symm hik,Ne.symm hjk])
  rw [h.symm j i] at rj
  rw [h.symm k i,h.symm k j] at rk
  have ij := (rangeQ h (show [i,j].Nodup by simp [*])).2
  have il := (rangeQ h (show [i,l].Nodup by simp [*])).2
  have im := (rangeQ h (show [i,m].Nodup by simp [*])).2
  have inn := (rangeQ h (show [i,n].Nodup by simp [*])).2
  have jk := (rangeQ h (show [j,k].Nodup by simp [*])).2
  simp only [quad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ij il im inn jk
  have kl := tri h (show [i,k,l].Nodup by simp [*])
  have km := tri h (show [i,k,m].Nodup by simp [*])
  have kn := tri h (show [i,k,n].Nodup by simp [*])
  have lm := tri h (show [i,l,m].Nodup by simp [*])
  have ln := tri h (show [i,l,n].Nodup by simp [*])
  have mn := tri h (show [i,m,n].Nodup by simp [*])
  have four := (rangeQ h (show [k,l,m,n].Nodup by simp [*])).1
  simp [quad] at four
  have pairSum := Int.add_le_add (Int.add_le_add kl km)
    (Int.add_le_add (Int.add_le_add kn lm) (Int.add_le_add ln mn))
  have binary : c i j = 0 ∨ c i j = 1 := by
    clear kl km kn lm ln mn b rj rk il im inn jk
    omega
  refine ⟨ai,binary,ri,?_⟩
  intro e g
  have r : 3 ≤ c l m + c l n + c m n := by
    clear kl km kn four pairSum b rj rk
    omega
  clear kl km kn lm ln mn pairSum four
  have jl := (rangeQ h (show [j,l].Nodup by simp [*])).2
  have jm := (rangeQ h (show [j,m].Nodup by simp [*])).2
  have jn := (rangeQ h (show [j,n].Nodup by simp [*])).2
  simp [quad] at jl jm jn
  omega

theorem arity {n : Nat} {g : Cube (Fin n)} {u v} (h : Pivot g u v) : n ≤ 6 := by
  simpa using cap h _ (List.nodup_finRange n)

/- Explicit attaining function NAE(pivot, NAE(first triple), NAE(second triple)).
Count a triple as mixed exactly when its weight is one or two. -/
abbrev I := Fin 6
def side (i : I) := decide (i.val < 3)
def onSide (b : Bool) (i : I) := side i == b
def edge (i j : I) : Int := if side i = side j then 1 else 0
def wt (b : Bool) (xs : List I) := (xs.filter (onSide b)).length
def score : Nat → Int
  | 0 => 0
  | n+1 => 1 - (n : Int) + score n

theorem incident (i : I) (xs : List I) : (xs.map (edge i)).sum = (wt (side i) xs : Int) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [wt] at *
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases a' : side i <;> cases b' : side j <;> simp [edge,onSide,a',b'] <;> omega

theorem separate (xs : List I) :
    quad (fun _ => 1) edge xs = score (wt true xs) + score (wt false xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [quad,incident,ih]
    unfold wt onSide
    cases e : side i <;> simp [e,score] <;> omega

def mixed (n : Nat) := decide (n = 1 ∨ n = 2)
def gate (b : Bool) (r s : Nat) : Bool :=
  !((b == mixed r) && (b == mixed s))

def witness : Cube I := fun b x =>
  let xs := (List.finRange 6).filter x
  gate b (wt true xs) (wt false xs)

theorem gateCalc : ∀ r s : Fin 4,
    (1 : Int) + (gate false r.val s.val).toNat - (gate true r.val s.val).toNat =
      score r.val + score s.val := by decide

theorem sharp : Pivot witness (fun _ => 1) edge := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro xs d
  let ys := (List.finRange 6).filter (point xs)
  have p : ys.Perm xs := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 6).sublist List.filter_sublist) d).mpr
    intro i
    simp [point,List.mem_finRange]
  have w (b : Bool) : wt b ys = wt b xs := (p.filter _).length_eq
  have bound (b : Bool) : wt b xs < 4 := by
    have t : (xs.filter (onSide b)).length ≤ ((List.finRange 6).filter (onSide b)).length := by
      apply (d.sublist List.filter_sublist).length_le_of_subset
      intro i hi
      exact List.mem_filter.mpr ⟨List.mem_finRange i,(List.mem_filter.mp hi).2⟩
    have k : ((List.finRange 6).filter (onSide b)).length = 3 := by cases b <;> decide
    unfold wt
    omega
  rw [separate]
  change (1 : Int) + (gate false (wt true ys) (wt false ys)).toNat -
    (gate true (wt true ys) (wt false ys)).toNat = _
  rw [w,w]
  exact gateCalc ⟨_,bound true⟩ ⟨_,bound false⟩

/-- With one quadratic first difference, at most six other inputs are sensitive, sharply. -/
theorem derive_exactArity :
    (∀ (n : Nat) (g : Cube (Fin n)) (u : Fin n → Int) (v : Fin n → Fin n → Int),
      Pivot g u v → n ≤ 6) ∧
    ∃ (g : Cube (Fin 6)) (u : Fin 6 → Int) (v : Fin 6 → Fin 6 → Int), Pivot g u v :=
  ⟨fun _ _ _ _ h => arity h,_,_,_,sharp⟩

/- Can a single cubic monomial rescue the seventh coordinate? -/
def extend (r : α) (x : {i : α // i ≠ r} → Bool) (j : α) : Bool :=
  if h : j ≠ r then x ⟨j,h⟩ else false

theorem transport (r : α) (xs : List {i : α // i ≠ r}) :
    extend r (point xs) = point (xs.map Subtype.val) := by
  funext i
  by_cases t : i = r
  · subst i
    simp [point,extend]
  · have w : (⟨i,t⟩ : {i : α // i ≠ r}) ∈ xs ↔ i ∈ xs.map Subtype.val := by
      constructor
      · intro m; exact List.mem_map_of_mem m
      · intro m
        obtain ⟨j,k,e⟩ := List.mem_map.mp m
        rwa [show (⟨i,t⟩ : {i : α // i ≠ r}) = j from Subtype.ext e.symm]
    simp only [extend,dite_eq_left t,point,w]

theorem deleted (r : α) (z : f false (point []) = false)
    (o : f true (point []) = true) (u : ∀ i, f false (point [i]) = true)
    (s : ∀ i j, c i j = c j i)
    (q : ∀ xs : List α, xs.Nodup → r ∉ xs → loss f xs = quad a c xs) :
    Pivot (fun b x => f b (extend r x)) (fun i => a i.val) (fun i j => c i.val j.val) := by
  refine ⟨by rw [transport]; exact z,by rw [transport]; exact o,?_,fun i j => s _ _,?_⟩
  · intro i
    rw [transport]
    exact u _
  intro xs d
  have nd : (xs.map Subtype.val).Nodup := by
    induction xs with
    | nil => simp
    | cons i ys ih =>
      obtain ⟨a',b'⟩ := List.nodup_cons.mp d
      apply List.nodup_cons.mpr
      refine ⟨?_,ih b'⟩
      intro ht
      obtain ⟨j,e,eq⟩ := List.mem_map.mp ht
      exact a' ((show j = i from Subtype.ext eq) ▸ e)
  have miss : r ∉ xs.map Subtype.val := by
    intro m
    obtain ⟨j,_,e⟩ := List.mem_map.mp m
    exact j.property e
  have eq : loss (fun b x => f b (extend r x)) xs = loss f (xs.map Subtype.val) := by
    simp only [loss,transport]
  rw [eq,q _ nd miss]
  clear d nd eq miss
  induction xs with
  | nil => rfl
  | cons i ys ih => simp only [List.map_cons,quad,List.map_map,ih]; rfl

/-- The six-set data needed after deleting a coordinate. -/
theorem localSix (r i j k l m n : α) (d : [i,j,k,l,m,n,r].Nodup)
    (z : f false (point []) = false) (o : f true (point []) = true)
    (u : ∀ i, f false (point [i]) = true) (s : ∀ i j, c i j = c j i)
    (q : ∀ xs : List α, xs.Nodup → r ∉ xs → loss f xs = quad a c xs) :
    a i = 1 ∧ a j = 1 ∧ a k = 1 ∧ a l = 1 ∧ a m = 1 ∧ a n = 1 ∧
    c i j ≤ 1 ∧ c i j + c i k + c i l + c i m + c i n = 2 ∧
    c i j + c j k + c j l + c j m + c j n = 2 ∧
    6 ≤ c i j + c i k + c i l + c i m + c i n + c j k + c j l + c j m + c j n +
    c k l + c k m + c k n + c l m + c l n + c m n := by
  have h := deleted r z o u s q
  simp at d
  rcases d with ⟨⟨hij,hik,hil,him,hin,hir⟩,⟨hjk,hjl,hjm,hjn,hjr⟩,
    ⟨hkl,hkm,hkn,hkr⟩,⟨hlm,hln,hlr⟩,⟨hmn,hmr⟩,hnr⟩
  have six : ([⟨i,hir⟩,⟨j,hjr⟩,⟨k,hkr⟩,⟨l,hlr⟩,⟨m,hmr⟩,⟨n,hnr⟩] :
    List {i : α // i ≠ r}).Nodup := by simp [*]
  obtain ⟨ai,aj,ak,al,am,an,_⟩ := linearSix h six
  obtain ⟨_,e,ri,_⟩ := derive_rigidity h six
  have rj := row h (show ([⟨j,hjr⟩,⟨i,hir⟩,⟨k,hkr⟩,⟨l,hlr⟩,⟨m,hmr⟩,⟨n,hnr⟩] :
    List {i : α // i ≠ r}).Nodup by simp [*,Ne.symm hij])
  rw [s j i] at rj
  have w := five h (show ([⟨j,hjr⟩,⟨k,hkr⟩,⟨l,hlr⟩,⟨m,hmr⟩,⟨n,hnr⟩] :
    List {i : α // i ≠ r}).Nodup by simp [*])
  dsimp only at e ri w
  exact ⟨ai,aj,ak,al,am,an,by omega,ri,rj,by omega⟩

/-- Even one exceptional cubic through the distinguished bit's derivative
cannot support seven other sensitive directions. -/
theorem derive_noOneCubic (i j k l m n p : α) (d : [i,j,k,l,m,n,p].Nodup)
    (z : f false (point []) = false) (o : f true (point []) = true)
    (u : ∀ x, f false (point [x]) = true) (s : ∀ x y, c x y = c y x)
    (t : Int) (q : ∀ xs : List α, xs.Nodup → loss f xs = quad a c xs +
      (if i ∈ xs ∧ j ∈ xs ∧ k ∈ xs then t else 0)) : False := by
  have b (xs : List α) (nd : xs.Nodup) (v : i ∈ xs ∧ j ∈ xs ∧ k ∈ xs) :
      0 ≤ quad a c xs + t ∧ quad a c xs + t ≤ 2 := by
    have r := q xs nd
    rw [ite_eq_left v] at r
    rw [← r,loss]
    cases f false (point xs) <;> cases f true (point xs) <;> decide
  have full := (b _ d (by simp)).1
  simp at d
  rcases d with ⟨⟨hij,hik,hil,him,hin,hip⟩,⟨hjk,hjl,hjm,hjn,hjp⟩,
    ⟨hkl,hkm,hkn,hkp⟩,⟨hlm,hln,hlp⟩,⟨hmn,hmp⟩,hnp⟩
  obtain ⟨ai,aj,al,am,an,ap,e,ri,rj,total⟩ :=
    localSix (a:=a) k i j l m n p (by simp [*,Ne.symm hkl,Ne.symm hkm,Ne.symm hkn,Ne.symm hkp])
      z o u s (fun xs nd miss => by rw [q xs nd, ite_eq_right (fun v => miss v.2.2),Int.add_zero])
  obtain ⟨_,ak,_,_,_,_,_,ri',rk,_⟩ :=
    localSix (a:=a) j i k l m n p (by simp [*,Ne.symm hjk,Ne.symm hjl,Ne.symm hjm,Ne.symm hjn,Ne.symm hjp])
      z o u s (fun xs nd miss => by rw [q xs nd, ite_eq_right (fun v => miss v.2.1),Int.add_zero])
  obtain ⟨_,_,_,_,_,_,_,rj',_,_⟩ :=
    localSix (a:=a) i j k l m n p (by simp [*,Ne.symm hij,Ne.symm hik,Ne.symm hil,
      Ne.symm him,Ne.symm hin,Ne.symm hip])
      z o u s (fun xs nd miss => by rw [q xs nd, ite_eq_right (fun v => miss v.1),Int.add_zero])
  have vl := (b [i,j,k,l] (by simp [*]) (by simp)).2
  have vm := (b [i,j,k,m] (by simp [*]) (by simp)).2
  have vn := (b [i,j,k,n] (by simp [*]) (by simp)).2
  have vp := (b [i,j,k,p] (by simp [*]) (by simp)).2
  simp [quad,ai,aj,ak,al,am,an,ap] at full vl vm vn vp
  have small := Int.add_le_add (Int.add_le_add vl vm) (Int.add_le_add vn vp)
  clear vl vm vn vp
  omega


/-! ## Statements for comparison -/
/-- The maximum number of other bits is exactly six. -/
theorem exactArity :
    (∀ (n : Nat) (g : Cube (Fin n)) (u : Fin n → Int)
      (v : Fin n → Fin n → Int), Pivot g u v → n ≤ 6) ∧
    ∃ (g : Cube (Fin 6)) (u : Fin 6 → Int) (v : Fin 6 → Fin 6 → Int),
      Pivot g u v := derive_exactArity

/-- On every ordering of six distinct indices, coefficients are binary,
each vertex has two neighbors and adjacency is transitive for distinct indices. -/
theorem rigidity (h : Pivot f a c) {i j k l m n : α} (d : [i,j,k,l,m,n].Nodup) :
    a i = 1 ∧ (c i j = 0 ∨ c i j = 1) ∧
    c i j + c i k + c i l + c i m + c i n = 2 ∧
    (c i j = 1 → c i k = 1 → c j k = 1) :=
  derive_rigidity h d

/-- For any seven distinct coordinates, no single cubic through the first
three can make this expansion possible. -/
theorem noOneCubic (i j k l m n p : α) (d : [i,j,k,l,m,n,p].Nodup)
    (z : f false (point []) = false) (o : f true (point []) = true)
    (u : ∀ x, f false (point [x]) = true) (s : ∀ x y, c x y = c y x)
    (t : Int) (q : ∀ xs : List α, xs.Nodup → loss f xs = quad a c xs +
      (if i ∈ xs ∧ j ∈ xs ∧ k ∈ xs then t else 0)) : False :=
  derive_noOneCubic i j k l m n p d z o u s t q

end QuadraticPivot
