import Family

/-!
# How much resilience can be invisible to labelled summaries?

The first eight rows of two four-site tables have the same distance matrix.
One table can avoid every outage. The other loses two sites to the zero
outage. Two exceptional rows repair their marginal counts. Two more rows
supply a balanced background in the other blocks of an exceptional plan.
-/

namespace Warning.Half
open Warning.Seven
open Warning.Third (agreements risk)

abbrev Quad := Mode × Mode × Mode × Mode
abbrev Table := Fin 12 → Quad

def left : Table := fun i => match i.val with
  | 0 => (1,1,0,0)
  | 1 => (0,0,3,3)
  | 2 => (1,0,3,0)
  | 3 => (0,1,0,3)
  | 4 => (0,3,1,0)
  | 5 => (2,0,0,1)
  | 6 => (0,2,2,0)
  | 7 => (3,0,0,2)
  | 8 => (1,3,1,3)
  | 9 => (2,1,3,1)
  | 10 => (0,0,1,1)
  | _ => (2,3,0,0)

def right : Table := fun i => match i.val with
  | 0 => (0,1,0,3)
  | 1 => (1,0,3,0)
  | 2 => (0,1,3,0)
  | 3 => (1,0,0,3)
  | 4 => (2,3,0,0)
  | 5 => (0,0,1,1)
  | 6 => (2,3,3,3)
  | 7 => (1,1,1,1)
  | 8 => (3,2,0,0)
  | 9 => (0,0,2,2)
  | 10 => (2,0,1,0)
  | _ => (0,3,0,1)

def four (x y : Quad) := bit x.1 y.1 + three x.2 y.2

theorem table_isometry : ∀ i j, four (left i) (left j) = four (right i) (right j) := by
  decide +kernel

variable {k n : Nat}

/-- A pair number and one bit choose an ordinary row. Only pair 3
can be marked. A mark forces all other blocks onto the neutral table. -/
structure Plan (k : Nat) where
  pair : Fin k → Mode
  side : Fin k → Bool
  mark : Option (Fin k)
  tag : Mode
  valid : ∀ i, mark = some i → pair i = 3

inductive Role where
  | regular | focus | other
  deriving DecidableEq

open Role

def role (m : Option (Fin k)) (i : Fin k) : Role :=
  match m with
  | none => regular
  | some j => if j = i then focus else other

def row (r : Role) (c : Mode) (b : Bool) : Fin 12 :=
  match c.val with
  | 0 => if b then 1 else 0
  | 1 => if b then 3 else 2
  | 2 => if b then 5 else 4
  | _ => match r with
    | regular => if b then 7 else 6
    | focus => if b then 9 else 8
    | other => if b then 11 else 10

def index (p : Plan k) (i : Fin k) := row (role p.mark i) (p.pair i) (p.side i)

def flags (p : Plan k) : Triple :=
  if p.mark = none then (p.tag,p.tag,p.tag) else (0,0,p.tag)

def cell (u : Quad) (j : Mode) : Mode :=
  match j.val with
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2.1
  | _ => u.2.2.2

/-- At one site we swap sides within neutral pairs. In the quartet
6 to 9, we also toggle the mark at this position. -/
def switch (r : Role) (c j : Mode) : Bool :=
  match c.val with
  | 0 => decide (j = 0 ∨ j = 3)
  | 1 => decide (j = 0 ∨ j = 1)
  | 2 => decide (j = 0 ∨ j = 2)
  | _ => if r = other then decide (j = 0 ∨ j = 3) else decide (j = 0 ∨ j = 2)

def move (m : Option (Fin k)) (i : Fin k) (c : Mode) : Option (Fin k) :=
  if c = 3 then
    match m with
    | none => some i
    | some j => if j = i then none else some j
  else m

def exchange (i : Fin k) (j : Mode) (p : Plan k) : Plan k where
  pair := p.pair
  side u := if u = i then xor (p.side i) (switch (role p.mark i) (p.pair i) j) else p.side u
  mark := move p.mark i (p.pair i)
  tag := p.tag
  valid := by
    intro u h
    have v := p.valid
    unfold move at h
    split at h
    · cases e : p.mark <;> simp only [e] at h <;> grind
    · exact v u h

private theorem plan_eq {p q : Plan k} (a : p.pair = q.pair) (b : p.side = q.side)
    (c : p.mark = q.mark) (d : p.tag = q.tag) : p = q := by
  cases p
  cases q
  simp only at a b c d
  subst_vars
  rfl

theorem exchange_twice (i : Fin k) (j : Mode) (p : Plan k) :
    exchange i j (exchange i j p) = p := by
  have hm : move (move p.mark i (p.pair i)) i (p.pair i) = p.mark := by
    cases e : p.mark <;> simp only [move] <;> (repeat' split) <;> grind
  have hs : switch (role (move p.mark i (p.pair i)) i) (p.pair i) j =
      switch (role p.mark i) (p.pair i) j := by
    cases e : p.mark with
    | none => by_cases h : p.pair i = 3 <;> simp [move,h,role,switch]
    | some u =>
      by_cases h : p.pair i = 3 <;> by_cases he : u = i <;> simp [move,h,he,role,switch]
  have hb : (exchange i j (exchange i j p)).side = p.side := by
    funext u
    by_cases h : u = i <;> simp [exchange,h,hs]
  exact plan_eq rfl hb hm rfl

private def flipRole : Role → Role
  | regular => focus
  | focus => regular
  | other => other

private theorem lookup (r : Role) (c j : Mode) (b : Bool) (ok : r = focus → c = 3) :
    cell (left (row r c b)) j =
      cell (right (row (if c = 3 then
        flipRole r
        else r) c (xor b (switch r c j)))) j := by
  cases r <;> revert c j b <;> decide +kernel

theorem paired (p : Plan k) (i : Fin k) (j : Mode) :
    cell (left (index p i)) j = cell (right (index (exchange i j p) i)) j := by
  have ok : role p.mark i = focus → p.pair i = 3 := by
    intro h
    apply p.valid
    cases e : p.mark <;> simp [role,e] at h <;> grind
  have hm : role (move p.mark i (p.pair i)) i =
      if p.pair i = 3 then flipRole (role p.mark i) else role p.mark i := by
    cases e : p.mark with
    | none => by_cases h : p.pair i = 3 <;> simp [move,h,role,flipRole]
    | some u =>
      by_cases h : p.pair i = 3 <;> by_cases he : u = i <;> simp [move,h,he,role,flipRole]
  simpa only [index,exchange,ite_true,hm] using lookup (role p.mark i) (p.pair i) j (p.side i) ok


/- Work on exactly the flat Hamming words used by Third.halfGap. -/
abbrev Word (n : Nat) := Fin n → Mode

def prepend (a : Mode) (v : Word n) : Word (n+1) :=
  Fin.cases (motive := fun _ => Mode) a v

def push (u : Quad) (v : Word n) : Word (n+4) :=
  prepend u.1 (prepend u.2.1 (prepend u.2.2.1 (prepend u.2.2.2 v)))

def lastThree (t : Triple) : Word 3 :=
  prepend t.1 (prepend t.2.1 (prepend t.2.2 (fun _ => 0)))

def pack : (k : Nat) → (Fin k → Quad) → Triple → Word (4*k+3)
  | 0, _, t => lastThree t
  | k+1, w, t => push (w 0) (pack k (fun i => w i.succ) t)

def menu (m : Table) (p : Plan k) := pack k (fun i => m (index p i)) (flags p)

private theorem cons_agree (a b : Mode) (v w : Word n) :
    agreements (prepend a v) (prepend b w) = bit a b + agreements v w := by
  simp only [agreements,List.finRange_succ,List.countP_cons,List.countP_map,
    Function.comp_def,prepend,Fin.cases_zero,Fin.cases_succ,bit]
  by_cases h : a = b <;> simp [h,Nat.add_comm] <;> rfl

theorem pack_agree (w v : Fin k → Quad) (t u : Triple) :
    agreements (pack k w t) (pack k v u) =
      ((List.finRange k).map fun i => four (w i) (v i)).sum + three t u := by
  induction k with
  | zero =>
    simp only [pack,lastThree,cons_agree,List.finRange_zero,List.map_nil,List.sum_nil,three]
    have z : agreements (n := 0) (fun _ : Fin 0 => (0 : Mode)) (fun _ => 0) = 0 := rfl
    rw [z]
    omega
  | succ k ih =>
    simp only [pack,push,cons_agree,ih,List.finRange_succ,List.map_cons,List.sum_cons,
      List.map_map,Function.comp_def,four,three]
    omega

theorem same_agreements (p q : Plan k) :
    agreements (menu left p) (menu left q) = agreements (menu right p) (menu right q) := by
  simp only [menu,pack_agree,table_isometry]

private theorem prepend_inj {a b : Mode} {u v : Word n}
    (h : prepend a u = prepend b v) : a = b ∧ u = v := by
  exact ⟨congrFun h 0,funext fun i => congrFun h i.succ⟩

theorem unpack (x : Word (4*k+3)) :
    ∃ w t, pack k w t = x := by
  induction k with
  | zero =>
    refine ⟨fun _ => (0,0,0,0), (x 0,x 1,x 2), ?_⟩
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide +kernel
    rcases this with rfl|rfl|rfl <;> rfl
  | succ k ih =>
    obtain ⟨w,t,e⟩ := ih (fun i => x i.succ.succ.succ.succ)
    let u : Quad := (x 0, x 1, x 2, x 3)
    refine ⟨Fin.cases (motive := fun _ => Quad) u w,t,?_⟩
    simp only [pack,Fin.cases_zero,Fin.cases_succ,e]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl

private theorem recover_pack {w v : Fin k → Quad} {t u : Triple}
    (e : pack k w t = pack k v u) : w = v ∧ t = u := by
  induction k with
  | zero =>
    obtain ⟨a,h⟩ := prepend_inj e
    obtain ⟨b,h⟩ := prepend_inj h
    obtain ⟨c,_⟩ := prepend_inj h
    exact ⟨funext fun i => Fin.elim0 i,Prod.ext a (Prod.ext b c)⟩
  | succ k ih =>
    obtain ⟨a,h⟩ := prepend_inj e
    obtain ⟨b,h⟩ := prepend_inj h
    obtain ⟨c,h⟩ := prepend_inj h
    obtain ⟨d,h⟩ := prepend_inj h
    obtain ⟨tail,he⟩ := ih h
    refine ⟨funext fun i => ?_,he⟩
    cases i using Fin.cases with
    | zero => exact Prod.ext a (Prod.ext b (Prod.ext c d))
    | succ i => exact congrFun tail i


private theorem read_index (p : Plan k) (i : Fin k) :
    (min ((index p i).val / 2) 3 = (p.pair i).val) ∧
    (decide ((index p i).val % 2 = 1) = p.side i) ∧
    ((index p i).val / 2 = 4 ↔ p.mark = some i) := by
  have h : ∀ (r : Role) (a : Mode) (b : Bool), (r = focus → a = 3) →
      min ((row r a b).val / 2) 3 = a.val ∧
      decide ((row r a b).val % 2 = 1) = b ∧
      ((row r a b).val / 2 = 4 ↔ r = focus) := by
    intro r
    cases r <;> decide +kernel
  have hf : role p.mark i = focus ↔ p.mark = some i := by
    cases e : p.mark with
    | none => simp [role]
    | some j => by_cases hj : j = i <;> simp [role,hj]
  rw [← hf]
  exact h _ _ _ fun e => p.valid i (hf.mp e)

theorem distinct (m : Table) (inj : Function.Injective m) :
    Function.Injective (menu (k := k) m) := by
  intro p q h
  obtain ⟨hw,ht⟩ := recover_pack h
  have e (i : Fin k) : index p i = index q i := inj (congrFun hw i)
  apply plan_eq
  · funext i
    apply Fin.ext
    rw [← (read_index p i).1,← (read_index q i).1,e]
  · funext i
    rw [← (read_index p i).2.1,← (read_index q i).2.1,e]
  · have same (i : Fin k) : p.mark = some i ↔ q.mark = some i := by
      rw [← (read_index p i).2.2,← (read_index q i).2.2,e]
    cases a : p.mark with
    | some i => exact ((same i).mp a).symm
    | none =>
      cases b : q.mark with
      | none => rfl
      | some i => exact a.symm.trans ((same i).mpr b)
  · have z := congrArg (fun t : Triple => t.2.2) ht
    simp only [flags] at z
    split at z <;> split at z <;> exact z

theorem distinctBoth (k : Nat) :
    Function.Injective (menu (k := k) left) ∧ Function.Injective (menu (k := k) right) := by
  constructor <;> apply distinct <;> intro i j <;> revert i j <;> decide +kernel

private theorem coordinate (s : Fin (4*k+3)) :
    (∃ i j, ∀ (w : Fin k → Quad) t, pack k w t s = cell (w i) j) ∨
    (∀ (w v : Fin k → Quad) t, pack k w t s = pack k v t s) := by
  induction k with
  | zero => exact .inr (fun _ _ _ => rfl)
  | succ k ih =>
    cases s using Fin.cases with
    | zero => exact .inl ⟨0,0,fun _ _ => rfl⟩
    | succ s =>
      cases s using Fin.cases with
      | zero => exact .inl ⟨0,1,fun _ _ => rfl⟩
      | succ s =>
        cases s using Fin.cases with
        | zero => exact .inl ⟨0,2,fun _ _ => rfl⟩
        | succ s =>
          cases s using Fin.cases with
          | zero => exact .inl ⟨0,3,fun _ _ => rfl⟩
          | succ s =>
            rcases ih s with ⟨i,j,h⟩ | h
            · exact .inl ⟨i.succ,j,fun w t => h (fun a => w a.succ) t⟩
            · exact .inr fun w v t => h (fun a => w a.succ) (fun a => v a.succ) t

theorem pairing (s : Fin (4*k+3)) :
    ∃ f : Plan k → Plan k, (∀ p, f (f p) = p) ∧ ∀ p, menu left p s = menu right (f p) s := by
  rcases coordinate s with ⟨i,j,h⟩ | h
  · refine ⟨exchange i j,exchange_twice i j,fun p => ?_⟩
    simp only [menu,h,paired p i j]
  · exact ⟨id,fun _ => rfl,fun p => h _ _ (flags p)⟩

def frequency {P : Type} (l : List P) (m : P → Word n) (s : Fin n) (a : Mode) :=
  l.countP fun p => decide (m p s = a)

theorem equalCounts (l : List (Plan k)) (nd : l.Nodup) (cover : ∀ p, p ∈ l)
    (s : Fin (4*k+3)) (a : Mode) :
    frequency l (menu left) s a = frequency l (menu right) s a := by
  obtain ⟨f,inv,h⟩ := pairing s
  have uniq : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {p q} ne e => ne (by
      have he := congrArg f e
      rwa [inv,inv] at he)) nd
  have perm : (l.map f).Perm l := by
    apply (List.perm_ext_iff_of_nodup uniq nd).mpr
    exact fun p => ⟨fun _ => cover p,fun _ => List.mem_map.mpr ⟨f p,cover _,inv p⟩⟩
  simpa only [List.countP_map,Function.comp_def,frequency,h] using
    perm.countP_eq (fun p => decide (menu right p s = a))


end Warning.Half
