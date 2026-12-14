import Latin

/-! A signed three-pattern identity by an exterior two-colour switch. -/
namespace PrimeRota.Switch
open Finset Equiv Latin ThreeMarks
open scoped Classical
variable {U : Type}

structure Frame (U : Type) where
  a : U
  b : U
  i : U
  j : U
  x : U
  y : U
  z : U
  ab : a ≠ b
  ij : i ≠ j
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

namespace Frame
variable (f : Frame U)

def tile (L : Latin U) (u v w t : U) : Prop :=
  L.row f.a f.i = u ∧ L.row f.a f.j = v ∧ L.row f.b f.i = w ∧ L.row f.b f.j = t

def A (L : Latin U) := f.tile L f.x f.y f.y f.x
def B (L : Latin U) := f.tile L f.x f.y f.y f.z
def C (L : Latin U) := f.tile L f.y f.x f.z f.y
def ok (L : Latin U) := f.A L ∨ f.B L ∨ f.C L

def block (r c : U) := (r = f.a ∨ r = f.b) ∧ (c = f.i ∨ c = f.j)
def graph (L : Latin U) (r c : U) : Prop :=
  ¬ f.block r c ∧ (L.row r c = f.x ∨ L.row r c = f.z)

abbrev Flags (U : Type) := (U → Bool) × (U → Bool)
def good (E : U → U → Prop) (v : Flags U) : Prop :=
  (∀ r c, E r c → v.1 r = v.2 c) ∧ v.1 f.a = false ∧
    (v.1 f.b = true ∨ v.2 f.i = true ∨ v.2 f.j = true)

noncomputable def pick (E : U → U → Prop) : Flags U :=
  if h : ∃ v, f.good E v then Classical.choose h else (fun _ => false, fun _ => false)

def step (L : Latin U) : U ⊕ U → U ⊕ U → Prop
  | .inl r, .inr c => ¬ f.block r c ∧ L.row r c = f.x
  | .inr c, .inl r => ¬ f.block r c ∧ L.row r c = f.z
  | _, _ => False

def source (L : Latin U) (u : U ⊕ U) : Prop := ∀ v, ¬ f.step L v u

lemma good_pick (L : Latin U) (h : f.ok L) : f.good (f.graph L) (f.pick (f.graph L)) := by
  have ci (r : U) (hr : r=f.a ∨ r=f.b) (e : L.row r f.i = f.x) :
      f.source L (.inr f.i) := by
    rintro (s|s)
    · rintro ⟨out,eq⟩
      have rs : s = r := (L.col f.i).injective (by rw [← L.agree,← L.agree,eq,e])
      exact out ⟨rs ▸ hr,Or.inl rfl⟩
    · exact id
  have rb (c : U) (hc : c=f.i ∨ c=f.j) (e : L.row f.b c = f.z) :
      f.source L (.inl f.b) := by
    rintro (s|s)
    · exact id
    · rintro ⟨out,eq⟩
      have sc := (L.row f.b).injective (eq.trans e.symm)
      exact out ⟨Or.inr rfl,sc ▸ hc⟩
  let T : U ⊕ U → Prop := fun w => w = .inl f.b ∨ w = .inr f.i ∨ w = .inr f.j
  have two : ∃ u v, T u ∧ T v ∧ u ≠ v ∧ f.source L u ∧ f.source L v := by
    have cj (r : U) (hr : r=f.a ∨ r=f.b) (e : L.row r f.j = f.x) :
        f.source L (.inr f.j) := by
      rintro (s|s)
      · rintro ⟨out,eq⟩
        have rs : s = r := (L.col f.j).injective (by rw [← L.agree,← L.agree,eq,e])
        exact out ⟨rs ▸ hr,Or.inr rfl⟩
      · exact id
    rcases h with t|t|t
    · exact ⟨.inr f.i,.inr f.j,by simp [T],by simp [T],by simp [f.ij],
        ci _ (.inl rfl) t.1,cj _ (.inr rfl) t.2.2.2⟩
    · exact ⟨.inr f.i,.inl f.b,by simp [T],by simp [T],by simp,
        ci _ (.inl rfl) t.1,rb _ (.inr rfl) t.2.2.2⟩
    · exact ⟨.inr f.j,.inl f.b,by simp [T],by simp [T],by simp,
        cj _ (.inl rfl) t.2.1,rb _ (.inl rfl) t.2.2.1⟩
  obtain ⟨u,v,tu,tv,uv,su,sv⟩ := two
  have unique (l m w) (e : f.step L l w) (d : f.step L m w) : l=m := by
    cases l <;> cases m <;> cases w <;> simp only [step] at e d <;> try contradiction
    · rename_i r s c
      exact congrArg Sum.inl ((L.col c).injective (by rw [← L.agree,← L.agree,e.2,d.2]))
    · exact congrArg Sum.inr ((L.row _).injective (e.2.trans d.2.symm))
  let P := Relation.ReflTransGen (f.step L) u
  have same {l w} (e : f.step L l w) : P l ↔ P w := by
    refine ⟨fun p => .tail p e,fun p => ?_⟩
    cases p with
    | refl => exact (su _ e).elim
    | tail p d => exact (unique _ _ _ d e) ▸ p
  have pu : P u := .refl
  have pv : ¬ P v := by
    intro p
    cases p with
    | refl => exact uv rfl
    | tail _ d => exact sv _ d
  let bit := fun w => decide (¬ (P w ↔ P (.inl f.a)))
  have split : bit (.inl f.b) = true ∨ bit (.inr f.i) = true ∨ bit (.inr f.j) = true := by
    have e : bit u = true ∨ bit v = true := by simp [bit,pu,pv] <;> grind
    unfold T at tu tv
    grind
  have ex : ∃ w, f.good (f.graph L) w := by
    refine ⟨(fun r => bit (.inl r),fun c => bit (.inr c)),?_,by simp [bit],split⟩
    rintro r c ⟨out,e|e⟩
    · have d := same (l := .inl r) (w := .inr c) ⟨out,e⟩
      simp only [bit,d]
    · have d := same (l := .inr c) (w := .inl r) ⟨out,e⟩
      simp only [bit,d]
  unfold pick
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

def track (L : Latin U) (t : U) : Perm U where
  toFun r := (L.row r).symm t
  invFun c := (L.col c).symm t
  left_inv r := by simp [Equiv.symm_apply_eq,← L.agree]
  right_inv c := by simp [Equiv.symm_apply_eq,L.agree]

lemma hit (L : Latin U) (t r : U) : L.row r (track L t r) = t :=
  (L.row r).apply_symm_apply t

def sgn (b : Bool) : ℤ := if b then -1 else 1
variable [Fintype U] [DecidableEq U]

def parity (v : Flags U) := (∏ r, sgn (v.1 r)) * ∏ c, sgn (v.2 c)

lemma ledger (L : Latin U) (v : Flags U) (g : f.good (f.graph L) v)
    (t : U) (ht : t = f.x ∨ t = f.z) :
    (∑ r, sgn (v.1 r)) - (∑ c, sgn (v.2 c)) =
      (if L.row f.a f.i = t then 1 - sgn (v.2 f.i) else 0) +
      (if L.row f.a f.j = t then 1 - sgn (v.2 f.j) else 0) +
      ((if L.row f.b f.i = t then sgn (v.1 f.b) - sgn (v.2 f.i) else 0) +
      (if L.row f.b f.j = t then sgn (v.1 f.b) - sgn (v.2 f.j) else 0)) ∧
    parity v =
      (if L.row f.a f.i = t then sgn (v.2 f.i) else 1) *
      (if L.row f.a f.j = t then sgn (v.2 f.j) else 1) *
      ((if L.row f.b f.i = t then sgn (v.1 f.b) * sgn (v.2 f.i) else 1) *
      (if L.row f.b f.j = t then sgn (v.1 f.b) * sgn (v.2 f.j) else 1)) := by
  let p := track L t
  have away (r : U) (o : ¬ f.block r (p r)) : v.1 r = v.2 (p r) :=
    g.1 r _ ⟨o,by rw [show L.row r (p r) = t from hit L t r]; exact ht⟩
  have unit (b : Bool) : sgn b * sgn b = 1 := by cases b <;> decide
  have row (r : U) :
      (sgn (v.1 r) - sgn (v.2 (p r)) =
        (if L.row r f.i = t then sgn (v.1 r) - sgn (v.2 f.i) else 0) +
        (if L.row r f.j = t then sgn (v.1 r) - sgn (v.2 f.j) else 0)) ∧
      (sgn (v.1 r) * sgn (v.2 (p r)) =
        (if L.row r f.i = t then sgn (v.1 r) * sgn (v.2 f.i) else 1) *
        (if L.row r f.j = t then sgn (v.1 r) * sgn (v.2 f.j) else 1)) := by
    have iff' (c : U) : L.row r c = t ↔ p r = c := by
      rw [← show L.row r (p r) = t from hit L t r,(L.row r).injective.eq_iff,eq_comm]
    simp only [iff']
    by_cases i : p r = f.i
    · simp [i,f.ij]
    by_cases j : p r = f.j
    · simp [j,f.ij.symm]
    have a := away r (by simp [block,i,j])
    simp [i,j,a,unit]
  have outside (r : U) (d : r ∉ ({f.a,f.b} : Finset U)) : v.1 r = v.2 (p r) :=
    away r (fun o => d (by simpa using o.1))
  constructor
  · rw [← Equiv.sum_comp p (fun c => sgn (v.2 c)),← sum_sub_distrib,
      ← sum_subset (subset_univ ({f.a,f.b} : Finset U))
        (fun r _ d => sub_eq_zero.mpr (congrArg sgn (outside r d))),
      sum_pair f.ab,(row f.a).1,(row f.b).1,g.2.1]
    rfl
  · unfold parity
    rw [← Equiv.prod_comp p (fun c => sgn (v.2 c)),← prod_mul_distrib,
      ← prod_subset (subset_univ ({f.a,f.b} : Finset U))
        (fun r _ d => by rw [outside r d,unit]),
      prod_pair f.ab,(row f.a).2,(row f.b).2,g.2.1]
    simp [sgn]

def table (L : Latin U) (v : Flags U) : Prop :=
  (v.1 f.b = true ∧ v.2 f.i = false ∧ v.2 f.j = true ∧ parity v = 1 ∧ (f.A L ∨ f.B L)) ∨
  (v.1 f.b = true ∧ v.2 f.i = true ∧ v.2 f.j = false ∧ parity v = 1 ∧ (f.A L ∨ f.C L)) ∨
  (v.1 f.b = false ∧ v.2 f.i = true ∧ v.2 f.j = true ∧ parity v = -1 ∧ (f.B L ∨ f.C L))

lemma classify (L : Latin U) (v : Flags U) (h : f.ok L) (g : f.good (f.graph L) v) :
    f.table L v := by
  have x := (f.ledger L v g f.x (.inl rfl)).1
  obtain ⟨z,s⟩ := f.ledger L v g f.z (.inr rfl)
  have e := x.symm.trans z
  have d := g.2.2
  clear x z
  unfold table
  rcases h with t|t|t <;>
    simp only [t.1,t.2.1,t.2.2.1,t.2.2.2,ite_true,ite_false,
      f.xy.symm,f.xz,f.yz,f.xz.symm,eq_self] at e s <;>
    cases r : v.1 f.b <;> cases i : v.2 f.i <;> cases j : v.2 f.j <;>
    simp [sgn,r,i,j] at e s d ⊢ <;> simp [s,t]

def flip (x z : U) (q : Bool) : Perm U := if q then swap x z else 1
def turn (u w a b : U) (q : Bool) (r : U) : Perm U :=
  if r=u ∨ r=w then flip a b q else 1

def rows (L : Latin U) (v : Flags U) : Board U :=
  fun r => flip f.x f.z (v.1 r) * L.row r * turn f.a f.b f.i f.j (v.2 f.i) r

def cols (L : Latin U) (v : Flags U) : Board U :=
  fun c => flip f.x f.z (v.2 c) * L.col c * turn f.i f.j f.a f.b (v.2 f.i) c

omit [Fintype U] in
lemma out_row (L : Latin U) (v : Flags U) (r c : U) (o : ¬ f.block r c) :
    f.rows L v r c = flip f.x f.z (v.1 r) (L.row r c) := by
  have e : turn f.a f.b f.i f.j (v.2 f.i) r c = c := by
    by_cases h : r=f.a ∨ r=f.b
    · obtain ⟨i,j⟩ := not_or.mp (fun w => o ⟨h,w⟩)
      cases t : v.2 f.i <;> simp [turn,h,flip,swap_apply_of_ne_of_ne i j]
    · simp [turn,h]
  simp only [rows,Perm.mul_apply,e]

omit [Fintype U] in
lemma out_col (L : Latin U) (v : Flags U) (r c : U) (o : ¬ f.block r c)
    (g : f.good (f.graph L) v) : f.rows L v r c = f.cols L v c r := by
  have e : turn f.i f.j f.a f.b (v.2 f.i) c r = r := by
    by_cases h : c=f.i ∨ c=f.j
    · obtain ⟨i,j⟩ := not_or.mp (fun w => o ⟨w,h⟩)
      cases t : v.2 f.i <;> simp [turn,h,flip,swap_apply_of_ne_of_ne i j]
    · simp [turn,h]
  rw [f.out_row L v r c o]
  simp only [cols,Perm.mul_apply,e,← L.agree]
  by_cases h : L.row r c = f.x ∨ L.row r c = f.z
  · rw [g.1 r c ⟨o,h⟩]
  obtain ⟨x,z⟩ := not_or.mp h
  cases u : v.1 r <;> cases w : v.2 c <;> simp [flip,swap_apply_of_ne_of_ne x z]

def after (L : Latin U) (v : Flags U) (p q s t : U) : Prop :=
  f.rows L v f.a f.i = p ∧ f.rows L v f.a f.j = q ∧
  f.rows L v f.b f.i = s ∧ f.rows L v f.b f.j = t ∧
  f.cols L v f.i f.a = p ∧ f.cols L v f.j f.a = q ∧
  f.cols L v f.i f.b = s ∧ f.cols L v f.j f.b = t

lemma corners (L : Latin U) (v : Flags U) (g : f.good (f.graph L) v) (h : f.table L v) :
    (f.A L ∧ parity v = 1 ∧ (f.after L v f.x f.y f.y f.z ∨ f.after L v f.y f.x f.z f.y)) ∨
    ((f.B L ∨ f.C L) ∧ ((parity v = 1 ∧ f.after L v f.x f.y f.y f.x) ∨
      (parity v = -1 ∧ (f.after L v f.x f.y f.y f.z ∨ f.after L v f.y f.x f.z f.y)))) := by
  have sy : swap f.x f.z f.y = f.y := swap_apply_of_ne_of_ne f.xy.symm f.yz
  rcases h with ⟨b,i,j,p,d|d⟩ | ⟨b,i,j,p,d|d⟩ | ⟨b,i,j,p,d|d⟩ <;>
    simp [after,rows,cols,turn,flip,Perm.mul_apply,g.2.1,b,i,j,p,← L.agree,sy,d,
      d.1,d.2.1,d.2.2.1,d.2.2.2]

lemma fits (L : Latin U) (v : Flags U) (h : f.ok L) (g : f.good (f.graph L) v) :
    ∀ r c, f.rows L v r c = f.cols L v c r := by
  intro r c
  by_cases o : f.block r c
  · have d := f.corners L v g (f.classify L v h g)
    have same (p q s t : U) (e : f.after L v p q s t) :
        f.rows L v r c = f.cols L v c r := by
      rcases o with ⟨rfl|rfl,rfl|rfl⟩ <;> unfold after at e <;> grind
    rcases d with ⟨_,_,e|e⟩|⟨_,⟨_,e⟩|⟨_,e|e⟩⟩ <;> exact same _ _ _ _ e
  exact f.out_col L v r c o g

noncomputable def jump (L : Latin U) (h : f.ok L) : Latin U :=
  ⟨f.rows L (f.pick (f.graph L)), f.cols L (f.pick (f.graph L)),
    f.fits L _ h (f.good_pick L h)⟩

lemma stable (L : Latin U) (h : f.ok L) : f.graph (f.jump L h) = f.graph L := by
  funext r c
  apply propext
  unfold graph
  refine and_congr_right fun o => ?_
  let v := f.pick (f.graph L)
  change (f.rows L v r c = f.x ∨ f.rows L v r c = f.z) ↔ _
  rw [f.out_row L v r c o]
  cases t : v.1 r <;> simp [flip,swap_apply_eq_iff,or_comm]

lemma back (L : Latin U) (h : f.ok L) (k : f.ok (f.jump L h)) :
    f.jump (f.jump L h) k = L := by
  apply byRow
  intro r c
  change f.rows (f.jump L h) (f.pick (f.graph (f.jump L h))) r c = _
  rw [f.stable L h]
  let v := f.pick (f.graph L)
  let s := flip f.x f.z (v.1 r)
  let t := turn f.a f.b f.i f.j (v.2 f.i) r
  have ss : s * s = 1 := by unfold s; cases v.1 r <;> simp [flip]
  have tt : t * t = 1 := by
    unfold t turn
    split
    · cases v.2 f.i <;> simp [flip]
    · simp
  change (s * (s * L.row r * t) * t) c = L.row r c
  rw [← mul_assoc,← mul_assoc,ss,one_mul,mul_assoc,tt,mul_one]

lemma line_sign (x z u w a b : U) (xz : x ≠ z) (uw : u ≠ w) (ab : a ≠ b)
    (p : Board U) (d : U → Bool) (q : Bool) :
    sg ℤ (fun r => flip x z (d r) * p r * turn u w a b q r) =
    (∏ r, sgn (d r)) * sg ℤ p := by
  have sf (r : U) : (Perm.sign (flip x z (d r)) : ℤ) = sgn (d r) := by
    cases d r <;> simp [flip,sgn,Perm.sign_swap xz]
  have st : (∏ r, (Perm.sign (turn u w a b q r) : ℤ)) = 1 := by
    rw [← prod_subset (subset_univ ({u,w} : Finset U))
      (fun r _ h => by have n : ¬ (r = u ∨ r = w) := by simpa using h
                       simp [turn,n]),prod_pair uw]
    cases q <;> simp [turn,flip,Perm.sign_swap ab]
  simp only [sg,Int.cast_id,map_mul,Units.val_mul,prod_mul_distrib,sf,st,mul_one]

lemma change_sign (L : Latin U) (h : f.ok L) :
    (f.jump L h).score = parity (f.pick (f.graph L)) * L.score := by
  let v := f.pick (f.graph L)
  change sg ℤ (f.rows L v) * sg ℤ (f.cols L v) = parity v * (sg ℤ L.row * sg ℤ L.col)
  unfold rows cols parity
  rw [line_sign _ _ _ _ _ _ f.xz f.ab f.ij,line_sign _ _ _ _ _ _ f.xz f.ij f.ab]
  ring

noncomputable def wt (L : Latin U) : ℤ := if f.A L then L.score else -L.score

lemma image (L : Latin U) (h : f.ok L) :
    f.ok (f.jump L h) ∧ f.wt L + f.wt (f.jump L h) = 0 := by
  let v := f.pick (f.graph L)
  have g := f.good_pick L h
  have next (p q s t : U) (d : f.after L v p q s t) : f.tile (f.jump L h) p q s t :=
    ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1⟩
  have no (M : Latin U) (d : f.B M ∨ f.C M) : ¬ f.A M := by
    intro a
    exact d.elim (fun b => f.xz (a.2.2.2.symm.trans b.2.2.2)) (fun c => f.xy (a.1.symm.trans c.1))
  have sc : (f.jump L h).score = parity v * L.score := f.change_sign L h
  unfold wt
  rcases f.corners L v g (f.classify L v h g) with ⟨a,p,t⟩|⟨d,⟨p,t⟩|⟨p,t⟩⟩
  · have e : f.B (f.jump L h) ∨ f.C (f.jump L h) :=
      t.imp (next _ _ _ _) (next _ _ _ _)
    exact ⟨.inr e,by rw [ite_eq_left a,ite_eq_right (no _ e),sc,p]; simp⟩
  · have e : f.A (f.jump L h) := next _ _ _ _ t
    exact ⟨.inl e,by rw [ite_eq_right (no _ d),ite_eq_left e,sc,p]; simp⟩
  · have e : f.B (f.jump L h) ∨ f.C (f.jump L h) :=
      t.imp (next _ _ _ _) (next _ _ _ _)
    exact ⟨.inr e,by rw [ite_eq_right (no _ d),ite_eq_right (no _ e),sc,p]; simp⟩

theorem three_patterns : mass f.A = mass f.B + mass f.C := by
  have zero : (∑ L : Latin U with f.ok L, f.wt L) = 0 := by
    refine sum_involution (fun L m => f.jump L (mem_filter.mp m).2)
      (fun L m => (f.image L _).2) ?_ (fun L m =>
        mem_filter.mpr ⟨mem_univ _,(f.image L _).1⟩) (fun L m => f.back L _ _)
    intro L m ne e
    have z := (f.image L (mem_filter.mp m).2).2
    rw [e] at z
    omega
  rw [sum_filter] at zero
  apply sub_eq_zero.mp
  unfold mass
  rw [← sum_add_distrib,← sum_sub_distrib,← zero]
  refine sum_congr rfl fun L _ => ?_
  have ab : f.A L → ¬ f.B L := fun h d => f.xz (h.2.2.2.symm.trans d.2.2.2)
  have ac : f.A L → ¬ f.C L := fun h d => f.xy (h.1.symm.trans d.1)
  have bc : f.B L → ¬ f.C L := fun h d => f.xy (h.1.symm.trans d.1)
  by_cases a : f.A L
  · simp [ok,wt,a,ab a,ac a]
  by_cases b : f.B L
  · simp [ok,wt,a,b,bc b]
  by_cases c : f.C L <;> simp [ok,wt,a,b,c]

theorem twice (he : Even (Fintype.card U)) : mass f.A = 2 * mass f.B := by
  have e : mass f.B = mass f.C := by
    apply mass_equiv he 1 (swap f.i f.j) 1
    intro L
    simp only [B,C,tile,move,Perm.one_apply,one_mul,Perm.mul_apply,swap_apply_left,swap_apply_right]
    grind
  rw [f.three_patterns,← e,two_mul]

end Frame
end PrimeRota.Switch

#print axioms PrimeRota.Switch.Frame.three_patterns
#print axioms PrimeRota.Switch.Frame.twice
