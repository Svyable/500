import Canon
import Trail
namespace Blocks
open Eight
variable {n : Nat} {G : Graph n} {b : Board} {P Q : Nat → V n} {x y z : Nat} {a : V n}

-- A multiple of eight carries a smaller twin and a common block.
def twin (b : Board) (x j u : Nat) : Bool :=
  let i := u%64
  let k := u/64
  decide (i < j) && decide (floorAt b x ≤ i) && i != x && !b.full.testBit i &&
    decide (k < b.d) && cell b i k && col b i == col b j

theorem noTwin (h : Move G b x y z P Q a) (m : Best G b x y z)
    (no : Grow.Clean G) (j u) (hj : j=y ∨ j=z) (t : twin b x j u = true) : False := by
  simp only [twin,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true',beq_iff_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨lt,f⟩,d⟩,e⟩,kd⟩,hit⟩,eq⟩ := t
  have r := h.model
  have zn := h.zn
  have yz := h.yz
  have same (k) (hk : k < b.d) : G.E (P (u%64)) (Q k) ↔ G.E (P j) (Q k) := by
    have l : k < 64 := by have := r.dep;have := r.cap;omega
    rw [r.exactEdge _ _ (by omega) hk,r.exactEdge _ _ (by omega) hk,← col_cell l,← col_cell l,eq]
  apply canonical h m hj lt d.symm _ f e same
  intro g
  have edge := (r.exactEdge _ _ (by omega) kd).mpr hit
  have edge' := (same _ kd).mp edge
  rw [g] at edge
  rw [show j=z by omega] at edge'
  have bad := linear no.four (h.free _ kd) h.ey edge h.ez edge'
  have := r.inj _ _ (by omega) zn bad
  omega

def discard (b : Board) (x j u : Nat) : Bool :=
  if u%8 == 0 then twin b x j (u/8) else forbid b x j u

theorem available (h : Move G b x y z P Q a) (m : Best G b x y z)
    (no : Grow.Clean G) (j u) (hj : j=y ∨ j=z) : discard b x j u = false := by
  apply Bool.eq_false_iff.mpr
  unfold discard
  split
  · exact noTwin h m no j (u/8) hj
  have yz := h.yz
  have zn := h.zn
  have xn := Nat.lt_of_lt_of_le h.xx h.model.pts
  have ej : G.E (P j) a := by rcases hj with rfl|rfl;exact h.ey;exact h.ez
  exact forbidden h.model no h.free xn (by omega) h.ex ej u

def keep (b : Board) (x : Nat) (ws : List Nat) (j : Nat) :=
  j != x && decide (floorAt b x ≤ j) && !b.full.testBit j &&
    !discard b x j (ws.getD j 0)

def pairs (b : Board) (cap x : Nat) (ws : List Nat) :=
  let pool := (List.range (min cap (b.m+2))).filter (keep b x ws)
  pool.flatMap fun i =>
    ((pool.filter fun j => decide (i ≤ b.m ∧ i < j ∧ j ≤ max b.m (i+1))).map fun j => (i,j))

theorem covers (h : Move G b x y z P Q a) (m : Best G b x y z)
    (no : Grow.Clean G) {cap} (sm : n ≤ cap) (l : floorAt b x ≤ b.m) (ws) :
    (y,z) ∈ pairs b cap x ws := by
  obtain ⟨a',d⟩ := h.bounds m l
  have f := h.low
  have yz := h.yz
  have zn := h.zn
  unfold pairs
  apply List.mem_flatMap.mpr
  refine ⟨y,?_,List.mem_map.mpr ⟨z,?_,rfl⟩⟩
  · simp only [List.mem_filter,List.mem_range,keep,Bool.and_eq_true,bne_iff_ne,
      Bool.not_eq_true',decide_eq_true_eq]
    exact ⟨by omega,⟨⟨h.xy.symm,f⟩,h.openY⟩,available h m no _ _ (.inl rfl)⟩
  simp only [List.mem_filter,List.mem_range,keep,Bool.and_eq_true,bne_iff_ne,
    Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨⟨by omega,⟨⟨h.xz.symm,by omega⟩,h.openZ⟩,available h m no _ _ (.inr rfl)⟩,a',yz,d⟩

def Live (cap : Nat) (b : Board) := ∃ (n : Nat) (G : Graph n) (P Q : Nat → V n),
  n ≤ cap ∧ Grow.Clean G ∧ Model G b P Q ∧ Clear G b P Q b.pivot

inductive Tree (P : Prop) where
  | node (x j k : Nat) (ws : List Nat) (cs : List (Tree P))
  | ban (w : Nat)
  | cut (cap : Nat) (b : Board) (proof : P → ¬ Live cap b)

def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x::xs,y::ys => f x y && zipAll f xs ys
  | _,_ => false

theorem child {α β : Type} (f : α → β → Bool) (l : List α) (s : List β)
    (h : zipAll f l s = true) (x : α) (m : x ∈ l) : ∃ y, f x y = true := by
  induction l generalizing s with
  | nil => contradiction
  | cons a l ih =>
    cases s with
    | nil => contradiction
    | cons b s =>
      simp only [zipAll,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨b,h.1⟩
      exact ih s h.2 u

def check {P : Prop} (cap : Nat) : Nat → Board → Tree P → Bool
  | 0,_,_ => false
  | _+1,b,.cut k s _ => cap == k && decide (s = b)
  | _+1,_,.ban _ => false
  | d+1,b,.node x j k ws cs =>
    decide (x < b.m) && decide (floorAt b x ≤ b.m) && col b x == (2^j ||| 2^k) &&
    zipAll (fun (y,z) t => match t with
      | .ban w => forbid b y z w
      | _ => check cap d (put b x y z) t) (pairs b cap x ws) cs

theorem sound {P : Prop} (cap : Nat) (d : Nat) (b : Board) (t : Tree P) (h : check cap d b t = true) :
    P → ¬ Live cap b := by
  intro input
  induction d generalizing b t with
  | zero => contradiction
  | succ d ih =>
    cases t with
    | cut k s proof =>
      simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      rw [h.1,← h.2]; exact proof input
    | ban => contradiction
    | node x j k ws cs =>
      simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨xx,l⟩,few⟩,ok⟩ := h
      rintro ⟨n,G,P,Q,le,no,r,cl⟩
      have clear : Clear G b P Q x := by intro e;subst x;exact cl rfl
      obtain ⟨y,z,⟨U,V',a,m⟩,best⟩ := start r clear xx j k few
      obtain ⟨t,success⟩ := child _ _ _ ok _ (covers m best no le l ws)
      have next := m.next best no.four
      have live : Live cap (put b x y z) := ⟨n,G,_,_,le,no,next⟩
      cases t with
      | ban w => exact forbidden m.model no m.free (Nat.lt_trans m.yz m.zn) m.zn m.ey m.ez w success
      | node => exact ih _ _ success live
      | cut => exact ih _ _ success live
end Blocks
