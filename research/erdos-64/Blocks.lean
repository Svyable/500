import Seed
namespace Blocks
open Eight

structure Board where
  m : Nat
  d : Nat
  bits : Nat
  used : Nat
  double : Nat
  full : Nat
  pivot : Nat
  low : Nat
  deriving DecidableEq

def triple (i j k : Nat) := 2^i ||| 2^j ||| 2^k
def cell (b : Board) (i j : Nat) := b.bits.testBit (64*i+j)
def col (b : Board) (i : Nat) := (b.bits >>> (64*i)) % (2^64)
def put (b : Board) (x y z : Nat) : Board :=
  let t := triple x y z
  ⟨max b.m (z+1), b.d+1,
    b.bits ||| triple (64*x+b.d) (64*y+b.d) (64*z+b.d),
    b.used ||| t,b.double ||| (b.used &&& t),b.full ||| (b.double &&& t), x,y+1⟩

theorem triple_iff {i j k t} : (triple i j k).testBit t = true ↔ t = i ∨ t = j ∨ t = k := by
  simp only [triple,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq];grind

theorem col_cell {b i j} (h : j < 64) : (col b i).testBit j = cell b i j := by
  unfold col cell; rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]; simp [h]

theorem previous {b : Board} {x y z i j} (h : j < b.d) (hd : b.d < 64) :
    cell (put b x y z) i j = cell b i j := by
  simp only [cell,put,Nat.testBit_or]
  have t : ¬ (triple (64*x+b.d) (64*y+b.d) (64*z+b.d)).testBit (64*i+j) = true := by
    rw [triple_iff]; omega
  simp [t]

variable {n : Nat} {G : Graph n} {b : Board} {P Q : Nat → V n} {x y z : Nat}

def New (b : Board) (Q : Nat → V n) (a : V n) := ∀ j, j < b.d → a ≠ Q j
def Clear (G : Graph n) (b : Board) (P Q : Nat → V n) (x : Nat) :=
  x = b.pivot → ∀ a, New b Q a → G.E (P x) a → ∀ i, i < n → i ≠ x → G.E (P i) a → b.low ≤ i

structure Model (G : Graph n) (b : Board) (P Q : Nat → V n) : Prop where
  cap : n ≤ 50
  pts : b.m ≤ n
  dep : b.d ≤ n
  inj : ∀ i j, i < n → j < n → P i = P j → i = j
  onto : ∀ i, i < n → ∀ v : V n, v.1 = (P i).1 → ∃ j, j < n ∧ P j = v
  color : ∀ i j, i < n → j < n → (P i).1 = (P j).1
  distinct : ∀ i j, i < b.d → j < b.d → Q i = Q j → i = j
  side : ∀ i j, i < n → j < b.d → (Q j).1 = !(P i).1
  blank : ∀ i j, i < n → b.d ≤ j → j < 64 → cell b i j = false
  exactEdge : ∀ i j, i < n → j < b.d → (G.E (P i) (Q j) ↔ cell b i j = true)
  fresh : ∀ i j, b.m ≤ i → i < n → j < b.d → ¬ G.E (P i) (Q j)
  one : ∀ i, i < n → b.used.testBit i = true → ∃ j, j < b.d ∧ G.E (P i) (Q j)
  two : ∀ i, i < n → b.double.testBit i = true →
    ∃ j k, j < b.d ∧ k < b.d ∧ j ≠ k ∧ G.E (P i) (Q j) ∧ G.E (P i) (Q k)
  sat : ∀ i, i < n → b.full.testBit i = true → ∀ a, New b Q a → ¬ G.E (P i) a

def set (Q : Nat → V n) (d : Nat) (a : V n) := fun j => if j=d then a else Q j

theorem Model.insert (r : Model G b P Q) {a : V n} (free : New b Q a)
    (xx : x < b.m) (xy : x ≠ y) (xz : x ≠ z) (yz : y < z) (zn : z < n)
    (ex : G.E (P x) a) (ey : G.E (P y) a) (ez : G.E (P z) a) :
    Model G (put b x y z) P (set Q b.d a) := by
  let R := set Q b.d a
  have back (j) (hj : j < b.d) : R j = Q j := ite_eq_right (by omega)
  have now : R b.d = a := ite_eq_left rfl
  have m := r.pts
  have d := r.dep
  have cap := r.cap
  have nd (i j) (hi : i < b.d+1) (hj : j < b.d+1) (eq : R i = R j) : i = j := by
    by_cases u : i = b.d
    · subst i
      by_cases v : j = b.d
      · exact v.symm
      rw [now,back j (by omega)] at eq
      exact False.elim (free _ (by omega) eq)
    rw [back i (by omega)] at eq
    by_cases v : j = b.d
    · subst j
      rw [now] at eq
      exact False.elim (free _ (by omega) eq.symm)
    rw [back j (by omega)] at eq
    exact r.distinct _ _ (by omega) (by omega) eq
  have size : b.d+1 ≤ n := by
    let f := fun i => (R i).2
    have adj (j) (hj : j < b.d+1) : (R j).1 = a.1 := by
      by_cases e : j = b.d
      · rw [e,now]
      -- Block labels must have the same colour.
      rw [back j (by omega)]
      exact r.side x j (by omega) (by omega) |>.trans (G.side ex).symm
    have t : ((List.range (b.d+1)).map f).Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range] at eq
      simp only [List.length_map,List.length_range] at hi hj
      exact (Nat.ne_of_lt lt) (nd i j hi hj (Prod.ext ((adj i hi).trans (adj j hj).symm) eq))
    simpa using t.length_le_of_subset (l₂:=List.finRange n) (fun _ _ => List.mem_finRange _)
  have peq {i j} (hi : i < n) (hj : j < n) (ne : i ≠ j) : P i ≠ P j :=
    fun e => ne (r.inj i j hi hj e)
  have hit (i) (hi : i < n) : G.E (P i) a ↔ i=x ∨ i=y ∨ i=z := by
    constructor
    · intro e
      apply Classical.byContradiction
      intro h
      exact Grow.star (G.symm e) (G.symm ex) (G.symm ey) (G.symm ez)
        (peq hi (by omega) (by omega)) (peq hi (by omega) (by omega))
        (peq hi zn (by omega)) (peq (by omega) (by omega) xy) (peq (by omega) zn xz)
        (peq (by omega) zn (by omega))
    rintro (rfl|rfl|rfl) <;> assumption
  refine ⟨cap,show max b.m (z+1) ≤ n by omega,size,r.inj,r.onto,r.color,nd,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hi hj
    change j < b.d+1 at hj
    change (R j).1 = _
    by_cases q : j = b.d
    · rw [q,now,G.side ex,r.color x i (by omega) hi]
    rw [back j (by omega)]
    exact r.side _ _ hi (by omega)
  · intro i j hi hj u
    change b.d+1 ≤ j at hj
    have f := r.blank i j hi (by omega) u
    have t : ¬ (triple (64*x+b.d) (64*y+b.d) (64*z+b.d)).testBit (64*i+j) = true := by
      rw [triple_iff];omega
    unfold cell at f
    simp [cell,put,Nat.testBit_or,f,t]
  · intro i j hi hj
    change j < b.d+1 at hj
    change G.E (P i) (R j) ↔ _
    by_cases u : j = b.d
    · subst j
      rw [now,hit i hi]
      simp only [cell,put,Nat.testBit_or,Bool.or_eq_true,triple_iff]
      have absent := r.blank i b.d hi (by omega) (by omega)
      unfold cell at absent
      rw [absent];simp only [Bool.false_eq_true,false_or];omega
    rw [back j (by omega),previous (by omega) (by omega)]
    exact r.exactEdge _ _ hi (by omega)
  · intro i j m' hi hj
    change max b.m (z+1) ≤ i at m'
    change j < b.d+1 at hj
    change ¬ G.E (P i) (R j)
    by_cases u : j = b.d
    · subst j;rw [now,hit i hi];omega
    rw [back j (by omega)]
    exact r.fresh i j (by omega) hi (by omega)
  · intro i hi h
    simp only [put,Nat.testBit_or,Bool.or_eq_true,triple_iff] at h
    rcases h with u|u
    · obtain ⟨j,hj,e⟩ := r.one i hi u
      exact ⟨j,Nat.lt_succ_of_lt hj,by rw [show set Q b.d a j = _ from back _ hj];exact e⟩
    exact ⟨b.d,Nat.lt_succ_self _,by rw [show set Q b.d a b.d = a from now];exact (hit i hi).2 u⟩
  · intro i hi h
    simp only [put,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,triple_iff] at h
    rcases h with u|⟨t,u⟩
    · obtain ⟨j,k,hj,hk,ne,e,f⟩ := r.two i hi u
      refine ⟨j,k,Nat.lt_succ_of_lt hj,Nat.lt_succ_of_lt hk,ne,?_⟩
      rw [show set Q b.d a j = _ from back _ hj,show set Q b.d a k = _ from back _ hk]
      exact ⟨e,f⟩
    obtain ⟨j,hj,e⟩ := r.one _ hi t
    refine ⟨j,b.d,Nat.lt_succ_of_lt hj,Nat.lt_succ_self _,by omega,?_⟩
    rw [show set Q b.d a j = _ from back _ hj,show set Q b.d a b.d = a from now]
    exact ⟨e,(hit i hi).2 u⟩
  · intro i hi h v new e
    have old (j) (hj : j < b.d) : v ≠ Q j := by
      rw [← back j hj]
      exact new _ (Nat.lt_succ_of_lt hj)
    simp only [put,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,triple_iff] at h
    rcases h with u|⟨t,u⟩
    · exact r.sat _ hi u _ old e
    obtain ⟨j,k,hj,hk,ne,f,l⟩ := r.two _ hi t
    have va : v ≠ a := by rw [← now]; exact new _ (Nat.lt_succ_self _)
    exact Grow.star e ((hit i hi).2 u) f l va (old _ hj) (old _ hk) (free _ hj)
      (free _ hk) (fun eq => ne (r.distinct _ _ hj hk eq))
