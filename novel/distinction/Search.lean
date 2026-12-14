import Atlas
set_option autoImplicit false
namespace Difference
variable {X : Type} {L : List X} {d : X → X → Nat} {o : X} {a b : X → Nat}

instance decArrow (d : X → X → Nat) (o : X) (a : X → Nat) (x y : X) :
    Decidable (decode d o a x y) := by unfold decode; infer_instance
instance decAllowed (D i : Nat) : Decidable (Allowed D i) := by unfold Allowed; infer_instance
instance decFace (d : X → X → Nat) (o : X) (a : X → Nat) (x y : X) (n : Nat) :
    Decidable (face d o a x y n) := by unfold face; infer_instance

def tally (L : List X) (p : X → Prop) [DecidablePred p] :=
  L.countP (fun z => decide (p z))

theorem tally_eq (p : X → Prop) [DecidablePred p] :
    tally L p = count L p := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x <;> simp [tally, count,h,Nat.add_comm] at ih ⊢ <;> exact ih

def checkRow (L : List X) (d : X → X → Nat) (o : X) (a : X → Nat) :=
  decide (a o = 0) && L.all fun x => L.all fun y =>
    let i := tally L (fun z => decode d o a z x ∧ ¬decode d o a z y)
    let j := tally L (fun z => decode d o a y z ∧ ¬decode d o a x z)
    decide (face d o a x y (i+j))

theorem checkRow_iff (all : Covers L) : checkRow L d o a = true ↔ Solution L d o a := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,tally_eq,
    Solution,deficit,loss,past,show ∀ u, u ∈ L from all,true_implies]

def choices (D : Nat) := (List.range (D+1)).filter (fun i => decide (Allowed D i))

variable [DecidableEq X]

def pool (d : X → X → Nat) (o : X) : List X → List (X → Nat)
  | [] => [fun _ => 0]
  | x::xs => (pool d o xs).flatMap fun f =>
      (choices (d o x)).map (fun i => fun y => if y = x then i else f y)

theorem pool_extends (K : List X) (h : ∀ x, a x ∈ choices (d o x)) :
    ∃ b ∈ pool d o K, ∀ x ∈ K, b x = a x := by
  induction K with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb,e⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a x,h x,rfl⟩⟩,?_⟩
    intro y hy
    split
    · rename_i p; rw [p]
    · rename_i p; exact e y ((List.mem_cons.mp hy).resolve_left p)

def rows (L : List X) (d : X → X → Nat) (o : X) :=
  (pool d o L).filter (checkRow L d o)

theorem rows_iff (all : Covers L) (m : IsMetric d) :
    a ∈ rows L d o ↔ Solution L d o a := by
  rw [rows,List.mem_filter,checkRow_iff all]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  have c (x : X) : a x ∈ choices (d o x) := by
    obtain ⟨i,p,t⟩ := pair_choices all m h o x
    unfold face at t
    rw [h.1,(m.zero o o).mpr rfl] at t
    have e : i = a x := by omega
    rw [e] at p
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (solution_bound m h x)),
      decide_eq_true p⟩
  obtain ⟨b,hb,e⟩ := pool_extends L c
  exact (show b = a from funext fun x => e x (all x)) ▸ hb

theorem search_exact (all : Covers L) (m : IsMetric d) (o : X) (R : X → X → Prop) :
    Realizes L d R ↔ ∃ a ∈ rows L d o, decode d o a = R := by
  simp only [classify all m o,rows_iff all m]

theorem impossible_iff (all : Covers L) (m : IsMetric d) (o : X) :
    (rows L d o).isEmpty = true ↔ ¬ ∃ R, Realizes L d R := by
  constructor
  · rintro p ⟨R,h⟩
    obtain ⟨a,ha,_⟩ := (search_exact all m o R).mp h
    rw [List.isEmpty_iff.mp p] at ha
    exact List.not_mem_nil ha
  · intro no
    rw [List.isEmpty_iff]
    cases h : rows L d o with
    | nil => rfl
    | cons a l =>
      have s : a ∈ rows L d o := by rw [h]; exact List.mem_cons_self
      exact False.elim (no ⟨_,solution_realizes m ((rows_iff all m).mp s)⟩)

omit [DecidableEq X] in
theorem same_or_reverse (all : Covers L) (m : IsMetric d)
    (p : Solution L d o a) (q : Solution L d o b) :
    (decode d o b = decode d o a ∨ decode d o b = rev (decode d o a)) ↔
      (b = a ∨ b = reflect d o a) := by
  obtain ⟨s,e⟩ := solution_duality all m p
  rw [← e]
  constructor
  · rintro (h|h)
    · exact Or.inl (by rw [← solution_row m q,h,solution_row m p])
    · exact Or.inr (by rw [← solution_row m q,h,solution_row m s])
  · rintro (rfl|rfl) <;> simp

def compareRows (L : List X) (a b : X → Nat) := L.all fun x => decide (a x = b x)

omit [DecidableEq X] in
theorem compareRows_iff (all : Covers L) : compareRows L a b = true ↔ a = b := by
  simp only [compareRows,List.all_eq_true,show ∀ u, u ∈ L from all,true_implies,decide_eq_true_eq,funext_iff]

def ambiguous (L : List X) (d : X → X → Nat) (o : X) :=
  let xs := rows L d o
  xs.any fun a => xs.any fun b =>
    !(compareRows L b a || compareRows L b (reflect d o a))

def Collision (L : List X) (d : X → X → Nat) :=
  ∃ R S, Realizes L d R ∧ Realizes L d S ∧ ¬ (S = R ∨ S = rev R)

theorem ambiguous_iff (all : Covers L) (m : IsMetric d) (o : X) :
    ambiguous L d o = true ↔ Collision L d := by
  simp only [ambiguous,List.any_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    Ne, Bool.or_eq_true, compareRows_iff all, rows_iff all m]
  constructor
  · rintro ⟨a,p,b,q,n⟩
    exact ⟨_,_,solution_realizes m p,solution_realizes m q,mt (same_or_reverse all m p q).mp n⟩
  · rintro ⟨R,S,p,q,n⟩
    obtain ⟨a,h,rfl⟩ := (classify all m o).mp p
    obtain ⟨b,g,rfl⟩ := (classify all m o).mp q
    exact ⟨a,h,b,g,mt (same_or_reverse all m h g).mpr n⟩

def rigid (L : List X) (d : X → X → Nat) (o : X) :=
  !(rows L d o).isEmpty && !(ambiguous L d o)

-- An exhaustive and exclusive third outcome. This includes the antichain
-- when it is the sole realization.
theorem rigid_iff (all : Covers L) (m : IsMetric d) (o : X) :
    rigid L d o = true ↔
    ∃ R, Realizes L d R ∧ ∀ S, Realizes L d S → S = R ∨ S = rev R := by
  simp only [rigid,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    impossible_iff all m,ambiguous_iff all m]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨R,p⟩ := Classical.byContradiction e
    exact ⟨R,p,fun S q => Classical.byContradiction (fun g => h ⟨R,S,p,q,g⟩)⟩
  · rintro ⟨R,p,h⟩
    refine ⟨fun n => n ⟨R,p⟩,?_⟩
    rintro ⟨U,V,u,v,n⟩
    apply n
    rcases h U u with rfl | e
    · exact h V v
    · rw [e]
      have f : rev (rev R) = R := rfl
      rw [f,or_comm]
      exact h V v

end Difference
