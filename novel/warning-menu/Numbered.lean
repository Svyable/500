import Separation
import GapBound

/-! Number the two coordinates of each pair consecutively, then the
tag coordinates. This connects the construction to the general roster
bound without changing the order of play or losing any outages. -/
namespace Warning.Matched
open Seven
variable {k r : Nat}

def width (r : Nat) : Nat → Nat
  | 0 => r+1
  | n+1 => width r n + 2

theorem width_eq (k r : Nat) : width r k = 2*k+(r+1) := by
  induction k with
  | zero => simp [width]
  | succ k ih => rw [width,ih]; omega

def rest (x : Event (k+1) r) : Event k r := (fun i => x.1 i.succ,x.2)

def number (r : Nat) : (k : Nat) → Fin (width r k) → Site k r
  | 0, i => .inr i
  | k+1, i => Fin.cases (motive := fun _ => Site (k+1) r) (.inl (0,true))
      (Fin.cases (motive := fun _ => Site (k+1) r) (.inl (0,false)) fun j =>
        match number r k j with
        | .inl (z,b) => .inl (z.succ,b)
        | .inr z => .inr z) i

def flat (w : Event k r) (i : Fin (width r k)) := read w (number r k i)

private theorem afterPair (w : Event (k+1) r) (i : Fin (width r k)) :
    flat w i.succ.succ = flat (rest w) i := by
  simp only [flat,number,Fin.cases_succ]
  cases number r k i with
  | inl p => cases p; rfl
  | inr => rfl

/-- Every outage on the numbered sites is legal in the paired presentation. -/
theorem onto (z : Fin (width r k) → Mode) : ∃ x : Event k r, flat x = z := by
  induction k with
  | zero => exact ⟨(fun i => Fin.elim0 i,z),rfl⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih (fun i => z i.succ.succ)
    let w : Event (k+1) r :=
      (Fin.cases (motive := fun _ => Pair) (z (0 : Fin (width r k+2)),z (Fin.succ (0 : Fin (width r k+1)))) u.1,u.2)
    refine ⟨w,?_⟩
    funext j
    change Fin (width r k + 2) at j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => rw [afterPair]; exact congrFun hu j

theorem faithful : Function.Injective (flat (k := k) (r := r)) := by
  induction k with
  | zero =>
    intro u v eq
    exact Prod.ext (funext fun i => Fin.elim0 i) eq
  | succ k ih =>
    intro u v eq
    have tail : rest u = rest v := by
      apply ih
      funext i
      rw [← afterPair,← afterPair,eq]
    have sameFlags := congrArg Prod.snd tail
    refine Prod.ext ?_ sameFlags
    funext i
    cases i using Fin.cases with
    | zero => exact Prod.ext (congrFun eq (0 : Fin (width r k+2))) (congrFun eq (Fin.succ (0 : Fin (width r k+1))))
    | succ i => exact congrFun (congrArg Prod.fst tail) i

private theorem countSum {n : Nat} (l : List (Fin n)) (u v : Fin n → Mode) :
    l.countP (fun i => decide (u i = v i)) = (l.map fun i => bit (v i) (u i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]
    by_cases h : u i = v i
    · simp [h,bit]
    · simp [h,Ne.symm h,bit]

private theorem peel {n : Nat} (u v : Fin (n+1) → Mode) :
    Gap.agreements u v = bit (v 0) (u 0) +
      Gap.agreements (fun i : Fin n => u i.succ) (fun i => v i.succ) := by
  simp only [Gap.agreements,countSum,List.finRange_succ,List.map_cons,List.sum_cons,
    List.map_map,Function.comp_def]

theorem overlap (u v : Event k r) : Gap.agreements (flat u) (flat v) = cost v u := by
  induction k with
  | zero =>
    change Gap.agreements u.2 v.2 = _
    simp [Gap.agreements,countSum,cost]
  | succ k ih =>
    refine (peel (n := width r k+1) (flat u) (flat v)).trans ?_
    rw [peel (n := width r k)]
    simp only [afterPair]
    rw [ih]
    change bit (v.1 0).1 (u.1 0).1 + (bit (v.1 0).2 (u.1 0).2 +
      cost (rest v) (rest u)) = cost v u
    simp only [cost,rest,List.finRange_succ (n := k),List.map_cons,List.map_map,
      Function.comp_def,List.sum_cons,hits,Nat.add_assoc]

theorem flatSharp {P : Type} (m : P → Event k r) {b : Nat}
    (h : Sharp (fun x p => cost (m p) x) b) :
    Sharp (Gap.risk (fun p => flat (m p))) b := by
  constructor
  · intro z
    obtain ⟨x,rfl⟩ := onto z
    simpa only [Gap.risk,overlap] using h.1 x
  · obtain ⟨x,hx⟩ := h.2
    exact ⟨flat x,fun p => by rw [Gap.risk,overlap]; exact hx p⟩

variable {t : Nat} (C : Code k r t)

theorem equalOverlap (p q : Plan k r) :
    Gap.agreements (flat (render C left p)) (flat (render C left q)) =
    Gap.agreements (flat (render C right p)) (flat (render C right q)) := by
  have iso : ∀ i j, hits (left i) (left j) = hits (right i) (right j) := by decide +kernel
  simp only [overlap,cost,render,iso]

/-- A single statement in the numbered-site model. Both menus share
the same roster. Each row can be recovered, and all summary data agree. -/
def WitnessAt (k r a₀ d : Nat) : Prop :=
  ∃ (A B : Plan k r → Fin (width r k) → Mode) (l : List (Plan k r)) (a : Nat),
    l.Nodup ∧ (∀ p, p ∈ l) ∧ Function.Injective A ∧ Function.Injective B ∧
    (∀ i v, l.countP (fun p => decide (A p i = v)) =
      l.countP (fun p => decide (B p i = v))) ∧
    (∀ p q, Gap.agreements (A p) (A q) = Gap.agreements (B p) (B q)) ∧
    Sharp (Gap.risk A) a ∧ Sharp (Gap.risk B) 0 ∧ a₀ ≤ a ∧ 2^d ≤ l.length

theorem numbered {b d : Nat} (sep : Separation k r t b)
    (size : d + (2*k+(r+1)) ≤ 3*b) : WitnessAt k r b d := by
  obtain ⟨D,l,ndx,nd,full,injA,injB,counts,_,ha,hb,low⟩ := sep
  let A := fun p => flat (render D left p)
  let B := fun p => flat (render D right p)
  have a : Sharp (Gap.risk A) ndx := flatSharp (render D left) ha
  have z : Sharp (Gap.risk B) 0 := flatSharp (render D right) hb
  have floor := Gap.zeroCost A B (equalOverlap D) a z l full
  rw [width_eq] at floor
  refine ⟨A,B,l,ndx,nd,full,fun _ _ h => injA (faithful h),
    fun _ _ h => injB (faithful h),fun i => counts (number r k i),equalOverlap D,a,z,low,?_⟩
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : d ≤ 3*ndx-(2*k+(r+1)))) floor

set_option maxRecDepth 30000 in
theorem gap_and_size : width 8 10000 = 20009 ∧ WitnessAt 10000 8 9486 8449 := by
  exact ⟨width_eq _ _,numbered above474.1 (by decide)⟩

end Warning.Matched
