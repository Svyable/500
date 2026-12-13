import Core
set_option autoImplicit false

namespace Distinction.Joint
variable {X V H : Type} {k N : Nat}

/-- Every seed can be transported to every other seed by a commuting map
which preserves the seed family. No invertibility or score preservation required. -/
def Transports (T : X → X) (seed : Fin k → X) :=
  ∀ a b, ∃ (g : X → X) (f : Fin k → Fin k),
    (∀ x, g (T x) = T (g x)) ∧ f a = b ∧ ∀ c, g (seed c) = seed (f c)

def Rising (T : X → X) (seed : Fin k → X) (S : X → Nat) (N : Nat) :=
  ∀ a i, i < N → S (orbit T (seed a) i) < S (orbit T (seed a) (i+1))

def Terminal (T : X → X) (seed : Fin k → X) (N : Nat) :=
  ∀ a b, orbit T (seed a) N = orbit T (seed b) N → a = b

theorem transport_history (T g : X → X) (seed : Fin k → X) (f : Fin k → Fin k)
    (comm : ∀ x, g (T x) = T (g x)) (act : ∀ c, g (seed c) = seed (f c))
    (c : Fin k) (i : Nat) :
    g (orbit T (seed c) i) = orbit T (seed (f c)) i := by
  induction i with
  | zero => exact act c
  | succ i ih => simp only [orbit, comm, ih]

theorem earlier (T : X → X) (seed : Fin k → X) (S : X → Nat)
    (rise : Rising T seed S N) (a : Fin k) (i j : Nat) (lt : i < j) (hj : j ≤ N) :
    S (orbit T (seed a) i) < S (orbit T (seed a) j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := rise a j (by omega)
    by_cases e : i = j
    · exact e.symm ▸ h
    · exact Nat.lt_trans (ih (by omega) (by omega)) h

-- A clock overlap would induce strict descent on a finite set of seeds.
theorem transport_no_offset (T : X → X) (seed : Fin k → X) (S : X → Nat)
    (symm : Transports T seed) (rise : Rising T seed S N)
    (a b : Fin k) (i j : Nat) (lt : i < j) (hj : j ≤ N) :
    orbit T (seed a) i ≠ orbit T (seed b) j := by
  intro eq
  obtain ⟨g,f,comm,ab,act⟩ := symm a b
  have shiftEq (n : Nat) :
      orbit T (seed (orbit f a n)) i = orbit T (seed (orbit f a (n+1))) j := by
    induction n with
    | zero => simpa only [orbit, ab] using eq
    | succ n ih =>
      have h := congrArg g ih
      rw [transport_history T g seed f comm act, transport_history T g seed f comm act] at h
      exact h
  apply no_strict (List.finRange k) (orbit f a) (fun _ => List.mem_finRange _)
    (fun c => S (orbit T (seed c) i)) (fun x y => y < x) (fun _ => Nat.lt_irrefl _)
    (fun _ _ _ u v => Nat.lt_trans v u)
  intro n
  change S (orbit T (seed (orbit f a (n+1))) i) < S (orbit T (seed (orbit f a n)) i)
  rw [shiftEq n]
  exact earlier T seed S rise _ i j lt hj

def Stopped (T : X → X) (seed : Fin k → X) (N : Nat) :=
  ∀ a, T (orbit T (seed a) N) = orbit T (seed a) N

theorem stop_no_offset (T : X → X) (seed : Fin k → X) (S : X → Nat)
    (stop : Stopped T seed N) (rise : Rising T seed S N)
    (a b : Fin k) (i j : Nat) (lt : i < j) (hj : j ≤ N) :
    orbit T (seed a) i ≠ orbit T (seed b) j := by
  intro eq
  have lock (d : Nat) : orbit T (seed a) (i+d) = orbit T (seed b) (j+d) := by
    induction d with
    | zero => exact eq
    | succ d ih => exact congrArg T ih
  have hit := lock (N-j)
  rw [show j+(N-j) = N by omega] at hit
  have step := rise a (i+(N-j)) (by omega)
  rw [orbit,hit,stop b] at step
  exact Nat.lt_irrefl _ step

theorem no_offset (T : X → X) (seed : Fin k → X) (S : X → Nat)
    (guard : Transports T seed ∨ Stopped T seed N) (rise : Rising T seed S N)
    (a b : Fin k) (i j : Nat) (lt : i < j) (hj : j ≤ N) :
    orbit T (seed a) i ≠ orbit T (seed b) j := by
  cases guard with
  | inl h => exact transport_no_offset T seed S h rise a b i j lt hj
  | inr h => exact stop_no_offset T seed S h rise a b i j lt hj

theorem joint_injection (T : X → X) (seed : Fin k → X) (S : X → Nat)
    (symm : Transports T seed ∨ Stopped T seed N) (rise : Rising T seed S N) (endpoints : Terminal T seed N)
    (a b : Fin k) (i j : Nat) (hi : i ≤ N) (hj : j ≤ N)
    (eq : orbit T (seed a) i = orbit T (seed b) j) : a = b ∧ i = j := by
  have same : i = j := by
    by_cases lt : i < j
    · exact False.elim (no_offset T seed S symm rise a b i j lt hj eq)
    by_cases gt : j < i
    · exact False.elim (no_offset T seed S symm rise b a j i gt hi eq.symm)
    omega
  subst j
  have lock (d : Nat) : orbit T (seed a) (i+d) = orbit T (seed b) (i+d) := by
    induction d with
    | zero => exact eq
    | succ d ih => exact congrArg T ih
  exact ⟨endpoints a b (by simpa only [show i+(N-i) = N by omega] using lock (N-i)), rfl⟩

def visits [DecidableEq V] (v : Nat → V) (z : V) (n : Nat) :=
  (List.range n).filter (fun i => decide (v i = z))

def rectangle (k : Nat) (times : List Nat) :=
  (List.finRange k).flatMap (fun a => times.map (fun t => (a,t)))

theorem rectangle_size (k : Nat) (times : List Nat) :
    (rectangle k times).length = k * times.length := by
  rw [rectangle, List.length_flatMap]
  simp only [List.length_map]
  change ((List.finRange k).map (Function.const _ times.length)).sum = _
  rw [List.map_const, List.sum_replicate_nat, List.length_finRange]

theorem rectangle_unique (times : List Nat) (ht : times.Nodup) (as' : List (Fin k))
    (ha : as'.Nodup) :
    (as'.flatMap (fun a => times.map (fun t => (a,t)))).Nodup := by
  induction as' with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ha
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) ht),
      ih tail, ?_⟩
    intro x hx y hy eq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
    exact fresh ((show b = a from (congrArg Prod.fst eq).symm) ▸ hb)

-- Only the final states need to disclose the seed.
structure Run (k N : Nat) (v : Nat → V) (H : Type) where
  T : V × H → V × H
  seed : Fin k → V × H
  S : V × H → Nat
  rise : Rising T seed S N
  endpoints : Terminal T seed N
  visible : ∀ a i, i ≤ N → (orbit T (seed a) i).1 = v i

variable [DecidableEq V] {v : Nat → V}

theorem visit_spec (v : Nat → V) (z : V) (i : Nat) :
    i ∈ visits v z (N+1) ↔ i ≤ N ∧ v i = z := by
  simp [visits, Nat.lt_succ_iff]

theorem memory_lower (r : Run k N v H)
    (guard : Transports r.T r.seed ∨ Stopped r.T r.seed N) (inventory : List H)
    (covers : ∀ h, h ∈ inventory) (z : V) :
    k * (visits v z (N+1)).length ≤ inventory.length := by
  let times := visits v z (N+1)
  let pairs := rectangle k times
  let store := fun x : Fin k × Nat => (orbit r.T (r.seed x.1) x.2).2
  have mem (x : Fin k × Nat) (hx : x ∈ pairs) : x.2 ≤ N ∧ v x.2 = z := by
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (visit_spec _ _ _).mp hi
  have hn : pairs.Nodup := rectangle_unique times
    (List.Pairwise.filter _ List.nodup_range) _ (List.nodup_finRange k)
  have hd : (pairs.map store).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hn
    intro x y hx hy ne eq
    obtain ⟨ix,vx⟩ := mem x hx
    obtain ⟨iy,vy⟩ := mem y hy
    have same : orbit r.T (r.seed x.1) x.2 = orbit r.T (r.seed y.1) y.2 :=
      Prod.ext (by rw [r.visible _ _ ix, r.visible _ _ iy, vx, vy]) eq
    obtain ⟨a,b⟩ := joint_injection r.T r.seed r.S guard r.rise r.endpoints _ _ _ _ ix iy same
    exact ne (Prod.ext a b)
  have out := hd.length_le_of_subset (l₂ := inventory) (fun {_} _ => covers _)
  rw [List.length_map, rectangle_size] at out
  exact out

theorem count_step (v : Nat → V) (z : V) (n : Nat) :
    (visits v z (n+1)).length = (visits v z n).length + if v n = z then 1 else 0 := by
  by_cases e : v n = z <;> simp [visits, List.range_succ, e]

theorem count_mono (v : Nat → V) (z : V) (i j : Nat) (le : i ≤ j) :
    (visits v z i).length ≤ (visits v z j).length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, count_step]
    omega

-- Assign each visit its zero-based occurrence number, reusing slots across symbols.
theorem timestamp {m : Nat} (bound : ∀ z, (visits v z (N+1)).length ≤ m) :
    ∃ (slot : Nat → Fin m) (read : V × Fin m → Nat),
      ∀ i, i ≤ N → read (v i, slot i) = i := by
  have small (i : Nat) (hi : i ≤ N) : (visits v (v i) i).length < m := by
    have a := count_mono v (v i) (i+1) (N+1) (by omega)
    rw [count_step v (v i) i, ite_eq_left rfl] at a
    exact Nat.lt_of_succ_le (Nat.le_trans a (bound _))
  let slot := fun i => if h : i ≤ N then (⟨_,small i h⟩ : Fin m) else ⟨0, by
    have a := small 0 (Nat.zero_le _)
    omega⟩
  have diff (i j : Nat) (lt : i < j) (hj : j ≤ N) (e : v i = v j) :
      slot i ≠ slot j := by
    have a := count_mono v (v j) (i+1) j lt
    rw [count_step v (v j) i, ite_eq_left e, ← e] at a
    intro h
    have eq := congrArg Fin.val h
    simp only [slot, dite_eq_left (show i ≤ N by omega), dite_eq_left hj] at eq
    rw [← e] at eq
    omega
  classical
  let P := fun x : V × Fin m => fun i => i ≤ N ∧ (v i,slot i) = x
  let read := fun x => if h : ∃ i, P x i then Classical.choose h else 0
  refine ⟨slot,read,?_⟩
  intro i hi
  have ex : ∃ j, P (v i,slot i) j := ⟨i,hi,rfl⟩
  simp only [read, dite_eq_left ex]
  obtain ⟨hj,eq⟩ := Classical.choose_spec ex
  have ev : v (Classical.choose ex) = v i := congrArg Prod.fst eq
  have es : slot (Classical.choose ex) = slot i := congrArg Prod.snd eq
  by_cases lt : Classical.choose ex < i
  · exact False.elim (diff _ _ lt hi ev es)
  by_cases gt : i < Classical.choose ex
  · exact False.elim (diff _ _ gt hj ev.symm es.symm)
  omega

theorem realize {m : Nat} (k : Nat) (bound : ∀ z, (visits v z (N+1)).length ≤ m) :
    ∃ r : Run k N v (Fin k × Fin m), Transports r.T r.seed ∧ Stopped r.T r.seed N ∧
      ∀ (f : Fin k → Fin k) (z : V) (a : Fin k) (j : Fin m),
        r.T (z,f a,j) = (let y := r.T (z,a,j); (y.1,f y.2.1,y.2.2)) := by
  obtain ⟨slot,read,ok⟩ := timestamp bound
  let code := fun (a : Fin k) (i : Nat) => (v i,a,slot i)
  let S := fun x : V × Fin k × Fin m => read (x.1,x.2.2)
  let T := fun x : V × Fin k × Fin m => code x.2.1 (min N (S x + 1))
  let seed := fun a => code a 0
  have trace (a : Fin k) (i : Nat) (hi : i ≤ N) : orbit T (seed a) i = code a i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [orbit, ih (by omega)]
      change code a (min N (read (v i,slot i) + 1)) = _
      rw [ok i (by omega), Nat.min_eq_right hi]
  have symm : Transports T seed := by
    intro a b
    let f := fun c => if c = a then b else if c = b then a else c
    exact ⟨fun x => (x.1,f x.2.1,x.2.2),f,fun _ => rfl,by simp [f],fun _ => rfl⟩
  have rise : Rising T seed S N := by
    intro a i hi
    rw [trace a i (by omega), trace a (i+1) hi]
    change read (v i,slot i) < read (v (i+1),slot (i+1))
    rw [ok i (by omega),ok (i+1) hi]
    omega
  have ends : Terminal T seed N := by
    intro a b e
    rw [trace a N (by omega),trace b N (by omega)] at e
    exact congrArg (fun y : V × Fin k × Fin m => y.2.1) e
  have visible : ∀ a i, i ≤ N → (orbit T (seed a) i).1 = v i := by
    intro a i hi
    rw [trace a i hi]
  have stop : Stopped T seed N := by
    intro a
    rw [trace a N (by omega)]
    change code a (min N (read (v N,slot N)+1)) = code a N
    rw [ok N (by omega), Nat.min_eq_left (by omega)]
  exact ⟨⟨T,seed,S,rise,ends,visible⟩,symm,stop,fun _ _ _ _ => rfl⟩

def Fits (k N : Nat) (v : Nat → V) (budget : Nat) (stop : Bool := false) :=
  ∃ (H : Type) (inventory : List H), inventory.length ≤ budget ∧
    (∀ h, h ∈ inventory) ∧ ∃ r : Run k N v H,
      if stop then Stopped r.T r.seed N else Transports r.T r.seed

theorem budget_both (stop : Bool) (k N : Nat) (hk : 0 < k) (v : Nat → V) (budget : Nat) :
    Fits k N v budget stop ↔ ∀ z, k * (visits v z (N+1)).length ≤ budget := by
  constructor
  · rintro ⟨H,l,size,cover,r,cond⟩ z
    exact Nat.le_trans (memory_lower r (by cases stop <;> simp_all) l cover z) size
  · intro h
    let m := budget / k
    have bound (z : V) : (visits v z (N+1)).length ≤ m := by
      apply (Nat.le_div_iff_mul_le hk).mpr
      rw [Nat.mul_comm]
      exact h z
    obtain ⟨r,sy,st,_⟩ := realize k bound
    let l := (List.finRange k).flatMap (fun a => (List.finRange m).map (fun j => (a,j)))
    refine ⟨Fin k × Fin m,l,?_,?_,r,by cases stop <;> simp [sy,st]⟩
    · simp only [l, List.length_flatMap,List.length_map,List.length_finRange]
      change ((List.finRange k).map (Function.const _ m)).sum ≤ budget
      rw [List.map_const,List.sum_replicate_nat,List.length_finRange,Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    · rintro ⟨a,j⟩
      exact List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem exact_budget (k N : Nat) (hk : 0 < k) (v : Nat → V) (budget : Nat) :
    Fits k N v budget ↔ ∀ z, k * (visits v z (N+1)).length ≤ budget :=
  budget_both false k N hk v budget

theorem synchrony_equivalence (k N : Nat) (hk : 0 < k) (v : Nat → V) (budget : Nat) :
    Fits k N v budget ↔ Fits k N v budget true :=
  (budget_both false k N hk v budget).trans (budget_both true k N hk v budget).symm

end Distinction.Joint
