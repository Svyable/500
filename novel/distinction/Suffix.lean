import Joint
set_option autoImplicit false
namespace Distinction.Joint
variable {V H : Type} {k N d g B : Nat} {v : Nat → V}

-- d is the first start of a suffix which occurs at an earlier position.
-- d=N+1 represents the empty suffix. Positive g is the backward shift.
def CopyAt (v : Nat → V) (N d g : Nat) :=
  0 < g ∧ g ≤ d ∧ ∀ i, d ≤ i → i ≤ N → v i = v (i-g)

structure Cut (v : Nat → V) (N d : Nat) : Prop where
  bound : d ≤ N+1
  copy : ∃ g, CopyAt v N d g
  first : ∀ j g, CopyAt v N j g → d ≤ j

theorem cut_exists (v : Nat → V) (N : Nat) : ∃ d, Cut v N d := by
  suffices ∀ t, t ≤ N+1 → (∃ g, CopyAt v N t g) → ∃ d, Cut v N d from
    this (N+1) (by omega) ⟨1, by unfold CopyAt; exact ⟨by omega,by omega,by intros; omega⟩⟩
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro b h
    by_cases e : ∃ j g, j < t ∧ CopyAt v N j g
    · obtain ⟨j,g,lt,hg⟩ := e
      exact ih j lt (by omega) ⟨g,hg⟩
    · exact ⟨t,b,h,fun j g p => Nat.le_of_not_gt (fun lt => e ⟨j,g,lt,p⟩)⟩

theorem overlap (r : Run (k+1) N v H) (cut : Cut v N d)
    {a b : Fin (k+1)} {i j : Nat} (ij : i < j) (hj : j ≤ N)
    (eq : orbit r.T (r.seed a) i = orbit r.T (r.seed b) j) :
    d ≤ j ∧ r.S (orbit r.T (r.seed b) N) < r.S (orbit r.T (r.seed a) N) := by
  have lock (t : Nat) : orbit r.T (r.seed a) (i+t) = orbit r.T (r.seed b) (j+t) := by
    induction t with
    | zero => exact eq
    | succ _ ih => exact congrArg r.T ih
  constructor
  · apply cut.first j (j-i)
    refine ⟨by omega,by omega,?_⟩
    intro t ht hi
    have u := lock (t-j)
    rw [show j+(t-j) = t by omega,show i+(t-j) = t-(j-i) by omega] at u
    rw [← r.visible b t hi,← r.visible a (t-(j-i)) (by omega), u]
  · have u := lock (N-j)
    rw [show j+(N-j) = N by omega] at u
    rw [← u]
    exact earlier _ _ _ r.rise a _ _ (by omega) (by omega)

-- One distinguished run is kept whole. Others pay only the prefix.
def Live (k N d : Nat) (x : Nat × Nat) :=
  x.1 ≤ k ∧ x.2 ≤ N ∧ (x.1 = 0 ∨ x.2 < d)

variable [DecidableEq V]

def cells (v : Nat → V) (k N d : Nat) (z : V) :=
  ((visits v z (N+1)).map fun i => (0,i)) ++
  ((rectangle k (visits v z d)).map fun p => (p.1.val+1,p.2))

theorem cells_size (z : V) :
    (cells v k N d z).length =
     (visits v z (N+1)).length + k * (visits v z d).length := by
  simp only [cells,List.length_append,List.length_map,rectangle_size]

theorem cells_unique (z : V) : (cells v k N d z).Nodup := by
  rw [cells,List.nodup_append]
  refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq))
    (List.Pairwise.filter _ List.nodup_range)), ?_, ?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (rectangle_unique (visits v z d)
      (List.Pairwise.filter _ List.nodup_range) _ (List.nodup_finRange k))
    intro a b ne eq
    exact ne (Prod.ext (Fin.ext (Nat.succ.inj (congrArg Prod.fst eq))) (Prod.mk.inj eq).2)
  · intro a ha b hb eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact Nat.zero_ne_add_one _ (congrArg Prod.fst eq)

theorem cells_spec (hd : d ≤ N+1) {x : Nat × Nat} {z : V} :
    x ∈ cells v k N d z ↔ Live k N d x ∧ v x.2 = z := by
  rcases x with ⟨a,i⟩
  simp only [cells,rectangle,List.mem_append,List.mem_map,List.mem_flatMap,
    List.mem_finRange,true_and,visits,List.mem_filter,List.mem_range,decide_eq_true_eq,
    Prod.mk.injEq, Live]
  constructor
  · rintro (⟨j,⟨h,e⟩,rfl,rfl⟩|⟨_,⟨b,j,⟨h,e⟩,rfl⟩,rfl,rfl⟩) <;> exact ⟨by omega,e⟩
  · rintro ⟨⟨ha,hi,u⟩,e⟩
    cases a with
    | zero => exact Or.inl ⟨i,⟨by omega,e⟩,rfl,rfl⟩
    | succ a =>
      let b : Fin k := ⟨a,by omega⟩
      exact Or.inr ⟨(b,i),⟨b,i,⟨by omega,e⟩,rfl⟩,rfl,rfl⟩

theorem suffix_lower (r : Run (k+1) N v H) (cut : Cut v N d)
    (inv : List H) (cover : ∀ h, h ∈ inv) (z : V) :
    (cells v k N d z).length ≤ inv.length := by
  let score := fun a => r.S (orbit r.T (r.seed a) N)
  let l := (List.finRange (k+1)).map score
  have nz : l ≠ [] := by intro e; have t := congrArg List.length e; simp [l] at t
  obtain ⟨a,_,ha⟩ := List.mem_map.mp (List.max_mem (l := l) nz)
  let perm := fun i : Nat => if i = 0 then a else if i = a.val then (0 : Fin (k+1))
    else if h : i ≤ k then (⟨i,by omega⟩ : Fin (k+1)) else a
  have big (b : Fin (k+1)) : score b ≤ score (perm 0) := by
    simp only [perm, ite_true,ha]
    exact List.le_max_of_mem (List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩)
  have pinj (i j : Nat) (hi : i ≤ k) (hj : j ≤ k) (e : perm i = perm j) : i = j := by
    have p := congrArg Fin.val e
    have val (n : Nat) (hn : n ≤ k) : (perm n).val = if n = 0 then a.val else if n = a.val then 0 else n := by
      unfold perm
      by_cases u : n = 0
      · rw [ite_eq_left u,ite_eq_left u]
      rw [ite_eq_right u,ite_eq_right u]
      by_cases w : n = a.val
      · rw [ite_eq_left w,ite_eq_left w]; rfl
      rw [ite_eq_right w, ite_eq_right w, dite_eq_left hn]
    rw [val _ hi,val _ hj] at p
    split at p <;> split at p <;> (try split at p) <;> (try split at p) <;> omega
  let atTime := fun x : Nat × Nat => orbit r.T (r.seed (perm x.1)) x.2
  have no (x y : Nat × Nat) (hx : Live k N d x) (hy : Live k N d y)
      (e : atTime x = atTime y) (lt : x.2 < y.2) : False := by
    obtain ⟨h,s⟩ := overlap r cut lt hy.2.1 (a := perm x.1) (b := perm y.1) e
    have q := hy.2.2.resolve_right (Nat.not_lt.mpr h)
    change score (perm y.1) < score (perm x.1) at s
    rw [q] at s
    exact Nat.not_lt.mpr (big _) s
  have nd : ((cells v k N d z).map (fun x => (atTime x).2)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (cells_unique z)
    intro x y mx my ne e
    obtain ⟨hx,vx⟩ := (cells_spec cut.bound).mp mx
    obtain ⟨hy,vy⟩ := (cells_spec cut.bound).mp my
    have full : atTime x = atTime y := Prod.ext
      (by simp only [atTime, r.visible _ _ hx.2.1,r.visible _ _ hy.2.1,vx,vy]) e
    have t : x.2 = y.2 := by
      have a₁ := no x y hx hy full
      have a₂ := no y x hy hx full.symm
      exact Nat.le_antisymm (Nat.le_of_not_gt a₂) (Nat.le_of_not_gt a₁)
    have lock (j : Nat) : orbit r.T (r.seed (perm x.1)) (x.2+j) =
        orbit r.T (r.seed (perm y.1)) (y.2+j) := by
      induction j with
      | zero => exact full
      | succ _ ih => exact congrArg r.T ih
    have p := lock (N-x.2)
    have u := hx.2.1
    rw [show x.2+(N-x.2) = N by omega,show y.2+(N-x.2) = N by omega] at p
    exact ne (Prod.ext (pinj _ _ hx.1 hy.1 (r.endpoints _ _ p)) t)
  have bound := nd.length_le_of_subset (l₂ := inv) (fun {_} _ => cover _)
  simpa only [List.length_map] using bound

-- Fold the copied suffix into the preceding run. Overlapping copies are
-- allowed since each fold decreases the branch number.
def foldAt (d g : Nat) : Nat → Nat → Nat × Nat
  | 0, i => (0,i)
  | b+1, i => if i < d then (b+1,i) else foldAt d g b (i-g)

omit [DecidableEq V] in
theorem folded (copy : CopyAt v N d g) (b i : Nat) (hb : b ≤ k) (hi : i ≤ N) :
    Live k N d (foldAt d g b i) ∧ v (foldAt d g b i).2 = v i ∧
    (foldAt d g b i).2 + b*g = i + (foldAt d g b i).1*g := by
  induction b generalizing i with
  | zero => simp [foldAt,Live,hi]
  | succ b ih =>
    rw [foldAt]
    split
    · rename_i lt; simp [Live,hb,hi,lt]
    · rename_i ge
      obtain ⟨l,e,q⟩ := ih (i-g) (by omega) (by omega)
      have a := copy.2.1
      exact ⟨l,e.trans (copy.2.2 _ (by omega) hi).symm, by rw [Nat.succ_mul b g]; omega⟩

theorem next_fold (d g b i : Nat) (hg : g ≤ d) :
    foldAt d g (foldAt d g b i).1 ((foldAt d g b i).2+1) = foldAt d g b (i+1) := by
  induction b generalizing i with
  | zero => rfl
  | succ b ih =>
    by_cases lt : i < d
    · rw [foldAt,ite_eq_left lt]
    · have hi : ¬ i+1 < d := by omega
      simp only [foldAt,ite_eq_right lt, ite_eq_right hi, ih, show i-g+1 = i+1-g by omega]

theorem suffix_realize (cut : Cut v N d) (bound : ∀ z, (cells v k N d z).length ≤ B) :
    Nonempty (Run (k+1) N v (Fin B)) := by
  obtain ⟨g,copy⟩ := cut.copy
  let table := cells v k N d
  have pos : 0 < B := by
    have m : (0,0) ∈ table (v 0) := (cells_spec cut.bound).mpr ⟨by simp [Live],rfl⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr m) (bound _))
  let enc := fun x : Nat × Nat =>
    (v x.2,if h : x ∈ table (v x.2) then
      (⟨(table (v x.2)).idxOf x,Nat.lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr h)
        (bound _)⟩ : Fin B) else ⟨0,pos⟩)
  let read := fun y : V × Fin B => (table y.1)[y.2.val]?.getD (0,0)
  have decode (x : Nat × Nat) (hx : Live k N d x) : read (enc x) = x := by
    have m : x ∈ table (v x.2) := (cells_spec cut.bound).mpr ⟨hx,rfl⟩
    have lt := List.idxOf_lt_length_iff.mpr m
    simp only [read,enc,dite_eq_left m,List.getElem?_eq_getElem lt,List.getElem_idxOf lt,
      Option.getD_some]
  let code := fun b i => enc (foldAt d g b i)
  let T := fun y => code (read y).1 ((read y).2+1)
  let S := fun y => k*g - (read y).1*g + (read y).2
  let seed := fun b : Fin (k+1) => code b.val 0
  have trace (a : Fin (k+1)) (i : Nat) (hi : i ≤ N) : orbit T (seed a) i = code a.val i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [orbit,ih (by omega)]
      simp only [T,code,decode _ (folded copy a.val i (by omega : a.val ≤ k) (by omega)).1,
        next_fold d g a.val i copy.2.1]
  have score (a : Fin (k+1)) (i : Nat) (hi : i ≤ N) :
      S (orbit T (seed a) i) = k*g - a.val*g+i := by
    have h := folded copy a.val i (by omega : a.val ≤ k) hi
    rw [trace _ _ hi]
    simp only [S,code,decode _ h.1]
    have j := Nat.mul_le_mul_right g h.1.1
    have m := Nat.mul_le_mul_right g (show a.val ≤ k by omega)
    have u := h.2.2
    omega
  refine ⟨⟨T,seed,S,?_,?_,?_⟩⟩
  · intro a i hi
    rw [score _ _ (by omega),score _ _ hi]
    omega
  · intro a b e
    have p := congrArg S e
    rw [score _ _ (by omega), score _ _ (by omega)] at p
    have u := Nat.mul_le_mul_right g (show a.val ≤ k by omega)
    have w := Nat.mul_le_mul_right g (show b.val ≤ k by omega)
    exact Fin.ext (Nat.mul_right_cancel copy.1 (by omega))
  · intro a i hi
    rw [trace _ _ hi]
    exact (folded copy a.val i (by omega : a.val ≤ k) hi).2.1

def FreeFits (branches N : Nat) (v : Nat → V) (B : Nat) :=
  ∃ (H : Type) (l : List H), l.length ≤ B ∧ (∀ h, h ∈ l) ∧ Nonempty (Run branches N v H)

theorem free_budget (cut : Cut v N d) (k B : Nat) :
    FreeFits (k+1) N v B ↔ ∀ z,
      (visits v z (N+1)).length + k * (visits v z d).length ≤ B := by
  constructor
  · rintro ⟨H,l,size,cover,⟨r⟩⟩ z
    rw [← cells_size]
    exact Nat.le_trans (suffix_lower r cut l cover z) size
  · intro h
    exact ⟨Fin B,List.finRange B,by simp,List.mem_finRange,
      suffix_realize cut (fun z => by rw [cells_size]; exact h z)⟩
end Distinction.Joint
