import Shape
namespace Stitch
open List

def Steps (W : Nat) (x : Nat) := x ≤ W ∨ 100*W < x
def tower (u : Nat) : Nat → Nat
 | 0 => u
 | n+1 => 100*tower u n
theorem rise {u n i : Nat} (p : 0<u) (h : i≤n) : u≤tower u i ∧ tower u i ≤ tower u n := by
  induction n generalizing i with
  | zero => have : i=0 := by omega
            simp [this,tower]
  | succ n ih =>
    have := ih (i:=n) (by omega)
    rw [tower]
    by_cases v : i≤n
    · have := ih v;omega
    · rw [show i=n+1 by omega,tower];omega

theorem sparse (s : List Nat) (u : Nat) (p : 0<u) :
    ∃ W, u≤W ∧ W≤tower u s.length ∧ ∀ x ∈ s, Steps W x := by
  by_cases h : ∃ W, u≤W ∧ W≤tower u s.length ∧ ∀ x ∈ s, Steps W x
  · exact h
  have bad (i : Nat) : ∃ x, i≤s.length → x∈s ∧ tower u i<x ∧ x≤100*tower u i := by
    apply Classical.byContradiction
    intro no
    apply h
    by_cases l : i≤s.length
    · refine ⟨_,(rise p l).1,(rise p l).2,fun x m => ?_⟩
      unfold Steps
      have n : ¬(tower u i<x ∧ x≤100*tower u i) := fun t => no ⟨x,fun _ => ⟨m,t⟩⟩
      omega
    exact False.elim (no ⟨0,fun v => False.elim (l v)⟩)
  let pick := fun i => Classical.choose (bad i)
  have ok (i) (a : i≤s.length) : pick i∈s ∧ tower u i<pick i ∧ pick i≤100*tower u i :=
    Classical.choose_spec (bad i) a
  have sep (i j) (l : i<j) (r : j≤s.length) : pick i < pick j := by
    have := ok i (by omega)
    have := ok j r
    have v := (rise p l).2
    rw [tower] at v
    omega
  have d : ((range (s.length+1)).map pick).Nodup := by
    apply pairwise_map.mpr
    apply Pairwise.imp_of_mem _ nodup_range
    intro i j a b ne eq
    have := mem_range.mp a
    have := mem_range.mp b
    have := sep i j
    have := sep j i
    by_cases z : i<j
    · have := sep i j z (by omega);omega
    have := sep j i (by omega) (by omega);omega
  have sub : (range (s.length+1)).map pick ⊆ s := by
    intro x l
    obtain ⟨i,r,rfl⟩ := mem_map.mp l
    exact (ok i (Nat.le_of_lt_succ (mem_range.mp r))).1
  have := d.length_le_of_subset sub
  simp at this;omega

def jump (m) (f : Mark) i := gap (base m i) (f i)
def vals (m) (f : Mark) :=
  [0,m,m/4] ++ ((edits m f).map (fun i => rad m (base m i))) ++
  (edits m f).map (fun i => rad m (f i))
def gaps (s : List Nat) := s.flatMap fun i => s.map fun j => gap i j
def budget (k : Nat) := k+(3+k+k)*(3+k+k)
theorem gapLength (s : List Nat) : (gaps s).length=s.length*s.length := by
  have aux (l : List Nat) :
      (l.flatMap fun i => s.map fun j => gap i j).length=l.length*s.length := by
    induction l with
    | nil => simp
    | cons x l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  exact aux _

def Quiet (W R x : Nat) := x+100*W<R ∨ (x≤R+W ∧ R≤x+W) ∨ R+100*W<x
structure Scale (m d W R : Nat) (f : Mark) : Prop where
  sz : 0<d ∧ d+2≤W ∧ 1000*W<m
  loc : m/4≤R ∧ R≤m
  top : R+100*W<m ∨ m≤R+W
  ends : f (2*m)<d ∨ 2*m<f (2*m)+d → R=m
  mark : R=m/4 ∨ (f (2*m)<d ∨ 2*m<f (2*m)+d) ∨
    ∃ i, i<2*m ∧ 100*W<jump m f i ∧ (rad m (base m i)=R ∨ rad m (f i)=R)
  large : ∀ i, i<2*m → W<jump m f i → rad m (base m i)≤R ∧ rad m (f i)≤R
  away : ∀ i ∈ edits m f, Quiet W R (rad m (base m i)) ∧ Quiet W R (rad m (f i))

theorem fixed {m f i} (v : i<2*m) (x : i∉edits m f) :
    f i=liftRank (f (2*m)) (base m i) := by
  apply Classical.byContradiction
  intro no
  exact x (mem_filter.mpr ⟨mem_range.mpr v,bne_iff_ne.mpr no⟩)

theorem bigMove {m f i W} (v : i<2*m) (p : 1≤W) (a : W<jump m f i) : i∈edits m f := by
  apply Classical.byContradiction
  intro no
  unfold jump gap at a
  rw [fixed v no] at a
  unfold liftRank at a;split at a <;> omega

theorem pickMax (s : List Nat) (a : Nat) : ∃ x, (x=a ∨ x∈s) ∧ a≤x ∧ ∀ i ∈ s, i≤x := by
  induction s with
  | nil => exact ⟨a,by simp⟩
  | cons y l ih =>
    obtain ⟨x,p,q,r⟩ := ih
    by_cases t : y≤x
    · exact ⟨x,p.imp_right (mem_cons_of_mem _),q,fun i m => by
        rcases mem_cons.mp m with rfl|m
        · omega
        exact r _ m⟩
    exact ⟨y,.inr mem_cons_self,by omega,fun i m => by
      rcases mem_cons.mp m with rfl|m
      · omega
      have := r _ m;omega⟩

theorem scale {m d k f} (pos : 0<d) (bound : ∀ i, i≤2*m → f i≤2*m)
    (few : (edits m f).length≤k) (huge : 1000*tower (d+2) (budget k)<m) :
    ∃ W R, Scale m d W R f := by
  let E := edits m f
  let V := vals m f
  let D := E.map (jump m f) ++ gaps V
  have n : D.length≤budget k := by
    have a : V.length≤3+k+k := by simp [V,vals];omega
    have := Nat.mul_le_mul a a
    simp only [D,length_append,length_map,gapLength,budget,E];omega
  obtain ⟨W,p,q,r⟩ := sparse D (d+2) (by omega)
  have := (rise (u:=d+2) (by omega) n).2
  have hw : 1000*W<m := by omega
  let L := E.filter fun i => decide (W<jump m f i)
  let A := fun i => max (rad m (base m i)) (rad m (f i))
  let seed := if f (2*m)<d ∨ 2*m<f (2*m)+d then m else m/4
  obtain ⟨R,choice,u,v⟩ := pickMax (L.map A) seed
  have hit (i) (a : i∈E) : rad m (base m i)∈V ∧ rad m (f i)∈V :=
    ⟨mem_append_left _ (mem_append_right _ (mem_map.mpr ⟨_,a,rfl⟩)),
      mem_append_right _ (mem_map.mpr ⟨_,a,rfl⟩)⟩
  have casesR : R=seed ∨ ∃ i, i∈E ∧ 100*W<jump m f i ∧
      (rad m (base m i)=R ∨ rad m (f i)=R) := by
    rcases choice with l|l
    · exact .inl l
    obtain ⟨i,a,e⟩ := mem_map.mp l
    obtain ⟨iE,w⟩ := mem_filter.mp a
    have z := of_decide_eq_true w
    have j := r (jump m f i) (mem_append_left _ (mem_map.mpr ⟨_,iE,rfl⟩))
    unfold Steps at j
    unfold A at e
    exact .inr ⟨_,iE,by omega,by omega⟩
  have Rv : R∈V := by
    rcases casesR with l|⟨i,h,_,e⟩
    · rw [l];unfold seed;split <;> simp [V,vals]
    rcases e with e|e
    · rw [←e];exact (hit i h).1
    rw [←e];exact (hit i h).2
  have quiet (x) (l : x∈V) : Quiet W R x := by
    have a := r (gap R x) (mem_append_right _ (mem_flatMap.mpr ⟨_,Rv,mem_map.mpr ⟨_,l,rfl⟩⟩))
    unfold Steps gap at a
    unfold Quiet;omega
  have capR : R≤m := by
    rcases casesR with l|⟨i,h,_,e⟩
    · unfold seed at l;split at l <;> omega
    have z := mem_range.mp (mem_filter.mp h).1
    have := bound i (by omega)
    unfold rad gap base at e;split at e <;> omega
  refine ⟨W,R,⟨by omega,?_,?_,?_,?_,?_,fun i h => ⟨quiet _ (hit i h).1,quiet _ (hit i h).2⟩⟩⟩
  · unfold seed at u;split at u <;> omega
  · have j := quiet m (by simp [V,vals])
    unfold Quiet at j;omega
  · intro h;unfold seed at u;rw [ite_eq_left h] at u;omega
  · rcases casesR with e|⟨i,h,j,l⟩
    · unfold seed at e;split at e <;> omega
    exact .inr (.inr ⟨_,mem_range.mp (mem_filter.mp h).1,j,l⟩)
  intro i l j
  have h : i∈L := mem_filter.mpr ⟨bigMove l (by omega) j,decide_eq_true j⟩
  have a := v _ (mem_map.mpr ⟨_,h,rfl⟩)
  unfold A at a;omega
end Stitch
