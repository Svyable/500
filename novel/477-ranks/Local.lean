import Scale
namespace Stitch
def bit (a b : Nat) := if a≤b then 1 else 0
def level (m W R z : Nat) := bit R (rad m z+5*W)
def hit (W R z : Nat) := bit (2*R) (z+14*W)
def sideBit (m z : Nat) := bit m z
def before (m : Nat) (f : Mark) i := liftRank (f (2*m)) (base m i)
def D (m W R) (f : Mark) (i : Nat) := level m W R (before m f i) - level m W R (f i)
def I (m W R) (f : Mark) (i : Nat) := level m W R (f i) - level m W R (before m f i)
def F (m W R) (f : Mark) (i : Nat) := min (level m W R (before m f i))
  (gap (sideBit m (base m i)) (sideBit m (f i)))
def cross (p : Mark) (e : Edge) := gap (p e.1) (p e.2)
def offset (m d c : Nat) := if c<d ∨ 2*m<c+d then 0 else 1
def oldH (m d W R) (f : Mark) (e : Edge) :=
  hit W R (weight (base m) e+offset m d (f (2*m)))
def newH (W R) (f : Mark) (e : Edge) := hit W R (weight f e)

theorem bitBound (a b) : bit a b≤1 := by unfold bit;split <;> omega
theorem levelCap (m W R z) : level m W R z≤1 := bitBound _ _
theorem Dcap (m W R f) : cap (D m W R f) := fun _ =>
  Nat.le_trans (Nat.sub_le _ _) (levelCap _ _ _ _)
theorem Icap (m W R f) : cap (I m W R f) := fun _ =>
  Nat.le_trans (Nat.sub_le _ _) (levelCap _ _ _ _)
theorem Fcap (m W R f) : cap (F m W R f) := fun _ =>
  Nat.le_trans (Nat.min_le_left _ _) (levelCap _ _ _ _)
theorem liftB (c z) : z≤liftRank c z ∧ liftRank c z≤z+1 := by
  unfold liftRank;split <;> omega
theorem offB (m d c) : offset m d c ≤ 1 := by unfold offset;split <;> omega

theorem radii {m x y a : Nat} (g : gap x y ≤ a) :
    rad m x≤rad m y+a ∧ rad m y≤rad m x+a := by
  unfold rad gap at *;omega

theorem sideDiff {m x y : Nat} (h : sideBit m x ≠ sideBit m y) :
    gap x y=rad m x+rad m y := by
  unfold sideBit bit at h;unfold rad gap;(repeat' split at h) <;> omega

theorem sideSame {m x y : Nat} (h : sideBit m x = sideBit m y) :
    gap x y=gap (rad m x) (rad m y) := by
  unfold sideBit bit at h;unfold rad gap;(repeat' split at h) <;> omega

theorem wide {m x y : Nat} (u : x<m) (v : m≤y) (a : gap (x+y) (2*m)≤k) :
    rad m x≤rad m y+k ∧ rad m y≤rad m x+k ∧ gap x y=rad m x+rad m y := by
  unfold rad gap at *;omega

variable {m d W R : Nat} {f : Mark}
theorem place (h : Scale m d W R f) {i} (v : i<2*m) :
    rad m (f i)≤max R (rad m (base m i)+W) ∧
    rad m (base m i)≤max R (rad m (f i)+W) := by
  by_cases l : W<jump m f i
  · have := h.large i v l;omega
  have t := radii (m:=m) (Nat.le_of_not_gt l : gap (base m i) (f i) ≤ W)
  omega

def narrow (W R x : Nat) := x+40*W<R ∨ (R≤x+4*W ∧ x≤R+4*W)

theorem nearPair (h : Scale m d W R f) {i} (v : i<2*m)
    (_far : rad m (base m i)≤R+50*W)
    (old : rad m (base m i)+60*W<R ∨ (R≤rad m (base m i)+2*W ∧ rad m (base m i)≤R+2*W)) :
    narrow W R (rad m (f i)) := by
  by_cases a : i∈edits m f
  · have := (h.away i a).2
    have := place h v
    have := h.sz
    unfold Quiet at *;unfold narrow;omega
  have p := liftB (f (2*m)) (base m i)
  rw [←fixed v a] at p
  have := radii (m:=m) (show gap (base m i) (f i) ≤ 1 by unfold gap;omega)
  have := h.sz;unfold narrow;omega

theorem quietEdge (h : Scale m d W R f) {i j} (v : i<2*m) (u : j<2*m)
    (a : i∈edits m f ∨ j∈edits m f)
    (l : rad m (base m i)≤rad m (base m j)+(d+1))
    (r : rad m (base m j)≤rad m (base m i)+(d+1)) :
    (R+50*W<rad m (base m i) ∧ R+50*W<rad m (base m j)) ∨
    (narrow W R (rad m (base m i)) ∧ narrow W R (rad m (base m j)) ∧
      narrow W R (rad m (f i)) ∧ narrow W R (rad m (f j))) := by
  have z : Quiet W R (rad m (base m i)) ∨ Quiet W R (rad m (base m j)) :=
    a.imp (fun s => (h.away i s).1) (fun s => (h.away j s).1)
  have := h.sz
  unfold Quiet at z
  by_cases b : R+50*W<rad m (base m i) ∧ R+50*W<rad m (base m j)
  · exact .inl b
  refine .inr ⟨?_,?_,nearPair h v (by omega) (by omega),nearPair h u (by omega) (by omega)⟩ <;>
    unfold narrow <;> omega

theorem unchanged (h : Scale m d W R f) {i} (v : i<2*m) (p : i∉edits m f) :
    D m W R f i=0 ∧ I m W R f i=0 ∧ F m W R f i=0 := by
  have a := h.sz
  have b := h.loc
  have l := liftB (f (2*m)) (base m i)
  have e : f i=before m f i := fixed v p
  rw [←fixed v p] at l
  unfold D I F;rw [←e]
  simp only [Nat.sub_self,true_and]
  by_cases z : sideBit m (base m i)=sideBit m (f i)
  · simp [z,gap]
  have t := sideDiff z
  unfold level bit
  unfold rad gap at *
  split <;> omega

theorem constantTop (h : Scale m d W R f) {i} (v : i<2*m)
    (t : R+50*W<rad m (base m i)) :
    D m W R f i=0 ∧ I m W R f i=0 ∧ F m W R f i=0 ∧
    sideBit m (base m i)=sideBit m (f i) ∧ R<rad m (f i) := by
  have a := h.sz
  have u := place h v
  have j : gap (base m i) (f i)≤W := Nat.le_of_not_gt fun l => by
    have := h.large i v l;omega
  have e : sideBit m (base m i)=sideBit m (f i) := by
    apply Classical.byContradiction;intro no;have := sideDiff no;omega
  have p := liftB (f (2*m)) (base m i)
  have s := radii (m:=m) (show gap (base m i) (before m f i)≤1 by unfold before gap;omega)
  have v1 : level m W R (before m f i)=1 := ite_eq_left (by omega)
  have v2 : level m W R (f i)=1 := ite_eq_left (by omega)
  have close := radii (m:=m) j
  have lb : R<rad m (f i) := by omega
  simp [D,I,F,v1,v2,e,gap,lb]

theorem middleH (h : Scale m d W R f) {x y}
    (a : narrow W R (rad m x)) (b : narrow W R (rad m y)) :
    hit W R (gap x y)=min (min (level m W R x) (level m W R y))
      (gap (sideBit m x) (sideBit m y)) := by
  have := h.loc
  have := h.sz
  unfold narrow at a b
  have u := bitBound m x
  have v := bitBound m y
  change sideBit m x≤1 at u
  change sideBit m y≤1 at v
  have bd : gap x y ≤ rad m x + rad m y := by unfold rad gap;omega
  by_cases s : sideBit m x=sideBit m y
  · rw [sideSame s,s,show gap (sideBit m y) (sideBit m y)=0 by simp [gap]]
    have low : gap (rad m x) (rad m y)+14*W<2*R := by unfold gap;omega
    have e : hit W R (gap (rad m x) (rad m y))=0 := ite_eq_right (by omega)
    rw [e];omega
  have p : gap (sideBit m x) (sideBit m y)=1 := by unfold gap;omega
  rw [p,sideDiff s]
  unfold hit level bit
  (repeat' split) <;> omega

theorem narrowOld (h : Scale m d W R f) {i j}
    (_a : narrow W R (rad m (base m i))) (b : narrow W R (rad m (base m j)))
    (l : rad m (base m i)≤rad m (base m j)+(d+1))
    (r : rad m (base m j)≤rad m (base m i)+(d+1))
    (e : weight (base m) (i,j)=rad m (base m i)+rad m (base m j)) :
    level m W R (before m f i)=oldH m d W R f (i,j) ∧
    level m W R (before m f j)=oldH m d W R f (i,j) := by
  have u (x) : rad m (base m x)≤rad m (before m f x)+1 ∧
      rad m (before m f x)≤rad m (base m x)+1 := by
    apply radii;have := liftB (f (2*m)) (base m x);unfold before gap;omega
  have := u i
  have := u j
  have := h.sz
  have := offB m d (f (2*m))
  unfold oldH;rw [e];unfold hit level bit
  unfold narrow at _a b
  (repeat' split) <;> omega
end Stitch
