import Local
namespace Stitch
open List
private theorem bits (a x y u v : Nat) (ha : a≤1) (hx : x≤1) (hy : y≤1)
    (hu : u≤1) (hv : v≤1) :
    let z := min (min x y) (gap u v)
    z+max (a-x) (a-y) ≤ a+min (x-a) (y-a) ∧
    (a-x=0 → a-y=0 → x-a=0 → y-a=0 →
      z+gap (min a (gap 0 u)) (min a (gap 1 v))=a) := by
  unfold gap;omega

variable {m d W R i j : Nat} {f : Mark}
def Account (m d W R : Nat) (f : Mark) (e : Edge) :=
    newH W R f e + inc (D m W R f) e ≤ oldH m d W R f e + inside (I m W R f) e ∧
    (D m W R f e.1=0 → D m W R f e.2=0 → I m W R f e.1=0 → I m W R f e.2=0 →
       newH W R f e + cross (F m W R f) e = oldH m d W R f e)
theorem blank {e : Edge}
    (a : D m W R f e.1=0 ∧ I m W R f e.1=0 ∧ F m W R f e.1=0)
    (b : D m W R f e.2=0 ∧ I m W R f e.2=0 ∧ F m W R f e.2=0)
    (c : newH W R f e=oldH m d W R f e) : Account m d W R f e := by
  simp [Account,inside,inc,c,cross,gap,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]

theorem steady (h : Scale m d W R f) (l : i ∉ edits m f) (r : j ∉ edits m f)
    (u : i<m) (v : m≤j) (w : j<2*m)
    (p : gap (base m i+base m j) (2*m)≤d+1)
    (cut : f (2*m)<d ∨ 2*m<f (2*m)+d ∨ (m<f (2*m)+d ∧ f (2*m)<m+d)) :
    newH W R f (i,j)=oldH m d W R f (i,j) := by
  have := h.sz
  have := h.loc
  have := h.ends
  have hi : m≤base m j ∧ base m j<2*m := by unfold base;split <;> omega
  have lo : base m i<m := by unfold base;split <;> omega
  change hit W R (gap (f i) (f j))=hit W R (gap (base m i) (base m j)+_)
  rw [fixed (by omega) l,fixed w r]
  unfold offset liftRank hit bit gap at *
  (repeat' split) <;> omega

theorem ledger {es : Edges} (s : Shape m d es) (h : Scale m d W R f)
    (cut : f (2*m)<d ∨ 2*m<f (2*m)+d ∨ (m<f (2*m)+d ∧ f (2*m)<m+d))
    (e : Edge) (a : e∈es) : Account m d W R f e := by
  obtain ⟨i,j⟩ := e
  obtain ⟨u,v,p⟩ := s.close _ a
  have w : j<2*m := by have := (s.old.1 _ a).2;dsimp at *;omega
  change i<m at u
  change m≤j at v
  have q : i<2*m := by omega
  by_cases ed : i∈edits m f ∨ j∈edits m f
  case neg =>
    have l : i∉edits m f := fun t => ed (.inl t)
    have r : j∉edits m f := fun t => ed (.inr t)
    exact blank (unchanged h q l) (unchanged h w r) (steady h l r u v w p cut)
  have hi : m≤base m j := by unfold base;split <;> omega
  have lo : base m i<m := by unfold base;split <;> omega
  obtain ⟨g,k,x⟩ := wide lo hi p
  have sa : sideBit m (base m i)=0 := ite_eq_right (by omega)
  have sb : sideBit m (base m j)=1 := ite_eq_left hi
  rcases quietEdge h q w ed g k with ⟨l,r⟩|⟨l,r,l',r'⟩
  · obtain ⟨a,b,c,d1,t⟩ := constantTop h q l
    obtain ⟨a',b',c',d2,t'⟩ := constantTop h w r
    refine blank ⟨a,b,c⟩ ⟨a',b',c'⟩ ?_
    have z := sideDiff (m:=m) (x:=f i) (y:=f j) (by rw [←d1,←d2,sa,sb];decide)
    change hit W R (gap (f i) (f j))=hit W R (gap (base m i) (base m j)+offset _ _ _)
    rw [z,x];unfold hit bit;split <;> split <;> omega
  obtain ⟨t,t'⟩ := narrowOld h l r g k x
  have eq : newH W R f (i,j)=_ := middleH h l' r'
  unfold Account
  dsimp only [inc,inside,D,I,cross,F]
  rw [eq,t,t',sa,sb]
  exact bits _ _ _ _ _ (bitBound _ _) (levelCap _ _ _ _) (levelCap _ _ _ _) (bitBound _ _) (bitBound _ _)
end Stitch
