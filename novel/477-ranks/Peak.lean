import Balance
import Ledger
namespace Stitch
open List
variable {m d W R : Nat} {es : Edges} {f : Mark}

theorem support (h : Scale m d W R f) {i} (v : i<2*m)
    (a : D m W R f i≠0 ∨ F m W R f i≠0) :
    d+1<rad m (base m i) ∧ rad m (base m i)≤R+50*W := by
  have b : 0<level m W R (before m f i) := by unfold D F at a;omega
  have x := h.sz
  have y := h.loc
  have z := liftB (f (2*m)) (base m i)
  have w := radii (m:=m) (show gap (base m i) (before m f i)≤1 by unfold before gap;omega)
  constructor
  · unfold level bit at b;split at b <;> omega
  · apply Nat.le_of_not_lt;intro l
    have := constantTop h v l;omega

theorem centered {x} (h : Scale m d W R f)
    (cut : m<f (2*m)+d ∧ f (2*m)<m+d)
    (z : f x≤2*m) (a : 0<hit W R (gap (f x) (f (2*m)))) : R+100*W<m := by
  have := h.sz
  unfold hit bit gap at a
  split at a <;> omega

theorem quietPeak (h : Scale m d W R f) (none : ∀ i, i<2*m →
    D m W R f i=0 ∧ I m W R f i=0 ∧ F m W R f i=0)
    (i) (v : i<2*m) (z : rad m (base m i)+W≥R ∨ rad m (f i)+W≥R) : gap (base m i) (f i)≤100*W := by
  apply Nat.le_of_not_lt
  intro big
  have b := h.sz
  have c := h.loc
  have j : W<jump m f i := by unfold jump;omega
  have l := h.large i v j
  have a := none i v
  obtain ⟨u,r⟩ := h.away _ (bigMove v (by omega) j)
  unfold Quiet at u r
  have o := liftB (f (2*m)) (base m i)
  have e := radii (m:=m) (show gap (base m i) (before m f i)≤1 by unfold before gap;omega)
  have m1 : level m W R (before m f i)=1 ∧ level m W R (f i)=1 := by
    have c1 := a.1
    have c2 := a.2.1
    unfold D at c1
    unfold I at c2
    unfold level bit at c1 c2 ⊢
    split <;> split <;> rename_i h1 h2 <;> simp only [h1,h2,ite_false,ite_true] at c1 c2 <;> omega
  have t : sideBit m (base m i)=sideBit m (f i) := by
    unfold F at a;unfold gap at a;omega
  rw [sideSame t] at big
  unfold level bit at m1
  unfold gap at big
  (repeat' split at m1) <;> omega

theorem finishPeak (h : Scale m d W R f)
    (fp : f (m/2)≤2*m) (w : f (2*m)≤2*m) (cut : f (2*m)<d ∨ 2*m<f (2*m)+d ∨ (m<f (2*m)+d ∧ f (2*m)<m+d))
    (none : ∀ i, i<2*m → D m W R f i=0 ∧ I m W R f i=0 ∧ F m W R f i=0)
    (same : hit W R (gap (f (m/2)) (f (2*m))) =
      hit W R (if offset m d (f (2*m))=0 then 2*m else 1)) : False := by
  have z := h.sz
  have a := h.loc
  have v : m/2<2*m := by omega
  have b : base m (m/2)=m/2 := ite_eq_left (by omega)
  by_cases o : f (2*m)<d ∨ 2*m<f (2*m)+d
  · have r := h.ends o
    have p := (none _ v).2.1
    have l := liftB (f (2*m)) (base m (m/2))
    have u : level m W R (before m f (m/2))=0 := by
      unfold level bit rad before gap;split <;> omega
    unfold I at p;rw [u] at p
    have k : hit W R (2*m)=1 := ite_eq_left (by omega)
    unfold offset at same
    rw [ite_eq_left o,ite_eq_left rfl,k] at same
    have small : rad m (f (m/2)) + 5*W < R := by
      unfold level bit at p;split at p <;> omega
    have center : 20*W<f (m/2) ∧ f (m/2)+20*W<2*m := by
      by_cases ed : m/2∈edits m f
      · have q := (h.away _ ed).2
        unfold Quiet at q;unfold rad gap at q small;omega
      have t := fixed v ed;omega
    unfold hit bit gap at same
    split at same <;> omega
  have r : R=m/4 := by
    rcases h.mark with r|u|⟨i,s,mv,e⟩
    · exact r
    · contradiction
    have := quietPeak h none i s (by omega)
    unfold jump at mv;omega
  have l : gap (base m (m/2)) (f (m/2))≤W := by
    apply Nat.le_of_not_lt
    intro no
    have p := h.large _ v no
    unfold rad gap at p;omega
  unfold offset at same
  rw [ite_eq_right o,ite_eq_right (by decide : ¬(1:Nat)=0)] at same
  unfold gap at l
  unfold hit bit gap at same
  (repeat' split at same) <;> omega
end Stitch
