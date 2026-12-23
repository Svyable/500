import Local
namespace Stitch
open List
variable {m d W R : Nat} {es : Edges} {f : Mark}

private theorem fillRank {n c} (v : c≤n) :
    ((range n).map (liftRank c) ++ [c]).Perm (range (n+1)) := by
  let k := n-c
  rw [show n=c+k by unfold k;omega,range_add,map_append,map_map,append_assoc]
  have a : map (liftRank c) (range c)=range c := by
    refine (map_congr_left (g:=id) ?_).trans (map_id _)
    intro i l;exact ite_eq_left (mem_range.mp l)
  rw [a]
  apply Perm.trans (Perm.append_left _ perm_append_comm)
  have b : liftRank c ∘ (fun i => c+i)=fun i => c+1+i := by
    funext i;dsimp [liftRank];split <;> omega
  rw [b,←append_assoc,←range_succ,←range_add,show c+1+k=c+k+1 by omega]

theorem balanced (s : Shape m d es) (v : 0<m)
    (g : Grace (2*m) ((x,2*m)::es) f) (W R) :
    mass (2*m) (D m W R f)=mass (2*m) (I m W R f) := by
  have p := s.old.2.1
  rw [Nat.sub_add_cancel (by omega)] at p
  have cap : f (2*m)≤2*m :=
    Nat.le_of_lt_succ (mem_range.mp (g.2.1.mem_iff.mp
      (mem_map.mpr ⟨_,mem_range.mpr (Nat.lt_succ_self _),rfl⟩)))
  have z := ((p.map (liftRank (f (2*m)))).append_right [f (2*m)]).trans (fillRank cap)
  have e := permT (z.trans g.2.1.symm) (level m W R)
  rw [range_succ] at e
  simp only [tally,map_append,map_map,map_cons,map_nil,sum_append,Nat.add_right_cancel_iff] at e
  have he : mass (2*m) (fun i => level m W R (before m f i)) =
      mass (2*m) (fun i => level m W R (f i)) := e
  have eq := eqT (s:=range (2*m))
    (p:=fun i => D m W R f i + level m W R (f i))
    (r:=fun i => I m W R f i + level m W R (before m f i)) (by intro i _;unfold D I;omega)
  rw [plusT,plusT] at eq
  unfold mass at *
  omega

theorem accountSum (s : Shape m d es) (v : 0<m)
    (g : Grace (2*m) ((x,2*m)::es) f) (W R) :
    tally es (newH W R f) + hit W R (gap (f x) (f (2*m))) =
    tally es (oldH m d W R f) + hit W R (if offset m d (f (2*m))=0 then 2*m else 1) := by
  let a := offset m d (f (2*m))
  have p := s.old.2.2.map (fun i => i+a)
  have z : (map (fun i => i+a) (range' 1 (2*m-1)) ++ [if a=0 then 2*m else 1]).Perm
      (range' 1 (2*m)) := by
    rcases (show a=0 ∨ a=1 by have : a≤1 := offB _ _ _;omega) with h|h
    · simp only [h,Nat.add_zero,ite_true]
      rw [show (fun i : Nat => i) = id from rfl,map_id]
      have p := range'_1_concat (s:=1) (n:=2*m-1)
      rw [Nat.sub_add_cancel (by omega),show 1+(2*m-1)=2*m by omega] at p
      rw [←p]
    rw [h]
    have e : (fun i => i+1)=(fun i => 1+i) := funext fun i => Nat.add_comm _ _
    rw [e,map_add_range']
    apply Perm.trans perm_append_comm
    simp only [show ¬(1:Nat)=0 by decide,ite_false,singleton_append]
    rw [←range'_succ, Nat.sub_add_cancel (by omega)]
  have e := permT (g.2.2.trans (((p.append_right _).trans z).symm)) (hit W R)
  simp only [tally,map_cons,map_nil,sum_cons,sum_nil,map_append,sum_append,map_map,Nat.add_zero] at e
  rw [Nat.add_comm] at e
  exact e

theorem complement (s : Shape m d es) (h : Scale m d W R f) {p : Mark} (cp : cap p)
    (v : p (m-1)=0) : mass (2*m) p ≤ tally es (inc p) := by
  let a := fun i => 1-p i
  have pos := h.sz
  have z : 0<mass (2*m) a := by
    have := pt (n:=2*m) (i:=m-1) (by omega) a
    unfold a at *;rw [v] at this;omega
  have u := s.forest a (fun i => Nat.sub_le _ _) z
  have x := eqT (s:=range (2*m)) (p:=fun i => p i+a i) (r:=fun _ => 1) (by
    intro i _;have := cp i;unfold a;omega)
  have y := eqT (s:=es) (p:=fun e => inc p e + inside a e) (r:=fun _ => 1) (by
    intro e _;have := cp e.1;have := cp e.2;unfold inc inside a;omega)
  rw [plusT,constT,length_range] at x
  rw [plusT,constT] at y
  have l := s.old.2.2.length_eq
  rw [length_map,length_range'] at l
  unfold mass at *;omega

theorem degreeSum (s : Shape m d es) {p : Mark}
    (h : ∀ i, i<2*m → p i≠0 → d+1<rad m (base m i) ∧ rad m (base m i)+d+1<m) :
    tally es (inc p)+tally es (inside p)=2*mass (2*m) p ∧
    tally es (cross p)+2*tally es (inside p)=2*mass (2*m) p := by
  have a := s.deg p h
  have v := eqT (s:=es) (p:=fun i => inc p i+inside p i) (r:=ends p p)
    (by intro i _;unfold inc inside ends;omega)
  have u := eqT (s:=es) (p:=fun i => cross p i+(inside p i+inside p i)) (r:=ends p p)
    (by intro i _;unfold cross gap inside ends;omega)
  rw [plusT] at v
  rw [plusT,plusT] at u
  omega
end Stitch
