import Peak
namespace Stitch
open List
variable {m d W R : Nat} {es : Edges} {f : Mark}

theorem crash (s : Shape m d es) (h : Scale m d W R f)
    (g : Grace (2*m) ((m/2,2*m)::es) f)
    (cut : f (2*m)<d ∨ 2*m<f (2*m)+d ∨ (m<f (2*m)+d ∧ f (2*m)<m+d)) :
    False := by
  have sz := h.sz
  have pos : 0<m := by omega
  have ok (i) (v : i≤2*m) : f i≤2*m :=
    Nat.le_of_lt_succ (mem_range.mp (g.2.1.mem_iff.mp
      (mem_map.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le v),rfl⟩)))
  let a := D m W R f
  let b := I m W R f
  let p := F m W R f
  let out := hit W R (gap (f (m/2)) (f (2*m)))
  let extra := hit W R (if offset m d (f (2*m))=0 then 2*m else 1)
  let Y := newH W R f
  let X := oldH m d W R f
  have sum : tally es Y+out=tally es X+extra := accountSum s pos g W R
  have ub : out≤1 := bitBound _ _
  have peak : extra<out → R+100*W<m := by
    intro dlt
    by_cases e : f (2*m)<d ∨ 2*m<f (2*m)+d
    · have r := h.loc
      have same : extra=1 := by
        unfold extra offset;rw [ite_eq_left e,ite_eq_left rfl]
        exact ite_eq_left (by omega)
      omega
    exact centered h (by omega) (ok (m/2) (by omega)) (by change 0<out;omega)
  have untouched : a (m-1)=0 ∧ p (m-1)=0 := by
    have x : base m (m-1)=m-1 := ite_eq_left (by omega)
    have v : ¬(a (m-1)≠0 ∨ p (m-1)≠0) := by
      intro c
      have := support h (i:=m-1) (by omega) c
      rw [x] at this
      unfold rad gap at this;omega
    omega
  have fwd : mass (2*m) a≤tally es (inc a) := complement s h (Dcap _ _ _ _) untouched.1
  have bak : mass (2*m) a=mass (2*m) b := balanced s pos g W R
  have pay := leT (s:=es) (p:=fun e => Y e + inc a e) (r:=fun e => X e + inside b e)
    (fun e l => (ledger s h cut e l).1)
  rw [plusT,plusT] at pay
  have zero : mass (2*m) a=0 := by
    apply Nat.eq_zero_of_not_pos;intro n
    have u : tally es (inside b)<mass (2*m) b := s.forest b (Icap _ _ _ _) (by omega)
    have mid := peak (by omega)
    have t : tally es (inside a)<mass (2*m) a := s.forest a (Dcap _ _ _ _) n
    have both := (degreeSum s (p:=a) (by
      intro i v l
      have := support h v (.inl l)
      omega)).1
    omega
  have empty (i) (v : i<2*m) : a i=0 ∧ b i=0 := by
    have := pt v a
    have := pt v b
    omega
  have flow := eqT (s:=es) (p:=fun e => Y e + cross p e) (r:=X) (by
    intro e l
    obtain ⟨u,v⟩ := s.old.1 e l
    have di := empty e.1 (by omega)
    have dj := empty e.2 (by omega)
    exact (ledger s h cut e l).2 di.1 dj.1 di.2 dj.2)
  rw [plusT] at flow
  have z : mass (2*m) p=0 := by
    apply Nat.eq_zero_of_not_pos;intro n
    have t : tally es (inside p)<mass (2*m) p := s.forest p (Fcap _ _ _ _) n
    have u : mass (2*m) p≤tally es (inc p) := complement s h (Fcap _ _ _ _) untouched.2
    have e := eqT (s:=es) (p:=fun i => cross p i+inside p i) (r:=inc p)
      (by intro i _;unfold cross inc gap inside;omega)
    rw [plusT] at e
    have mid := peak (by omega)
    have both := (degreeSum s (p:=p) (by
      intro i v l
      have := support h v (.inr l)
      omega)).2
    omega
  have np (i) (u : i<2*m) : p i=0 := by have := pt u p;omega
  have cl : tally es (cross p)=0 := by
    apply zeroT
    intro e l
    obtain ⟨u,v⟩ := s.old.1 e l
    unfold cross
    rw [np e.1 (by omega),np e.2 (by omega)];rfl
  exact finishPeak h (ok (m/2) (by omega)) (ok (2*m) (by omega)) cut
    (fun i v => ⟨(empty i v).1,(empty i v).2,np i v⟩) (by change out=extra;omega)
end Stitch
