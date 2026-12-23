import Target
namespace Pivot
open Clock List

theorem form (q k x : Nat) (hx : x ≤ q) :
    rank q k x = if k%2 = 0 then x+k/2 else q-x+k/2+1 := by
  induction k with
  | zero => simp [rank]
  | succ k ih => rw [rank,ih];split <;> split <;> omega

theorem walkable {c q es} (g : History c q es) (k : Nat) :
    History (c+k) (q+k) (walk q k es) := by
  induction k with
  | zero =>
    have h : liftE q 0 = id := rfl
    simpa [walk,arm,h] using g
  | succ k ih =>
    have a : History (c+k) (q+k+1) ((0,q+k+1)::walk q k es) :=
      History.step ih (Perm.refl _) (Nat.zero_le _) (Nat.le_refl _) rfl (Perm.refl _)
    have b := History.reflect a
    unfold walk at *
    rw [map_cons,map_append,map_map] at b
    rw [arm]
    have eq : Clock.flip (q+k+1) ∘ liftE q k = liftE q (k+1) := by funext i; rw [liftE];rfl
    rw [eq] at b
    simpa only [Nat.add_assoc,cons_append,Clock.flip,Nat.sub_self,Nat.sub_zero] using b

-- Place the temporary edge last so the old list never has to be sorted.
def temp (q k : Nat) := liftE (q+1) k (0,q+1)
def body (q k : Nat) (es : List E) := arm (q+1) k ++ es.map (liftE q (k+1))

theorem tw (q k : Nat) : wt (temp q k) = q+1 ∧ (temp q k).1 ≤ (temp q k).2 ∧
    (temp q k).2 ≤ q+1+k := by
  unfold temp wt
  induction k with
  | zero => simp [liftE]
  | succ k ih => simp only [liftE,Clock.flip];omega

theorem build {c q es} (g : History c q es) (k : Nat) :
    History (c+1+k) (q+1+k) (temp q k :: body q k es) := by
  induction k with
  | zero =>
    have a : History c (q+1) ((0,q+1)::es) :=
      History.step g (Perm.refl _) (Nat.zero_le _) (Nat.le_refl _) rfl (Perm.refl _)
    simp only [body,arm,nil_append,temp,liftE,Clock.flip]
    have b := History.reflect a
    simp only [map_cons,Clock.flip,Nat.sub_self,Nat.sub_zero] at b
    exact b
  | succ k ih =>
    let e : E := (0,q+1+k+1)
    have a : History (c+1+k) (q+1+k+1) (temp q k :: e :: body q k es) :=
      History.step (a := e) (b := e) ih (Perm.refl _) (Nat.zero_le _) (Nat.le_refl _) rfl (Perm.swap _ _ _)
    have b := History.reflect a
    unfold body at *
    rw [map_cons,map_cons,map_append,map_map] at b
    rw [arm]
    have eq : Clock.flip (q+1+k+1) e = (0,q+1+k+1) := by simp [Clock.flip,e]
    rw [eq] at b
    have eq2 : Clock.flip (q+1+k+1) ∘ liftE q (k+1) = liftE q (k+1+1) := by
      funext i; rw [Function.comp_apply];conv => rhs; rw [liftE]
      rw [show q+(k+1)+1=q+1+k+1 by omega]
    rw [eq2] at b
    exact b

theorem rotate {c q es} (g : History c q es) (h : Nat) :
    History (c+(h+1)) (q+(h+1)) (pivot q h es) := by
  cases h with
  | zero =>
    have b := build g 0
    have eq : temp q 0 = (0,q+1) := rfl
    rw [eq] at b
    exact b
  | succ k =>
    let e : E := (0,q+1+k+1)
    let f : E := (k+1,q+1+k+1)
    have wtEq : wt (temp q k) = wt f := by rw [(tw q k).1];unfold f wt;omega
    have a : History (c+1+k) (q+1+k+1) (f :: e :: body q k es) :=
      History.step (a := temp q k) (b := f) (build g k) (Perm.swap _ _ _) (by unfold f;omega)
        (Nat.le_refl _) wtEq (Perm.refl _)
    have b := History.reflect a
    unfold body at b
    rw [map_cons,map_cons,map_append,map_map] at b
    have eq : Clock.flip (q+1+k+1) e = (0,q+1+k+1) := by simp [Clock.flip,e]
    have eq' : Clock.flip (q+1+k+1) f = (0,q+1) := by simp [Clock.flip,f]
    have eq2 : Clock.flip (q+1+k+1) ∘ liftE q (k+1) = liftE q (k+1+1) := by
      funext i; rw [Function.comp_apply];conv => rhs; rw [liftE]
      rw [show q+(k+1)+1=q+1+k+1 by omega]
    rw [eq,eq',eq2,show c+1+k+1=c+(k+1+1) by omega,show q+1+k+1=q+(k+1+1) by omega] at b
    unfold pivot
    rw [arm,show q+1+k+1=q+(k+1+1) by omega]
    exact b

theorem attach : Attach := by
  intro c q es x h g hx len
  refine ⟨?_,rotate g h⟩
  rw [form _ _ _ hx]
  split <;> omega

theorem pair : Pair := by
  intro c q es a b g h
  have w := walkable g a
  have r := form q a 0 (Nat.zero_le _)
  by_cases t : a%2 = b%2
  · refine ⟨false,c+a,w,attach _ _ _ _ _ w ?_ ?_⟩ <;> simp <;> split at r <;> omega
  · refine ⟨true,c+a+1,History.reflect w,attach _ _ _ _ _ (History.reflect w) ?_ ?_⟩ <;>
      simp <;> split at r <;> omega
#print axioms attach
#print axioms pair
end Pivot

namespace Pivot
open Clock List

theorem spectrum : Spectrum := by
  intro c n es g
  induction g with
  | start => simp
  | @step c n es rest out a b hist p u v w z ih =>
    have t := p.map wt
    simp only [map_cons,w] at t
    have y := z.map wt
    rw [map_cons] at y
    refine (y.symm.trans t.symm).trans ?_
    rw [range'_1_concat, Nat.add_comm 1 n, show wt (0,n+1) = n+1 by simp [wt]]
    exact (ih.cons _).trans (perm_append_comm (l₁ := [n+1]))
  | @reflect c n es hist ih =>
    have d := (good hist).2.1
    have h : (es.map (Clock.flip n)).map wt = es.map wt := by
      rw [map_map]
      apply map_congr_left
      intro a ha
      have := d a ha
      simp only [Function.comp_apply,wt,Clock.flip];omega
    rw [h]
    exact ih

theorem growPerm {m : Nat} {p : List Nat} (h : p.Perm (range (m+1))) :
    (0::p.map (fun i => m+1-i)).Perm (range (m+1+1)) := by
  have a := (perm_append_comm (l₁ := [m+1]) (l₂ := range (m+1))).trans
    (show (range (m+1) ++ [m+1]).Perm (range (m+1+1)) by rw [← range_succ])
  have b := (((h.cons (m+1)).trans a).map (fun i => m+1-i)).trans (mirrorRange (m+1))
  simpa using b

theorem incidence (q k i j : Nat) (a : i ≤ j) (_b : j ≤ q) :
    liftE q k (i,j) = edge (rank q k i) (rank q k j) := by
  induction k with
  | zero => simp [liftE,rank,edge,Nat.min_eq_left a,Nat.max_eq_right a]
  | succ k ih =>
    rw [liftE,ih,rank,rank]
    apply Prod.ext <;> simp only [Clock.flip,edge] <;> omega

theorem profile : Profile := by
  intro q h
  refine ⟨?_, fun i j a b => incidence q _ i j a b⟩
  induction h with
  | zero =>
    refine ⟨[],rfl,rfl,?_⟩
    exact growPerm (Perm.refl (range (q+1)))
  | succ k ih =>
    obtain ⟨p,a,b,c⟩ := ih
    let m := q+(k+1)+1
    refine ⟨(0::p).map (fun i => m-i),?_,by simp [b],?_⟩
    · have u := mirrorChain m (0::p)
      rw [a,map_cons,Nat.sub_zero] at u
      rw [map_cons,Nat.sub_zero,chain,u,arm,show q+1+k+1=m by unfold m;omega]
      simp [edge]
    · have t := growPerm c
      rw [map_append,map_map] at t
      have f : (fun i => m-i) ∘ rank q (k+1) = rank q (k+1+1) := by
        funext i;rw [rank];rfl
      change (0::(_ ++ map ((fun i => m-i) ∘ rank q (k+1)) _)).Perm _ at t
      rw [f] at t
      exact t
#print axioms profile
#print axioms spectrum
end Pivot

namespace Pivot
open Clock
theorem criterion : Exact := by
  intro q a b
  have r := form q a 0 (Nat.zero_le _)
  have bd : rank q a 0 ≤ q+a := by split at r <;> omega
  have f := form (q+a) (b+1) (rank q a 0) bd
  have t := form (q+a) (b+1) (q+a-rank q a 0) (by omega)
  unfold matched
  rw [Bool.exists_bool]
  simp only [mark,Bool.false_eq_true,↓reduceIte]
  rw [f,t]
  split at r <;> split <;> omega

theorem adjacent : Adjacent := by
  intro c q es a b h ok
  obtain ⟨turn,r⟩ := (criterion q a b).mp ok
  obtain ⟨d,w⟩ : ∃ d, History d (q+a) (orient (q+a) turn (walk q a es)) := by
    cases turn
    · exact ⟨_,walkable h a⟩
    · exact ⟨_,History.reflect (walkable h a)⟩
  exact ⟨turn,d,w,r,rotate w b,spectrum _ _ _ (rotate w b)⟩
#print axioms criterion
#print axioms adjacent
end Pivot
