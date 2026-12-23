import Pair
namespace Blocks
open Eight
variable {n cap : Nat} {G : Graph n}

def initial : Board := ⟨6,3,8543948143683640329811671003152840849264237161179373576260583884244893328398415311428950379462661,63,7,0,0,0⟩
def bare : Board := ⟨6,0,0,0,0,0,0,0⟩

theorem enumerate (sm : n ≤ 50) (x y z p q r : V n)
    (nd : [x,y,z,p,q,r].Nodup) (side : ∀ v ∈ [x,y,z,p,q,r], (v : V n).1 = x.1) :
    ∃ P, Model G bare P (fun _ => x) ∧
      P 0=x ∧ P 1=y ∧ P 2=z ∧ P 3=p ∧ P 4=q ∧ P 5=r := by
  let s := [x,y,z,p,q,r]
  let u := (List.finRange n).map (fun i => (x.1,i))
  have un : u.Nodup := List.pairwise_map.mpr ((List.nodup_finRange n).imp
    (fun ne eq => ne (congrArg Prod.snd eq)))
  have mem (v : V n) : v ∈ u ↔ v.1 = x.1 := by
    simp only [u,List.mem_map]
    exact ⟨fun ⟨_,_,e⟩ => (congrArg (fun w : V n => w.1) e).symm,
      fun e => ⟨v.2,List.mem_finRange _,Prod.ext e.symm rfl⟩⟩
  let l := s ++ u.filter (fun i => decide (i ∉ s))
  have ln : l.Nodup := List.nodup_append.mpr ⟨nd,List.Pairwise.filter _ un,by
    rintro i hi j hj rfl
    exact of_decide_eq_true (List.mem_filter.mp hj).2 hi⟩
  have same (v : V n) : v ∈ l ↔ v ∈ u := by
    simp only [l,List.mem_append,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun t => (mem _).mpr (side v t)) And.left,
      fun h => if t : v ∈ s then .inl t else .inr ⟨h,t⟩⟩
  have len : l.length = n := by
    have eq := Nat.le_antisymm (ln.length_le_of_subset (l₂:=u) (fun _ => (same _).mp))
      (un.length_le_of_subset (fun _ => (same _).mpr))
    simpa [u] using eq
  let P := fun i => l.getD i x
  have get (i) (hi : i < n) : P i = l[i]'(by omega) := by
    simp [P,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i<l.length by omega)]
  have color (i) (hi : i < n) : (P i).1 = x.1 :=
    (mem _).mp ((same _).mp (List.mem_iff_getElem.mpr ⟨i,by omega,(get i hi).symm⟩))
  refine ⟨P,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  constructor
  · exact sm
  · rw [← len]; simp [l,s,bare]
  · exact Nat.zero_le _
  · intro i j hi hj e
    rw [get i hi,get j hj] at e
    have f := List.pairwise_iff_getElem.mp ln
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact False.elim (f i j _ _ h e)
    · exact h
    exact False.elim (f j i _ _ h e.symm)
  · intro i hi v hv
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ((same v).mpr ((mem v).mpr (hv.trans (color i hi))))
    exact ⟨j,by omega,(get j (by omega)).trans e⟩
  · exact fun i j hi hj => (color i hi).trans (color j hj).symm
  all_goals simp [bare,cell]

theorem ready (lim : cap ≤ 50) (hn : n ≤ cap) (no : Grow.Clean G)
    (six : Cycle G 6) : Live cap initial := by
  obtain ⟨x,y,z,p,q,r,s,t,a,b,c,d,blocks,points,_,xa,ya,pa,yb,zb,qb,xc,zc,rc,_⟩ :=
    roots no.four six
  simp at blocks points
  have side {i j k : V n} (u : G.E i k) (v : G.E j k) : i.1 = j.1 := by
    rw [G.side (G.symm u),G.side (G.symm v)]
  obtain ⟨P,m,e0,e1,e2,e3,e4,e5⟩ := enumerate (G:=G) (by omega) x y z p q r
    (by simp;grind) (by
      simp only [List.mem_cons,List.not_mem_nil]
      have := side ya xa
      have := (side zb yb).trans (side ya xa)
      have := side pa xa
      have := (side qb yb).trans (side ya xa)
      have := side rc xc
      grind)
  have six' : 6 ≤ n := m.pts
  have A := m.insert (x:=0) (y:=1) (z:=3) (a:=a) (by intro j hj;exact absurd hj (Nat.not_lt_zero _))
    (by decide) (by decide) (by decide) (by decide) (by omega) (e0.symm ▸ xa) (e1.symm ▸ ya) (e3.symm ▸ pa)
  have B := A.insert (x:=1) (y:=2) (z:=4) (a:=b) (by
    intro j hj; change j<1 at hj; have : j=0 := by omega
    subst j; change b ≠ a; grind)
    (by decide) (by decide) (by decide) (by decide) (by omega) (e1.symm ▸ yb) (e2.symm ▸ zb) (e4.symm ▸ qb)
  have C := B.insert (x:=0) (y:=2) (z:=5) (a:=c) (by
    intro j hj; change j<2 at hj; have : j=0 ∨ j=1 := by omega
    rcases this with rfl|rfl
    · change c ≠ a; grind
    change c ≠ b; grind)
    (by decide) (by decide) (by decide) (by decide) (by omega) (e0.symm ▸ xc) (e2.symm ▸ zc) (e5.symm ▸ rc)
  refine ⟨n,G,P,set (set (set (fun _ => x) 0 a) 1 b) 2 c,hn,no,?_,fun _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  cases C
  constructor <;> assumption

theorem exhaustion (lim : cap ≤ 50) (dead : ¬ Live cap initial) : Grow.Exhausted cap := by
  have d : Grow.Blocked cap Grow.hex := by
    intro n G p c sn no r
    apply dead
    apply ready lim sn no
    have old (i) (h : i<6) : Grow.Old Grow.hex i := by
      change i/2 < if i%2=0 then 3 else 3
      split <;> omega
    refine ⟨fun i => if i=6 then p 0 else p i,rfl,?_,?_⟩
    · intro i hi
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl
      · exact (r.adj 0 1 (by decide) (by decide +kernel)).2.2
      · exact (r.adj 1 2 (by decide) (by decide +kernel)).2.2
      · exact (r.adj 2 3 (by decide) (by decide +kernel)).2.2
      · exact (r.adj 3 4 (by decide) (by decide +kernel)).2.2
      · exact (r.adj 4 5 (by decide) (by decide +kernel)).2.2
      · exact (r.adj 5 0 (by decide) (by decide +kernel)).2.2
    intro i j ij hj eq
    simp only [ite_eq_right (show i≠6 by omega),ite_eq_right (show j≠6 by omega)] at eq
    have := r.inj i j (old i (by omega)) (old j hj) eq
    omega
  exact ⟨1,.sealed cap Grow.hex d,by simp [Grow.check]⟩
end Blocks
