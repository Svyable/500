import Count
namespace Stitch
open List
def base (m i : Nat) := if i<m then i else 2*m-1-(i-m)
def rad (m z : Nat) := gap z m
def inside (p : Mark) (e : Edge) := min (p e.1) (p e.2)
def inc (p : Mark) (e : Edge) := max (p e.1) (p e.2)

structure Shape (m d : Nat) (es : Edges) : Prop where
  pos : 0<d
  old : Grace (2*m-1) es (base m)
  close : ∀ e ∈ es, e.1<m ∧ m≤e.2 ∧ gap (base m e.1+base m e.2) (2*m) ≤ d+1
  forest : ∀ p, cap p → 0<mass (2*m) p → tally es (inside p)<mass (2*m) p
  deg : ∀ p, (∀ i, i<2*m → p i≠0 → d+1<rad m (base m i) ∧ rad m (base m i)+d+1<m) →
    tally es (ends p p) = 2*mass (2*m) p

private theorem injT {s : Edges} (h : (s.map total).Nodup) {e f : Edge}
    (a : e∈s) (b : f∈s) (c : total e=total f) : e=f := by
  induction s with
  | nil => simp at a
  | cons z s ih =>
    obtain ⟨n,u⟩ := nodup_cons.mp h
    rcases mem_cons.mp a with rfl|aa <;> rcases mem_cons.mp b with rfl|bb
    · rfl
    · exact False.elim (n (mem_map.mpr ⟨_,bb,c.symm⟩))
    · exact False.elim (n (mem_map.mpr ⟨_,aa,c⟩))
    · exact ih u aa bb

theorem near {b q e} (h : e ∈ (flat b q).edges) : gap e.1 e.2 ≤ width b := by
  have u := (initial b q).2.symm.nodup nodup_range
  have bd := (initial b q).1 _ h
  let n := total e
  have hn : n < size b q-1+(size b q-1)+1 := by dsimp [flat] at bd;dsimp [n,total];omega
  have same {i j} (m : (i,j)∈(flat b q).edges) (s : i+j=n) (p : gap i j≤width b) :
      gap e.1 e.2 ≤ width b := by rw [injT u h m s.symm];exact p
  by_cases ev : n%2=0
  · apply same (diag (i:=n/2) (by have := sizes b q;omega)) (by omega);simp [gap]
  have eq : size b q=width b*q+width b := Nat.mul_succ _ _
  unfold width at eq
  by_cases l : n/2<b
  · apply same (side (c:=n/2) (by omega))
    · simp [endrow,l];omega
    · unfold gap width;omega
  by_cases r : n/2<width b*q+b
  · apply same (stride (i:=n/2-b) (by omega))
    · unfold width;omega
    · unfold gap;omega
  unfold width at r
  let c := n/2-width b*q
  have t : ¬c<b := by unfold c width;omega
  apply same (side (c:=c) (by unfold c width;omega))
  · simp only [endrow,ite_eq_right t];unfold c width;omega
  · unfold gap width;omega

theorem geometry (b q : Nat) : Shape (size b q) (width b) (graph (flat b q)) := by
  let m := size b q
  let T := grid b q
  let f := row b q
  obtain ⟨a,h,l⟩ := sizes b q
  have pos : 0<m := by unfold m;omega
  have eq : size b q-1+1=size b q := by omega
  have V (p : Mark) : vol T (p ∘ f) ((fun i => p (m+i)) ∘ f)=mass (2*m) p := by
    rw [show 2*m=m+m by omega,massAdd]
    unfold vol T
    rw [a,h]
    simp only [mass,tally,←map_map]
    have u := permT (rows b q) p
    have v := permT (rows b q) (fun i => p (m+i))
    exact congr (congrArg Nat.add u) v
  constructor
  · unfold width;omega
  · have e : (flat b q).a+(flat b q).b+1=2*m-1 := by dsimp [flat,m];omega
    have g := plain (initial b q)
    rw [e] at g
    have f0 (i) (v : i<2*m) : lab (flat b q) i=base m i := by
      dsimp [lab,flat,base,m];unfold m at v;(repeat' split) <;> omega
    refine ⟨g.1,?_,?_⟩
    · rw [map_congr_left (g:=lab (flat b q)) (by intro i l;have := mem_range.mp l;exact (f0 i (by omega)).symm)]
      exact g.2.1
    · rw [map_congr_left (g:=weight (lab (flat b q))) (by
        intro e l;have := g.1 e l;unfold weight;rw [f0 _ (by omega),f0 e.2 (by omega)])]
      exact g.2.2
  · intro e he
    obtain ⟨z,v,rfl⟩ := mem_map.mp he
    have w := (initial b q).1 _ v
    have y := near v
    change z.1≤m-1 ∧ z.2≤m-1 at w
    change z.1<m ∧ m≤m-1+1+z.2 ∧ gap (base m z.1+base m (m-1+1+z.2)) (2*m) ≤ _
    unfold base gap at *
    (repeat' split) <;> omega
  · intro p cp pp
    have u := stripF b q 0 (2*b) (p ∘ f) ((fun i => p (m+i)) ∘ f) (fun _ => cp _) (fun _ => cp _)
    change _ < mass (2*m) p
    rw [←V]
    simp only [graph,flat,eq,tally,map_map]
    exact u.2 (by rw [←V] at pp;exact pp)
  · intro p hp
    change _ = 2*mass (2*m) p
    rw [←V]
    simp only [graph,flat,eq,tally,map_map]
    refine stripD b q 0 (2*b) (p ∘ f) ((fun i => p (m+i)) ∘ f) ?_
    intro i v t y
    have j : i<width b := by unfold width;omega
    have s : dir q i t ≤ q := by unfold dir;split <;> omega
    have w : dir q i (dir q i t)=t := by unfold dir;split <;> omega
    have o := decode b q i (dir q i t) s
    rw [cell,w] at o
    simp only [Function.comp_apply,f,o]
    let z := width b*dir q i t+i
    have bound : z<m ∧ (z<width b ∨ m≤z+width b) := by
      dsimp [m,size,z]
      rw [Nat.mul_succ]
      unfold dir
      rcases y with rfl|rfl <;> split <;> simp <;> omega
    change p z=0 ∧ p (m+z)=0
    change ∀ i, i<2*m → p i≠0 → _ < rad m (base m i) ∧ rad m (base m i)+_+1<m at hp
    constructor
    · have u := hp z (by omega)
      unfold rad gap base at u;split at u <;> omega
    · have u := hp (m+z) (by omega)
      unfold rad gap base at u;split at u <;> omega
end Stitch
