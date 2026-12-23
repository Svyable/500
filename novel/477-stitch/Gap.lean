import Tile
namespace Stitch
open List

private theorem labels (T : Tile) (k : Nat) (g : Nat → Nat)
    (eq : ∀ i, i≤T.a+T.b+1 → g i = if i ≤ T.a then i else lab T i+k) :
    ((range (T.a+T.b+2)).map g).Perm
      (range (T.a+1) ++ range' (T.a+1+k) (T.b+1)) := by
  rw [show T.a+T.b+2=T.a+1+(T.b+1) by omega,range_add,map_append,map_map]
  apply Perm.append
  · have e : map g (range (T.a+1)) = range (T.a+1) := by
      refine (map_congr_left (g:=id) ?_).trans (map_id _)
      intro i hi
      have := mem_range.mp hi
      rw [eq i (by omega),ite_eq_left (by omega)];rfl
    rw [e]
  · apply Perm.trans _ (reverse_perm _)
    rw [reverse_range']
    refine Perm.of_eq (map_congr_left ?_)
    intro i hi
    have := mem_range.mp hi
    dsimp
    rw [eq _ (by omega)]
    dsimp [lab];(repeat' split) <;> omega

private theorem weights {T} (h : Good T) (k : Nat) (g : Nat → Nat)
    (eq : ∀ i, i≤T.a+T.b+1 → g i = if i ≤ T.a then i else lab T i+k) :
    ((graph T).map (weight g)).Perm (range' (1+k) (T.a+T.b+1)) := by
  unfold graph
  rw [map_map]
  let s := fun i => 1+k+(T.a+T.b+1)-1-i
  have p := h.2.map s
  rw [map_map] at p
  rw [map_congr_left (g:=s ∘ total) (by
    intro e he
    have := h.1 _ he
    dsimp [weight,gap,s,total]
    rw [eq e.1 (by omega),eq (T.a+1+e.2) (by omega)]
    simp only [lab,ite_eq_left this.1,ite_eq_right (show ¬T.a+1+e.2 ≤ T.a by omega)]
    omega)]
  refine p.trans ?_
  unfold s
  rw [← reverse_range']
  exact reverse_perm _

private theorem fits {T} (h : Good T) (e) (p : e ∈ graph T) :
    e.1 ≤ T.a+T.b+1 ∧ e.2 ≤ T.a+T.b+1 := by
  obtain ⟨v,m,rfl⟩ := mem_map.mp p
  have := h.1 _ m
  dsimp;omega

theorem plain {T} (h : Good T) : Grace (T.a+T.b+1) (graph T) (lab T) := by
  have e (i) (_ : i ≤ T.a+T.b+1) :
      lab T i = if i ≤ T.a then i else lab T i+0 := by
    unfold lab;split <;> rfl
  refine ⟨fits h,?_,weights h 0 _ e⟩
  have p := labels T 0 _ e
  rw [Nat.add_zero,range'_eq_map_range,← range_add,show T.a+1+(T.b+1)=T.a+T.b+2 by omega] at p
  exact p

theorem insert {T n es f i x} (h : Good T) (g : Grace n es f) (v : x≤n) (b : i≤T.a)
    (c : T.a+f x=i+n) : Grace (T.a+T.b+n+2) (fill T es i x) (packed T n f) := by
  let d := T.a+T.b+2
  let F := packed T n f
  have e (j) (u : j ≤ T.a+T.b+1) :
      F j = if j ≤ T.a then j else lab T j+(n+1) := by
    dsimp [F,packed];rw [ite_eq_left u,Nat.add_assoc]
  have old (j) : F (d+j) = T.a+1+f j := by
    dsimp [F,packed,d];rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
  constructor
  · intro y hy
    simp only [fill,mem_append,mem_cons,mem_map] at hy
    rcases hy with m|rfl|⟨a,ma,rfl⟩
    · have := fits h _ m;omega
    · dsimp;omega
    · have := g.1 _ ma;dsimp [shift];omega
  constructor
  · rw [show T.a+T.b+n+2+1=d+(n+1) by unfold d;omega,range_add,map_append,map_map]
    have core := g.2.1.map (fun y => T.a+1+y)
    rw [map_map,← range'_eq_map_range] at core
    rw [show packed T n f ∘ (fun j => d+j)=(fun y => T.a+1+y) ∘ f from funext old]
    apply Perm.trans ((labels T (n+1) _ e).append core)
    rw [append_assoc]
    apply Perm.trans (Perm.append_left _ perm_append_comm)
    rw [range'_append_1,range'_eq_map_range,← range_add,show T.a+1+(n+1+(T.b+1))=d+(n+1) by unfold d;omega,range_add]
  · have w : weight F ∘ shift d d = weight f := by
      funext a
      dsimp [weight,shift,gap]
      rw [old,old];omega
    have edge : weight F (i,d+x)=n+1 := by
      dsimp [weight,gap];rw [old,e i (by omega),ite_eq_left b];omega
    change ((graph T ++ (i,d+x)::es.map (shift d d)).map (weight F)).Perm _
    rw [map_append,map_cons,map_map,w,edge]
    apply Perm.trans ((weights h (n+1) _ e).append (g.2.2.cons (n+1)))
    apply Perm.trans perm_append_comm
    have mid : ((n+1)::range' 1 n).Perm (range' 1 (n+1)) := by
      rw [range'_1_concat,Nat.add_comm 1 n]
      exact perm_append_comm (l₁:=[n+1]) (l₂:=range' 1 n)
    apply Perm.trans (mid.append_right _)
    rw [range'_append_1,show n+1+(T.a+T.b+1)=T.a+T.b+n+2 by omega]
end Stitch
