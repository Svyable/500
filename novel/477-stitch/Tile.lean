import Spec
namespace Stitch
open List

theorem glue {S T i j} (h : Good S) (g : Good T) (c : i+j=S.a) (p : j≤T.b) :
    Good (join S T i j) := by
  constructor
  · intro e he
    simp only [join,mem_append,mem_cons,mem_map] at he
    dsimp only [join]
    rcases he with m|rfl|⟨v,m,rfl⟩
    · have := h.1 _ m;omega
    · dsimp;omega
    · have := g.1 _ m;dsimp [shift];omega
  dsimp only [join]
  rw [map_append,map_cons,map_map]
  let s := S.a+S.b+1
  have eq : total ∘ shift (S.a+1) (S.b+1) = (fun x => s+1+x) ∘ total := by
    funext e;dsimp [shift,total,s];omega
  rw [eq,← map_map,show total (i,S.b+1+j)=s by dsimp [total,s];omega]
  apply Perm.trans ((h.2).append ((g.2.map (fun x => s+1+x)).cons s))
  rw [← range'_eq_map_range,← range'_succ,range'_eq_map_range,← range_add,show S.a+S.b+1+(T.a+T.b+1+1)=S.a+1+T.a+(S.b+1+T.b)+1 by omega]

theorem rev {T} (h : Good T) : Good (flip T) := by
  constructor
  · intro e he
    obtain ⟨v,_,rfl⟩ := mem_map.mp he
    dsimp [flip];omega
  dsimp [flip]
  rw [map_map]
  have eq := h.2.map (fun x => T.a+T.b+1-1-x)
  rw [map_map] at eq
  rw [map_congr_left (g:=(fun x => T.a+T.b+1-1-x) ∘ total) (by
    intro e he;have := h.1 _ he;dsimp [total];omega)]
  refine eq.trans ?_
  have p := @reverse_range' 0 (T.a+T.b+1)
  rw [← range_eq_range',Nat.zero_add] at p
  rw [← p]
  exact reverse_perm _

theorem extend {T x y} (k) (h : Good T) (c : Cut T x y) : Good (fan T x y k) := by
  obtain ⟨hx,hy,cut⟩ := c
  constructor
  · intro e he
    simp only [fan,mem_append,mem_map,mem_range] at he
    dsimp only [fan]
    rcases he with ⟨v,hv,rfl⟩|⟨j,hj,rfl⟩
    · have := h.1 _ hv;dsimp [bump];split <;> omega
    · dsimp;omega
  let u := x+y+1
  let z := T.a+T.b+1-u
  dsimp [fan]
  rw [map_append,map_map,map_map]
  have aux := h.2.map (bump (x+y) k)
  rw [map_map] at aux
  rw [map_congr_left (g:=bump (x+y) k ∘ total) (by
    intro e he;have := cut e he;dsimp [bump,total] at *;(repeat' split) <;> omega)]
  apply Perm.trans (aux.append .rfl)
  rw [show T.a+T.b+1=u+z by unfold u z;omega,range_add,map_append,map_map]
  have a : map (bump (x+y) k) (range u) = range u := by
    refine (map_congr_left (g:=id) ?_).trans (map_id _)
    intro i hi
    have := mem_range.mp hi;unfold u at this;dsimp [bump];split <;> omega
  rw [a,append_assoc]
  refine (Perm.append_left _ perm_append_comm).trans ?_
  have b : bump (x+y) k ∘ (fun i => u+i) = fun i => u+k+i := by
    funext i;dsimp [u,bump];split <;> omega
  have d : total ∘ (fun j => (x,y+1+j)) = fun i => u+i := by
    funext i;dsimp [total,u];omega
  rw [b,d,← append_assoc,← range_add,← range_add,show u+k+z=T.a+(T.b+k)+1 by unfold z u;omega]
end Stitch
