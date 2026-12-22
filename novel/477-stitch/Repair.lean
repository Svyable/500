import Forced
namespace Stitch
open List

private def unrow (b q i : Nat) := cell q (i%width b) (i/width b)
private theorem undo {b q i} (v : i<size b q) : unrow b q (row b q i)=i := by
  let t := i%(q+1)
  let c := i/(q+1)
  have l : c<width b := (Nat.div_lt_iff_lt_mul (by omega)).mpr v
  have eq : row b q i=width b * dir q c t+c := rfl
  unfold unrow
  rw [eq,Nat.add_comm _ c,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by unfold width;omega),Nat.div_eq_of_lt l,Nat.zero_add]
  have h : t≤q := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have d : dir q c (dir q c t)=t := by unfold dir;split <;> omega
  rw [cell,d,Nat.add_comm]
  exact Nat.mod_add_div _ _

private def move (b q t i : Nat) :=
  let m := size b q
  if i<m then unrow b q i else
  if i<2*m then m+bump t 1 (unrow b q (i-m)) else m+(t+1)

private theorem ml {b q i} (t) (h : i<size b q) :
    move b q t (row b q i)=i := by
  have v := mem_range.mp ((rows b q).mem_iff.mp (mem_map.mpr ⟨i,mem_range.mpr h,rfl⟩))
  simp [move,v,undo h]

private theorem mh {b q i} (t) (h : i<size b q) :
    move b q t (size b q+row b q i)=size b q+bump t 1 i := by
  have v := mem_range.mp ((rows b q).mem_iff.mp (mem_map.mpr ⟨i,mem_range.mpr h,rfl⟩))
  unfold move;dsimp only
  rw [ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,undo h]

private theorem extra (b q t) : move b q t (2*size b q)=size b q+(t+1) := by
  unfold move;dsimp only;(repeat' split) <;> omega

private theorem one {m t : Nat} (p : t<m) :
    ((range m).map (bump t 1) ++ [t+1]).Perm (range (m+1)) := by
  let k := m-(t+1)
  have eq : m=t+1+k := by unfold k;omega
  rw [eq,range_add,map_append,map_map,append_assoc]
  have a : map (bump t 1) (range (t+1))=range (t+1) := by
    refine (map_congr_left (g:=id) ?_).trans (map_id _)
    intro i v
    have := mem_range.mp v;dsimp [bump];split <;> omega
  rw [a]
  apply Perm.trans (Perm.append_left _ perm_append_comm)
  have f : bump t 1 ∘ (fun i => t+1+i) = fun i => t+1+1+i := by
    funext i;dsimp [bump];split <;> omega
  rw [f,←append_assoc,←range_succ,←range_add,show t+1+1+k=t+1+k+1 by omega]

private theorem permMove {b q t} (p : t<size b q) :
    ((range (2*size b q+1)).map (move b q t)).Perm (range (2*size b q+1)) := by
  let m := size b q
  have r := (rows b q).symm
  have h := (r.append (r.map (fun i => m+i))).append_right [2*m]
  have eq : range (2*m+1)=range m ++ map (fun i => m+i) (range m) ++ [2*m] := by
    rw [range_succ,←range_add,show m+m=2*m by omega]
  rw [eq]
  apply Perm.trans (h.map _)
  have l : map (move b q t ∘ row b q) (range m) = range m := by
    refine (map_congr_left (g:=id) ?_).trans (map_id _)
    exact fun _ v => ml t (mem_range.mp v)
  have u : map (move b q t ∘ ((fun i => m+i) ∘ row b q)) (range m) =
      map ((fun i => m+i) ∘ bump t 1) (range m) :=
    map_congr_left fun _ v => mh t (mem_range.mp v)
  simp only [map_append,map_map,map_cons,map_nil,append_assoc]
  rw [l,u,extra]
  apply Perm.append_left
  have o := (one p).map (fun i => m+i)
  rw [range_succ,map_append,map_append,map_map] at o
  rw [show 2*m=m+m by omega];exact o

theorem sizes (b q) : (grid b q).a+1=size b q ∧ (grid b q).b+1=size b q ∧ q<size b q := by
  have h := dims b q 0 (2*b)
  unfold grid size width
  rw [Nat.mul_comm (2*b+1) (q+1),Nat.mul_succ (q+1) (2*b)];omega

theorem repair : Repair := by
  intro b q t h
  let T := grid b q
  let m := size b q
  let F := fan T t t 1
  let f := lab F
  let R := move b q t
  obtain ⟨a,r,s⟩ := sizes b q
  have v : t<size b q := by omega
  have p : Good T := stripGood b q 0 _
  have g : Grace (2*m) (graph F) f := by
    have eq : F.a+F.b+1=2*m := by dsimp [F,fan,T,m];omega
    rw [←eq];exact plain (extend _ p (cuts _ _ _ h))
  refine ⟨f ∘ R,?_,?_,?_⟩
  · intro e l
    rcases mem_cons.mp l with eq|l
    · rw [eq]
      have := mem_range.mp ((rows b q).mem_iff.mp
        (mem_map.mpr ⟨t,mem_range.mpr v,(transpose b q).2.2 t h⟩))
      dsimp;omega
    obtain ⟨z,w,rfl⟩ := mem_map.mp l
    have l := (initial b q).1 _ w
    dsimp [flat] at l ⊢
    omega
  · rw [←map_map]
    exact ((permMove v).map f).trans g.2.1
  · apply Perm.trans _ g.2.2
    have first : R (width b*t)=t := by rw [←(transpose b q).2.2 t h];exact ml _ v
    have oldw :
        map (weight (f ∘ R) ∘ ((fun e : Edge => (e.1,m+e.2)) ∘
          (fun e : Edge => (row b q e.1,row b q e.2)))) T.edges =
        map (weight f ∘ ((fun e : Edge => (e.1,m+e.2)) ∘
          (fun e : Edge => (e.1,bump t 1 e.2)))) T.edges := by
      refine map_congr_left ?_
      intro e me
      have u := p.1 e me
      dsimp [T] at u
      dsimp [weight,R,m]
      rw [ml _ (by omega),mh _ (by omega)]
    have n : size b q-1+1=m := by unfold m;omega
    have e : T.a+1=m := a
    unfold added
    simp only [graph,flat,fan,F,map_cons,map_append,map_map,n,e]
    change weight (f ∘ R) (width b*t,2*m) :: _ ~ _
    rw [oldw]
    have last : weight (f ∘ R) (width b*t,2*m) = weight f (t,m+(t+1)) := by
      dsimp [weight];rw [first,show R (2*m)=m+(t+1) from extra b q t]
    rw [last]
    exact perm_append_comm (l₁:=[weight f (t,m+(t+1))])
      (l₂:=map (weight f ∘ ((fun e : Edge => (e.1,m+e.2)) ∘
          (fun e : Edge => (e.1,bump t 1 e.2)))) T.edges)

theorem separation : Separation := by
  intro b pos m es
  refine ⟨?_,repair b 9 5 (by decide),fun f g => forced b f pos g⟩
  have e : (flat b 9).a+(flat b 9).b+1=2*m-1 := by
    have := sizes b 9;dsimp [flat,m];omega
  rw [←e]
  exact plain (initial b 9)
end Stitch
