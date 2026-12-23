import Batch
namespace Stitch
open List

private theorem same {l r : List Nat} (p : l.Perm r) (f : Nat → Nat) :
    (l.map f).sum = (r.map f).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ a b => exact a.trans b

private theorem tight {l : Edges} {a b : Edge → Nat} (h : ∀ e, a e ≤ b e) :
    (l.map a).sum ≤ (l.map b).sum ∧
    ((l.map a).sum = (l.map b).sum → ∀ e ∈ l, a e = b e) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have := h e
    simp only [map_cons,sum_cons]
    refine ⟨by omega,fun eq z hz => ?_⟩
    rcases mem_cons.mp hz with rfl|m
    · omega
    · exact ih.2 (by omega) _ m

private def score (t k i : Nat) := gap (2*i) (2*t+k+1)
private theorem choose (x y k : Nat) (pos : 0<k) (e : Edge) :
    let a := score (x+y) k (e.1+bump y k e.2)
    let b := score (x+y) k (bump (x+y) k (total e))
    a≤b ∧ (a=b → (e.2≤y ↔ total e≤x+y)) := by
  dsimp [score,gap,bump,total]
  (repeat' split) <;> omega

theorem exactFan {T x y k} (h : Good T) (a : x≤T.a) (b : y≤T.b) (pos : 0<k) :
    Good (fan T x y k) ↔ Cut T x y := by
  refine ⟨fun g => ⟨a,b,?_⟩,extend k h⟩
  let u := x+y+1
  let z := T.a+T.b+1-u
  let add := (range k).map fun j => u+j
  have canonical : (((T.edges.map total).map (bump (x+y) k)) ++ add).Perm
      (range (T.a+(T.b+k)+1)) := by
    apply Perm.trans ((h.2.map _).append_right _)
    rw [show T.a+T.b+1=u+z by unfold u z;omega,range_add,map_append,map_map]
    have p : map (bump (x+y) k) (range u) = range u := by
      refine (map_congr_left (g:=id) ?_).trans (map_id _)
      intro i hi
      have := mem_range.mp hi;unfold u at this;dsimp [bump];split <;> omega
    rw [p,append_assoc]
    refine (Perm.append_left _ perm_append_comm).trans ?_
    have q : bump (x+y) k ∘ (fun i => u+i) = fun i => u+k+i := by
      funext i;dsimp [u,bump];split <;> omega
    unfold add
    rw [q,← append_assoc,← range_add,← range_add,show u+k+z=T.a+(T.b+k)+1 by unfold z u;omega]
  have eq := same (g.2.trans canonical.symm) (score (x+y) k)
  have d : total ∘ (fun j => (x,y+1+j)) = fun i => u+i := by
    funext i;dsimp [total,u];omega
  simp only [fan,map_append,map_map,d,add,sum_append,Nat.add_right_cancel_iff] at eq
  have hit := (tight (l:=T.edges) (fun e => (choose x y k pos e).1)).2 eq
  exact fun e m => (choose x y k pos e).2 (hit e m)
end Stitch
