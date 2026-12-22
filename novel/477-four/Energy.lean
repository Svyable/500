import Orbit
namespace Four

def err (n : Nat) (u : Seq) (i : Nat) : Int := ((i:Int)+u i-n)^2
def mass (n i : Nat) : Int := (i:Int)*(n-i : Int)

theorem partition (s : List Nat) (p : Nat → Bool) :
    (s.filter p).length + (s.filter fun i => !(p i)).length = s.length := by
  induction s with
  | nil => rfl
  | cons x t ih => cases e : p x <;> simp [e] <;> omega

private theorem massBound {n : Nat} {u : Seq} (b : ∀ i ∈ labels n, u i ≤ n) :
    total (labels n) (mass n) ≤ total (labels n) (fun i => mass n (u i)) +
      total (leaves n u) (mass n) := by
  let p := fun i => ((labels n).map u).contains i
  · have sub : (labels n).filter p ⊆ (labels n).map u := by
      intro i a
      exact List.contains_iff_mem.mp (List.mem_filter.mp a).2
    have t := subsetSum (f:=mass n) ((nd n).filter p) sub (by
      intro i a
      obtain ⟨j,m,rfl⟩ := List.mem_map.mp a
      exact Int.mul_nonneg (by omega) (by have := b j m;omega))
    rw [mapSum] at t
    rw [filtered _ p (mass n)]
    exact Int.add_le_add_right t _


private theorem moments (n : Nat) :
    6 * total (labels n) (fun i => (i:Int)^2) = (n:Int)*(n+1)*(2*n+1) ∧
    2 * total (labels n) (fun i => (i:Int)) = (n:Int)*(n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    unfold labels total at *
    rw [List.range'_1_concat,List.map_append,List.sum_append,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natCast_add,
      Int.natCast_one,Int.add_zero]
    obtain ⟨a,b⟩ := ih
    constructor <;> grind

private theorem factor (l : List Nat) (f : Price) (a : Int) :
    total l (fun i => a*f i) = a*total l f := by
  unfold total
  induction l <;> simp_all [Int.mul_add]

private theorem massSum (n : Nat) :
    total (labels n) (mass n) + total (labels n) (fun i => (i:Int)^2) =
      (n:Int)*total (labels n) (fun i => (i:Int)) := by
  rw [← addSum,← factor]
  congr 1
  funext i
  unfold mass
  grind

theorem energy {n u} (t : Tree n u) :
    2*total (labels n) (err n u) + (n:Int)*n ≤
      (n:Int) + (leaves n u).length * (n:Int)^2 := by
  let sq : Price := fun i => (i:Int)^2
  have point : (fun i => err n u i + (sq (w u i)+2*mass n (u i))) =
      (fun i => ((n:Int)^2) + (-2)*mass n i) := by
    funext i
    unfold err sq mass w gap
    have g : ((i-u i+(u i-i):Nat):Int) = (i:Int) - u i ∨
        ((i-u i+(u i-i):Nat):Int) = (u i:Int) - i := by omega
    rcases g with e|e <;> rw [e] <;> grind
  have h := congrArg (total (labels n)) point
  rw [addSum,addSum,addSum,factor _ (fun i => mass n (u i)),factor _ (mass n),
    ← mapSum _ (w u) sq,sameSum t.graceful,constSum] at h
  have len : (labels n).length = n := List.length_range'
  rw [len] at h
  have bound := massBound (n:=n) (u:=u) t.bound
  have cap := mono (s:=leaves n u) (f:=fun i => 4*mass n i) (g:=fun _ => (n:Int)^2)
    (fun i _ => by unfold mass;have := Int.sq_nonneg ((n:Int)-2*i);grind)
  rw [factor,constSum] at cap
  have m := massSum n
  obtain ⟨a,b⟩ := moments n
  unfold sq at h
  have id : 2*total (labels n) (err n u) + (n:Int)*n +
      4*total (labels n) (fun i => mass n (u i)) =
      (n:Int) + 4*total (labels n) (mass n) := by grind
  rw [Int.mul_comm ((leaves n u).length:Int)]
  omega
end Four
