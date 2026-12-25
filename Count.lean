module
public import Clone

@[expose] public section

namespace Erdos600
open Classical
variable {V : Type}

noncomputable def deg (G : V → V → Prop) (L : List V) (x : V) :=
  L.countP fun y => decide (G x y)

noncomputable def arcs (G : V → V → Prop) (L : List V) :=
  (L.map (deg G L)).sum

theorem cloneDegree (G : V → V → Prop) (v : V) (L : List V) (x : Option V) :
    deg (Clone G v) (none :: L.map some) x =
      deg G L (x.getD v) + if G (x.getD v) v then 1 else 0 := by
  unfold deg
  rw [List.countP_cons]
  simp only [decide_eq_true_eq]
  unfold Clone
  congr 1
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.countP_cons]
    rw [ih]
    rfl

theorem clone_count (G : V → V → Prop) (v : V) (L : List V)
    (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x) :
    arcs (Clone G v) (none :: L.map some) = arcs G L + 2 * deg G L v := by
  let f := deg (Clone G v) (none :: L.map some)
  have rows (T : List V) :
      ((T.map some).map f).sum = (T.map (deg G L)).sum + deg G T v := by
    induction T with
    | nil => rfl
    | cons x T ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      have h : f (some x) = deg G L x + if G v x then 1 else 0 := by
        unfold f
        rw [cloneDegree]
        simp only [Option.getD_some, show G x v ↔ G v x from ⟨sym,sym⟩]
      rw [h]
      unfold deg
      rw [List.countP_cons]
      simp only [decide_eq_true_eq]
      omega
  have hv : f none = deg G L v := by
    unfold f
    rw [cloneDegree]
    simp [irr]
  change ((none :: L.map some).map f).sum = _
  rw [List.map_cons,List.sum_cons,hv,rows]
  unfold arcs
  omega

private theorem average (d : V → Nat) (L : List V) (B : Nat)
    (h : ∀ x ∈ L, d x ≤ B) : (L.map d).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Counts oriented edges so there is no division by two. -/
def Realized (n r m : Nat) : Prop :=
  ∃ (V : Type) (L : List V) (G : V → V → Prop),
    L.length = n ∧ L.Nodup ∧ (∀ x, x ∈ L) ∧
    (∀ x, ¬ G x x) ∧ (∀ {x y}, G x y → G y x) ∧
    (∀ x y, G x y → Book G (r-1) x y) ∧ arcs G L = m

def Maximum (n r m : Nat) : Prop :=
  Realized n r m ∧ ∀ k, Realized n r k → k ≤ m

theorem clone_budget {V : Type} {L : List V} {G : V → V → Prop}
    {r b : Nat} (hr : 2 ≤ r) (nd : L.Nodup) (all : ∀ x, x ∈ L)
    (irr : ∀ x, ¬ G x x) (sym : ∀ {x y}, G x y → G y x)
    (old : ∀ x y, G x y → Book G (r-1) x y)
    (high : Maximum (L.length+1) (r+1) b) (x : V) : arcs G L + 2*deg G L x ≤ b := by
  rw [← clone_count G x L irr sym]
  apply high.2
  obtain ⟨i,s,p⟩ := clone_books x irr sym old hr
  refine ⟨Option V,none :: L.map some,Clone G x,by simp,?_,?_,i,fun {_ _} => s _ _,?_,rfl⟩
  · apply List.pairwise_cons.mpr
    constructor
    · simp
    · exact List.pairwise_map.mpr (List.Pairwise.imp (by simp) nd)
  · rintro (_ | y)
    · simp
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y,all y,rfl⟩)
  · simp only [Nat.add_sub_cancel]
    exact p

/-- Keep the integral degree increment instead of averaging it away. -/
theorem degree_step {n r m b : Nat} (hn : 0 < n) (hr : 2 ≤ r)
    (low : Realized n r m) (high : Maximum (n+1) (r+1) b) :
    ∃ d, m ≤ n*d ∧ m + 2*d ≤ b := by
  obtain ⟨V,L,G,rfl,nd,all,irr,sym,old,rfl⟩ := low
  have point := clone_budget hr nd all irr sym old high
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L (by intro h; simp [h] at hn)
  have one := point x
  refine ⟨(b - arcs G L)/2, ?_, by omega⟩
  exact average (deg G L) L _ (fun y _ => by have := point y; omega)

theorem recurrence {n r m b : Nat} (hr : 2 ≤ r)
    (low : Realized n r m) (high : Maximum (n+1) (r+1) b) :
    (n+2)*m ≤ n*b := by
  obtain ⟨V,L,G,rfl,nd,all,irr,sym,old,rfl⟩ := low
  have point := clone_budget hr nd all irr sym old high
  have ub := average (fun x => arcs G L + 2*deg G L x) L b (fun x _ => point x)
  have total (T : List V) :
      (T.map (fun x => arcs G L + 2*deg G L x)).sum =
        T.length * arcs G L + 2*(T.map (deg G L)).sum := by
    induction T with
    | nil => simp
    | cons x T ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  rw [total] at ub
  rw [Nat.add_mul]
  exact ub

#print axioms degree_step
#print axioms clone_count
#print axioms recurrence
end Erdos600
