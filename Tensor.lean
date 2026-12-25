module
public import Count

@[expose] public section
namespace Erdos600
open Classical

/-- Three copies of the vertex list, each marked by a different color. -/
def copies {V : Type} (L : List V) : List (Fin 3 × V) :=
  L.map (Prod.mk 0) ++ L.map (Prod.mk 1) ++ L.map (Prod.mk 2)

def tensor {V : Type} (G : V → V → Prop) (x y : Fin 3 × V) :=
  x.1 ≠ y.1 ∧ G x.2 y.2

private theorem third : ∀ i j : Fin 3, i ≠ j →
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ ∀ l : Fin 3, i ≠ l → j ≠ l → l = k := by
  intro i j hij
  have spl : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases spl i with rfl | rfl | rfl <;> rcases spl j with rfl | rfl | rfl <;>
    first | contradiction | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩

private theorem doubled {V : Type} (G : V → V → Prop) (L : List V) (x : Fin 3 × V) :
    deg (tensor G) (copies L) x = 2*deg G L x.2 := by
  have aux (i : Fin 3) :
      (L.map (Prod.mk i)).countP (fun y => decide (tensor G x y)) =
      if x.1 = i then 0 else deg G L x.2 := by
    rw [List.countP_map]
    by_cases h : x.1 = i
    · rw [ite_eq_left h]
      apply List.countP_eq_zero.mpr
      simp [tensor,h]
    rw [ite_eq_right h]
    simp [tensor,h,deg,Function.comp_def]
  unfold copies
  change List.countP _ (_ ++ _ ++ _) = _
  rw [List.countP_append,List.countP_append,aux,aux,aux]
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h x.1 with a | a | a <;> simp [a] <;> omega

def Regular (n d : Nat) : Prop :=
  ∃ (V : Type) (L : List V) (G : V → V → Prop),
    L.length = n ∧ L.Nodup ∧ (∀ x, x ∈ L) ∧
    (∀ x, ¬ G x x) ∧ (∀ {x y}, G x y → G y x) ∧
    (∀ x y, G x y → ∃ z, Page G x y z ∧ ∀ w, Page G x y w → w = z) ∧
    ∀ x, deg G L x = d

theorem tensor_step {n d} (h : Regular n d) : Regular (3*n) (2*d) := by
  obtain ⟨V,L,G,rfl,nd,all,_,sym,uniq,reg⟩ := h
  refine ⟨Fin 3 × V,copies L,tensor G,?_,?_,?_,fun _ h => h.1 rfl,
    fun {_ _} h => ⟨Ne.symm h.1,sym h.2⟩,?_,fun x => (doubled G L x).trans (reg _ ▸ rfl)⟩
  · simp [copies]; omega
  · have hh (i : Fin 3) : (L.map (Prod.mk i)).Nodup := by
      exact List.pairwise_map.mpr (List.Pairwise.imp (by simp) nd)
    have sep (i j : Fin 3) (ne : i ≠ j) :
        ∀ a ∈ L.map (Prod.mk i), ∀ b ∈ L.map (Prod.mk j), a ≠ b := by
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      exact fun e => ne (congrArg Prod.fst e)
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨hh _, hh _,sep _ _ (by decide)⟩,hh _,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact sep 0 2 (by decide) a h
    exact sep 1 2 (by decide) a h
  · rintro ⟨i,x⟩
    have h₃ : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases h₃ i with rfl | rfl | rfl <;> simp [copies,all]
  · intro x y hxy
    obtain ⟨k,hx,hy,hu⟩ := third _ _ hxy.1
    obtain ⟨z,⟨zx,zy⟩,uz⟩ := uniq _ _ hxy.2
    exact ⟨(k,z),⟨⟨hx,zx⟩,⟨hy,zy⟩⟩,fun w hw =>
      Prod.ext (hu _ hw.1.1 hw.2.1) (uz _ ⟨hw.1.2,hw.2.2⟩)⟩

private theorem base : Regular 3 2 := by
  refine ⟨Fin 3,[0,1,2],(· ≠ ·),rfl,by decide,by decide,
    fun _ h => h rfl,fun {_ _} h => Ne.symm h,?_,?_⟩
  · intro x y ne
    obtain ⟨z,hx,hy,hu⟩ := third x y ne
    exact ⟨z,⟨hx,hy⟩,fun w h => hu _ h.1 h.2⟩
  intro x
  have h : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h x with rfl | rfl | rfl <;> simp [deg,List.countP_cons]

theorem rich (t : Nat) : ∃ n d, t < n ∧ t < d ∧ Regular n d := by
  induction t with
  | zero => exact ⟨3,2,by decide,by decide,base⟩
  | succ t ih =>
    obtain ⟨n,d,hn,hd,h⟩ := ih
    exact ⟨3*n,2*d,by omega,by omega,tensor_step h⟩

theorem realize_regular {n d r : Nat} (hr : 2 ≤ r) (h : Regular n d) :
    Realized n r (n*d) := by
  obtain ⟨V,L,G,rfl,nd,all,irr,sym,uniq,reg⟩ := h
  refine ⟨V,L,G,rfl,nd,all,irr,@sym,?_,?_⟩
  · intro x y xy
    obtain ⟨z,hz,hu⟩ := uniq _ _ xy
    exact ⟨⟨z,hz⟩,[z],by simp; omega,fun w hw => by simp [hu w hw]⟩
  have rows (T : List V) : (T.map (deg G L)).sum = T.length*d := by
    induction T with
    | nil => simp
    | cons x T ih =>
      simp only [List.map_cons,List.sum_cons,ih,reg,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  exact rows L

/-- The only external growth premise is subquadratic sparsity, needed
merely on a subsequence. Both levels count oriented edges. -/
theorem graph_gaps {r : Nat} (hr : 2 ≤ r) {F H : Nat → Nat}
    (low : ∀ n, Maximum n r (F n)) (high : ∀ n, Maximum n (r+1) (H n))
    (sparse : ∀ D N : Nat, ∃ M ≥ N, D*F M < M*(M+1)) :
    ∀ C L : Nat, ∃ m > L, F m + C < H m := by
  apply unbounded_gaps (fun n _ => recurrence hr (low n).1 (high _)) sparse
  intro C L
  obtain ⟨n,d,hn,hd,h⟩ := rich (C+L)
  have lt := Nat.mul_lt_mul_of_pos_left (show C < d by omega) (show 0 < n by omega)
  exact ⟨n,by omega,Nat.lt_of_lt_of_le lt ((low n).2 _ (realize_regular hr h))⟩

#print axioms tensor_step
#print axioms graph_gaps
end Erdos600
