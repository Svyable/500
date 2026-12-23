import Batch
namespace Stitch
open List
@[simp] theorem pa (q) : (path q).a=q := by cases q <;> rfl
@[simp] theorem pb (q) : (path q).b=q := by cases q <;> rfl
@[simp] theorem ca (q c) : (column q c).a=q := by simp [column,flip];split <;> simp_all
@[simp] theorem cb (q c) : (column q c).b=q := by simp [column,flip];split <;> simp_all
theorem dims (b q c k) :
    (strip b q c k).a=q+(q+1)*k ∧ (strip b q c k).b=q+(q+1)*k := by
  induction k generalizing c with
  | zero => simp [strip]
  | succ k ih =>
    obtain ⟨a,d⟩ := ih (c+1)
    simp only [strip,join,ca,cb,a,d,Nat.mul_succ];omega

theorem line (q) : Good (path q) := by
  induction q with
  | zero => constructor <;> simp [path,total,range_succ]
  | succ q ih =>
    constructor
    · intro e m
      change e ∈ (path q).edges ++ [(q,q+1),(q+1,q+1)] at m
      simp at m
      rw [pa,pb]
      rcases m with m|rfl|rfl
      · simpa using (show e.1≤q+1 ∧ e.2≤q+1 by have := ih.1 _ m;simp at this;omega)
      · simp
      · simp
    · have p := ih.2
      rw [pa,pb] at p
      rw [pa,pb,show q+1+(q+1)+1=(q+q+1)+1+1 by omega,range_succ,range_succ]
      simp only [path,map_append,map_cons,map_nil,total,append_assoc,cons_append,nil_append]
      rw [show q+(q+1)=q+q+1 by omega, show q+1+(q+1)=q+q+2 by omega]
      exact p.append_right _

theorem stripGood (b q c k) : Good (strip b q c k) := by
  have unit (j) : Good (column q j) := by
    unfold column;split
    · exact line _
    · exact rev (line _)
  induction k generalizing c with
  | zero => exact unit _
  | succ k ih =>
    rw [strip]
    apply glue (unit c) (ih _)
    · rw [ca];unfold dir endrow;(repeat' split) <;> omega
    · rw [(dims _ _ _ _).2];unfold dir endrow;(repeat' split) <;> omega

theorem staircase (q x) (v : x ≤ q) : Cut (path q) x x := by
  refine ⟨by simpa,by simpa,?_⟩
  intro e m
  suffices e.1 ≤ e.2 ∧ e.2 ≤ e.1+1 by unfold total;omega
  clear v
  induction q with
  | zero => simp [path] at m;subst e;simp
  | succ q ih =>
    simp [path] at m
    rcases m with m|rfl|rfl
    · exact ih m
    · simp
    · simp

theorem cuts (b q x) (v : x≤q) : Cut (grid b q) x x := by
  suffices ∀ k, Cut (strip b q 0 k) x x from this _
  intro k
  cases k with
  | zero => simpa [strip,column] using staircase q x v
  | succ k =>
    rw [strip]
    have eq : column q 0=path q := by simp [column]
    rw [eq]
    refine ⟨by simp [join];omega,by simp [join];omega,?_⟩
    intro e m
    simp only [join,mem_append,mem_cons,mem_map,pa,pb] at m
    rcases m with m|rfl|⟨z,_,rfl⟩
    · exact (staircase q x v).2.2 _ m
    · simp [dir,endrow,total];split <;> omega
    · dsimp [shift,total];omega

theorem family : GridExtension := by
  intro b q rs cond
  apply batch _ _ (stripGood _ _ _ _)
  intro r m
  obtain ⟨e,v⟩ := cond r m
  rw [← e]
  exact cuts b q _ v
end Stitch
