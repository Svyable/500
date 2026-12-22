import Gap
namespace Stitch
open List

theorem ordered {T x y u v} (h : Good T) (p : Cut T x y) (r : Cut T u v)
    (l : y ≤ v) : x+y ≤ u+v := by
  have a := p.1
  have b := p.2.1
  have m := h.2.mem_iff.mpr (show x+y ∈ range (T.a+T.b+1) from mem_range.mpr (by omega))
  obtain ⟨e,m,d⟩ := mem_map.mp m
  have := p.2.2 _ m
  have := r.2.2 _ m
  omega

theorem keep {T x y u v} (k) (h : Good T) (p : Cut T x y) (r : Cut T u v) :
    Cut (fan T x y k) u (if y ≤ v then v+k else v) := by
  have a := r.2.1
  refine ⟨r.1,by dsimp [fan];split <;> omega,?_⟩
  intro e m
  simp only [fan,mem_append,mem_map,mem_range] at m
  have o : y ≤ v → x+y ≤ u+v := ordered h p r
  have s : v ≤ y → u+v ≤ x+y := ordered h r p
  rcases m with ⟨z,m,rfl⟩|⟨j,m,rfl⟩
  · have l := p.2.2 _ m
    have g := r.2.2 _ m
    dsimp [bump,total] at l g ⊢
    (repeat' split) <;> omega
  · dsimp [total];split <;> omega

theorem run (T rs) (h : Good T) (p : Ready T rs) : Good (grow T rs) := by
  cases rs with
  | nil => simpa [grow]
  | cons r rs =>
    obtain ⟨x,y,k⟩ := r
    have cut : Cut T x y := p _ mem_cons_self
    rw [grow]
    apply run _ _ (extend k h cut)
    intro a m
    obtain ⟨r,ms,rfl⟩ := mem_map.mp m
    exact keep k h cut (p r (mem_cons_of_mem _ ms))
termination_by rs.length
decreasing_by simp_all

theorem batch : Batch := fun T rs h p => plain (run T rs h p)
end Stitch
