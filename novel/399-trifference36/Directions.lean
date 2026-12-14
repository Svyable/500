import Saturation
namespace CosetSaturation
variable {I : Type}

def plane (a b : W I) (x y : Fin 3) : W I := fun i => x * a i + y * b i

-- In a trifferent plane every projective direction occurs among its columns.
-- The last two conclusions use the slopes +1 and -1.
theorem allDirections (a b : W I)
    (ind : ∀ x y u v, plane a b x y = plane a b u v → (x,y) = (u,v))
    (ok : valid (fun w => ∃ x y, plane a b x y = w)) :
    (∃ i, a i ≠ 0 ∧ b i = 0) ∧ (∃ i, b i ≠ 0 ∧ a i = 0) ∧
    (∃ i, a i ≠ 0 ∧ b i = a i) ∧ (∃ i, a i ≠ 0 ∧ b i = -a i) := by
  have test (x y u v : Fin 3) (p : (0,0) ≠ (x,y)) (q : (x,y) ≠ (u,v))
      (r : (0,0) ≠ (u,v)) (P : Fin 3 → Fin 3 → Prop)
      (h : ∀ m n : Fin 3, 0*m+0*n ≠ x*m+y*n →
         x*m+y*n ≠ u*m+v*n → 0*m+0*n ≠ u*m+v*n → P m n) :
      ∃ i, P (a i) (b i) := by
    obtain ⟨i,s,t,w⟩ := ok _ _ _ ⟨0,0,rfl⟩ ⟨x,y,rfl⟩ ⟨u,v,rfl⟩
      (fun e => p (ind _ _ _ _ e)) (fun e => q (ind _ _ _ _ e))
      (fun e => r (ind _ _ _ _ e))
    exact ⟨i,h _ _ s t w⟩
  exact ⟨test 1 1 2 1 (by decide) (by decide) (by decide)
           (fun m n => m ≠ 0 ∧ n = 0) (by decide),
         test 1 1 1 2 (by decide) (by decide) (by decide)
           (fun m n => n ≠ 0 ∧ m = 0) (by decide),
         test 1 0 0 2 (by decide) (by decide) (by decide)
           (fun m n => m ≠ 0 ∧ n = m) (by decide),
         test 1 0 0 1 (by decide) (by decide) (by decide)
           (fun m n => m ≠ 0 ∧ n = -m) (by decide)⟩
#print axioms allDirections
end CosetSaturation
