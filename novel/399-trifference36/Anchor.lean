import Reflection
namespace ParallelBlock

-- The four projective directions have multiplicities 4,2,3,2.
def row (a b : Fin 3) : Word := fun i =>
  match i.val with
  | 1 | 5 => a+b
  | 2 | 6 | 10 => a-b
  | 3 | 7 => b
  | _ => a

def anchor (x : Word) : Prop := ∃ a b, row a b = x

theorem anchorClosed (x y : Word) (hx : anchor x) (hy : anchor y) :
    anchor (mirror x y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a-c,b-d,?_⟩
  funext i
  exact (show ∀ (p q r s : Fin 3) (j : Fin 11),
    row (p-r) (q-s) j = row p q j - row r s j by decide +kernel) a b c d i

set_option maxHeartbeats 0 in
theorem anchorCode : code anchor := by
  have test : ∀ a b c d e f : Fin 3,
      (a,b) ≠ (c,d) → (c,d) ≠ (e,f) → (a,b) ≠ (e,f) →
      ∃ i : Fin 11, row a b i ≠ row c d i ∧ row c d i ≠ row e f i ∧
        row a b i ≠ row e f i := by decide +kernel
  intro x y z hx hy hz xy yz xz
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  obtain ⟨e,f,rfl⟩ := hz
  exact test a b c d e f (by rintro ⟨⟩; exact xy rfl)
    (by rintro ⟨⟩; exact yz rfl) (by rintro ⟨⟩; exact xz rfl)

theorem anchorExtension (v : Word)
    (ok : ∀ x y, anchor x → anchor y → x ≠ y → rainbow x y v) :
    code (fun w => anchor w ∨ anchor (mirror v w)) :=
  completeParallel anchor v anchorClosed anchorCode ok

#print axioms anchorExtension
end ParallelBlock
