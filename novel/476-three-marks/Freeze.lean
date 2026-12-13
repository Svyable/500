import Transfer

namespace ThreeMarks
open Matrix Finset Equiv
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

def lock (A : Matrix I I K) (r : I) : Matrix I I K :=
  of fun t x => if t = r then A t x else 0

def freeze (s : Finset I) (G : Cells I K) (p : Board I) : Cells I K :=
  fun i j => if i ∈ s then lock (G i j) (p i j) else G i j

def reset (s : Finset I) (p : Board I) : Board I := fun i => if i ∈ s then p i else 1

lemma cols (s : Finset I) (G : Cells I K) (p q : Board I) :
    ∏ j, (col (freeze s G (reset s p)) q j).det =
      if reset s p = reset s q then ∏ j, (col G q j).det else 0 := by
  by_cases h : reset s p = reset s q
  · rw [ite_eq_left h, h]
    refine prod_congr rfl fun j _ => congrArg Matrix.det ?_
    ext x i
    by_cases hi : i ∈ s <;> simp [col, freeze, reset, hi, lock]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hs : i ∈ s := by
      by_contra hn
      exact hi (by simp [reset, hn])
    have hp : p i ≠ q i := by simpa [reset, hs] using hi
    obtain ⟨j,hj⟩ := not_forall.mp (mt Equiv.ext hp)
    apply prod_eq_zero (mem_univ j)
    apply det_eq_zero_of_column_eq_zero i
    intro x
    simp [col, freeze, lock, reset, hs, Ne.symm hj]

theorem can_freeze (s : Finset I) (G : Cells I K) (h : placed G ≠ 0) :
    ∃ p, placed (freeze s G p) ≠ 0 := by
  have eq : ∑ p ∈ univ.image (reset s), placed (freeze s G p) = placed G := by
    unfold placed
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single_of_mem (reset s q) (mem_image_of_mem _ (mem_univ q))]
    · rw [cols, ite_eq_left rfl]
    · intro r hr ne
      obtain ⟨p,_,rfl⟩ := mem_image.mp hr
      rw [cols, ite_eq_right ne, mul_zero]
  rw [← eq] at h
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨p,hp⟩

/-- An allowed lock fixes existing rows, while the other operators stay
unconstrained until those bases arrive. -/
def ready (s : Finset I) (B : I → Matrix I I K) (p : Board I) : Prop :=
  placed (fun i j => if i ∈ s then lock (B i) (p i j) else 1) ≠ 0

lemma freeze_mask (s : Finset I) (B : I → Matrix I I K) (G : Cells I K)
    (mask : ∀ i j a, G i j a = B i a ∨ G i j a = 0)
    (rest : ∀ i ∉ s, ∀ j, G i j = 1) (h : placed G ≠ 0) :
    ∃ p, ready s B p := by
  obtain ⟨p,hp⟩ := can_freeze s G h
  have e (i : I) (hi : i ∈ s) (j : I) : G i j (p i j) = B i (p i j) := by
    rcases mask i j (p i j) with he|he
    · exact he
    exfalso
    apply hp
    apply sum_eq_zero
    intro q _
    have z : (col (freeze s G p) q j).det = 0 := by
      apply det_eq_zero_of_column_eq_zero i
      intro x
      by_cases hx : q i j = p i j <;> simp [col, freeze, hi, lock, hx, he]
    rw [prod_eq_zero (mem_univ j) z, mul_zero]
  refine ⟨p, ?_⟩
  have eq : freeze s G p = fun i j => if i ∈ s then lock (B i) (p i j) else 1 := by
    funext i j
    by_cases hi : i ∈ s
    · ext r x
      by_cases hr : r = p i j <;> simp [freeze, lock, hi, hr, e i hi j]
    · simp [freeze, hi, rest i hi j]
  rw [eq] at hp
  exact hp

/-- One arbitrary new basis, revealed after the existing placements. -/
theorem ready.step {s : Finset I} {B : I → Matrix I I K} {p : Board I}
    (h : ready s B p) (l : I) (hl : l ∉ s) (A : Matrix I I K) (ha : A.det ≠ 0) :
    ∃ r : Perm I, ready (insert l s) (Function.update B l A) (Function.update p l r) := by
  let G : Cells I K := fun i j => if i ∈ s then lock (B i) (p i j) else 1
  let U : I → Matrix I I K := fun i => if i = l then A else 1
  have hu : ∏ i, (U i).det ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    by_cases e : i = l <;> simp [U, e, ha]
  have nz : placed (fun i j => U i * G i j) ≠ 0 := by
    rw [transfer]
    exact mul_ne_zero hu h
  obtain ⟨q,hq⟩ := can_freeze {l} _ nz
  refine ⟨q l, ?_⟩
  have eq : freeze {l} (fun i j => U i * G i j) q = fun i j =>
      if i ∈ insert l s then lock (Function.update B l A i) (Function.update p l (q l) i j)
      else 1 := by
    funext i j
    by_cases e : i = l
    · subst i
      simp [freeze,U,G,hl]
    · simp [freeze,U,G,e]
  rw [eq] at hq
  exact hq

theorem ready.finish {B : I → Matrix I I K} {p : Board I} (h : ready univ B p) :
    ∀ j, (col (fun i _ => B i) p j).det ≠ 0 := by
  have reset_id (t : Board I) : reset univ t = t := by ext; simp [reset]
  have e : placed (freeze univ (fun i _ => B i) (reset univ p)) ≠ 0 := by
    rw [reset_id]
    unfold freeze
    simpa only [ready, mem_univ, ite_true] using h
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero e
  rw [cols, reset_id, reset_id] at hq
  by_cases he : p = q
  · subst q
    rw [ite_eq_left rfl] at hq
    exact fun j => prod_ne_zero_iff.mp (right_ne_zero_of_mul hq) j (mem_univ j)
  · simp [he] at hq

end ThreeMarks
#print axioms ThreeMarks.can_freeze
#print axioms ThreeMarks.ready.step
#print axioms ThreeMarks.ready.finish
