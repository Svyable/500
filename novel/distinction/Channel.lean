import Return
set_option autoImplicit false
namespace Distinction.Channel
open Distinction.Return

-- A finite set of candidate starts contains matching record prefixes
-- of every length. A single pair then agrees for its whole future.
theorem fixed_pair {E : Type} (e : Nat → E) (r : Nat)
    (collision : ∀ L, ∃ i j, i < j ∧ j ≤ r ∧ ∀ t, t < L → e (i+t) = e (j+t)) :
    ∃ i j, i < j ∧ j ≤ r ∧ ∀ t, e (i+t) = e (j+t) := by
  apply Classical.byContradiction
  intro no
  have bound (l : List (Nat × Nat)) :
      ∃ L, ∀ p ∈ l, p.1 < p.2 → p.2 ≤ r →
        ∃ t, t < L ∧ e (p.1+t) ≠ e (p.2+t) := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons p ps ih =>
      obtain ⟨L,hl⟩ := ih
      by_cases h : p.1 < p.2 ∧ p.2 ≤ r
      · have ex : ∃ t, e (p.1+t) ≠ e (p.2+t) := by
          apply Classical.byContradiction
          intro bad
          exact no ⟨p.1,p.2,h.1,h.2,fun t => Classical.byContradiction (fun ne => bad ⟨t,ne⟩)⟩
        obtain ⟨t,ne⟩ := ex
        refine ⟨L+t+1,?_⟩
        intro q mem a b
        rcases List.mem_cons.mp mem with eq|m
        · subst q; exact ⟨t,by omega,ne⟩
        · obtain ⟨s,lt,u⟩ := hl q m a b
          exact ⟨s,by omega,u⟩
      · refine ⟨L,?_⟩
        intro q mem a b
        rcases List.mem_cons.mp mem with eq|m
        · subst q; exact False.elim (h ⟨a,b⟩)
        · exact hl q m a b
  let l := List.range (r+1)
  obtain ⟨L,h⟩ := bound (l.flatMap (fun i => l.map (fun j => (i,j))))
  obtain ⟨i,j,lt,u,same⟩ := collision L
  have hi : i ∈ l := List.mem_range.mpr (by omega)
  have hj : j ∈ l := List.mem_range.mpr (by omega)
  obtain ⟨t,b,ne⟩ := h (i,j) (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩) lt u
  exact ne (same _ b)

-- Pure-output channels with equal environment rays preserve distances
-- between the corresponding inputs. The recurrence argument only needs
-- this conditional isometry, not an isometry on the whole state space.
theorem no_pure_arrow {E : Type} {d : Nat} (x : Nat → Fin d → Rat)
    (e : Nat → E) (r : Nat)
    (collision : ∀ L, ∃ i j, i < j ∧ j ≤ r ∧ ∀ t, t < L → e (i+t) = e (j+t))
    (bounded : ∀ i a, -1 ≤ x i a ∧ x i a ≤ 1)
    (conditional : ∀ i j, e i = e j → gap (x (i+1)) (x (j+1)) = gap (x i) (x j))
    (s : Nat → Rat) (rise : ∀ i j, i < j → s i < s j)
    (cont : ∀ i δ, 0 < δ → ∃ ε, 0 < ε ∧ ∀ n, gap (x i) (x n) < ε → s n < s i + δ) :
    False := by
  obtain ⟨i,j,lt,_,same⟩ := fixed_pair e r collision
  let p := j-i
  have periodic (a t : Nat) : e (i+a*p+t) = e (i+t) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul,show i+(a*p+p)+t = j+(a*p+t) by unfold p; omega,← same,
        ← Nat.add_assoc]
      exact ih
  have block (a b t : Nat) :
      gap (x (i+a*p+t)) (x (i+b*p+t)) = gap (x (i+a*p)) (x (i+b*p)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Nat.add_succ,Nat.add_succ,conditional _ _ ((periodic a t).trans (periodic b t).symm),ih]
  let u := fun n => i+n*p
  have inc (a b : Nat) (h : a < b) : u a < u b :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by unfold p;omega)) _
  have eq := no_arrow (fun a => x (u a)) (fun a => bounded _)
    (by intro a b; simp only [u,Nat.succ_mul,← Nat.add_assoc]; apply block)
    (fun a => s (u a)) (by
      intro a b le
      by_cases h : a = b
      · subst b; exact Rat.le_refl
      · exact Rat.le_of_lt (rise _ _ (inc a b (by omega))))
    (by
      intro δ pos
      obtain ⟨ε,he,w⟩ := cont (u 0) δ pos
      exact ⟨ε,he,fun n => w _⟩) 1
  exact Rat.ne_of_gt (rise _ _ (inc 0 1 (by decide))) eq

-- A finite deterministic component cover gives a monochromatic arithmetic tail.
theorem component_tail {A B : Type} (l : List A) (f : A → A)
    (a : A) (cover : ∀ n, orbit f a n ∈ l) (color : A → B) :
    ∃ i p, 0 < p ∧ ∀ n : Nat, color (orbit f a (i+n*p)) = color (orbit f a i) := by
  obtain ⟨i,j,lt,e⟩ := repeats _ _ cover
  refine ⟨i,j-i,by omega,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, show i+(n*(j-i)+(j-i)) = j+n*(j-i) by omega,
      ← locks f a i j e]
    exact ih
end Distinction.Channel
