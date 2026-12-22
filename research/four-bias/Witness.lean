import Influence

/-! A second maximum-weight quartic with a different influence profile.
The sole search data are the terms below. -/
namespace FourBias
open Finset
namespace Witness

abbrev Term := ℤ × List (Fin 9)

def terms : List Term := [
  (-1, []),
  (-1, [0,2]),
  (-1, [1,3]),
  (1, [0,1,2,3]),
  (-1, [1,4]),
  (-1, [2,4]),
  (-1, [3,4]),
  (1, [1,2,3,4]),
  (-1, [0,5]),
  (-1, [2,5]),
  (-1, [3,5]),
  (1, [0,2,3,5]),
  (-1, [4,5]),
  (1, [2,3,4,5]),
  (-1, [0,6]),
  (-1, [1,6]),
  (-1, [3,6]),
  (1, [0,1,3,6]),
  (2, [4,6]),
  (-1, [5,6]),
  (1, [0,3,5,6]),
  (1, [0,4,5,6]),
  (1, [2,4,5,6]),
  (-1, [0,7]),
  (-1, [1,7]),
  (-1, [2,7]),
  (1, [0,1,2,7]),
  (-1, [4,7]),
  (1, [1,2,4,7]),
  (2, [5,7]),
  (1, [1,4,5,7]),
  (1, [3,4,5,7]),
  (-1, [6,7]),
  (1, [0,1,6,7]),
  (1, [0,4,6,7]),
  (1, [2,4,6,7]),
  (1, [1,5,6,7]),
  (1, [3,5,6,7]),
  (-2, [4,5,6,7]),
  (-1, [4,8]),
  (1, [1,3,4,8]),
  (-1, [5,8]),
  (1, [0,2,5,8]),
  (1, [0,4,5,8]),
  (1, [1,4,5,8]),
  (-1, [6,8]),
  (1, [1,3,6,8]),
  (1, [1,5,6,8]),
  (1, [2,5,6,8]),
  (-1, [7,8]),
  (1, [0,2,7,8]),
  (1, [0,4,7,8]),
  (1, [3,4,7,8]),
  (1, [2,6,7,8]),
  (1, [3,6,7,8])]

def mon (b : Fin 9 → Bool) : List (Fin 9) → ℤ
  | [] => 1
  | i :: is => (if b i then -1 else 1) * mon b is

def eval (b : Fin 9 → Bool) (ts : List Term) : ℤ :=
  (ts.map fun t => t.1 * mon b t.2).sum

def model (x : Finset (Fin 9)) : Bool :=
  decide (eval (fun i => bit i x) terms = -8)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem range : ∀ b : Fin 9 → Bool, eval b terms = -8 ∨ eval b terms = 8 := by
  decide +kernel

theorem full : Full model := by unfold Full; decide +kernel

theorem sharp : swings model 0 = 128 := by unfold swings; decide +kernel

private theorem constPoly (d : ℕ) (c : ℝ) : Poly (ι := Fin 9) d (fun _ => c) := by
  refine ⟨fun s => if s = ∅ then c else 0,?_,?_⟩
  · intro s hs
    simp [show s ≠ ∅ by intro t; simp [t] at hs]
  · intro x
    simp

private theorem scale {d : ℕ} {a : Finset (Fin 9) → ℝ} (c : ℝ) (h : Poly d a) :
    Poly d (fun x => c * a x) := by
  obtain ⟨p,l,r⟩ := h
  exact ⟨fun s => c * p s,fun s u => by simp [l s u],fun x => by dsimp only; rw [r,mul_sum]⟩

private theorem monPoly (l : List (Fin 9)) :
    Poly l.length (fun x => (mon (fun i => bit i x) l : ℝ)) := by
  induction l with
  | nil => simpa [mon] using constPoly 0 1
  | cons i l ih =>
    have a : Poly 1 (fun x => if bit i x then (1:ℝ) else 0) := coordinate i
    have b := times ih (minus (constPoly 1 1) (scale 2 a))
    have q (x : Finset (Fin 9)) :
        (mon (fun j => bit j x) (i :: l) : ℝ) =
        (mon (fun j => bit j x) l : ℝ) * (1 - 2 * (if bit i x then 1 else 0)) := by
      cases u : bit i x <;> norm_num [mon,u]
    simp_rw [q]
    exact b

private theorem listPoly (ts : List Term) (h : ∀ t ∈ ts, t.2.length ≤ 4) :
    Poly 4 (fun x => (eval (fun i => bit i x) ts : ℝ)) := by
  induction ts with
  | nil => simpa [eval] using constPoly 4 0
  | cons t ts ih =>
    have u := h t (by simp)
    obtain ⟨p,l,r⟩ := monPoly t.2
    have a : Poly 4 (fun x => (mon (fun i => bit i x) t.2 : ℝ)) :=
      ⟨p,fun s e => l s (by omega),r⟩
    simpa [eval] using plus (scale t.1 a) (ih (fun v m => h v (by simp [m])))

theorem degree : Degree 4 model := by
  have a := scale (1/16) (minus (constPoly 4 8) (listPoly terms (by decide +kernel)))
  obtain ⟨p,l,r⟩ := a
  refine ⟨p,l,fun x => ?_⟩
  rw [← r]
  rcases range (fun i => bit i x) with u|u <;> norm_num [model,u]

theorem noMisses : defects model = 0 := by
  have a : ∀ i j : Fin 9, i ≠ j → model {i,j} = true := by decide +kernel
  have b : ∀ i : Fin 9, model (univ.erase i) = true := by decide +kernel
  have t (i j : Fin 9) : ¬ (i ≠ j ∧ model {i,j} = false) := by
    rintro ⟨l,r⟩
    rw [a i j l] at r
    contradiction
  simp [defects,t,b]

theorem maxWeight : mass model = 288 := by
  have a := (nine full degree (Fintype.card_fin 9)).2.1
  rw [noMisses] at a
  omega

end Witness

theorem sharpInfluence :
    (∀ (f : Finset (Fin 9) → Bool), Full f → Degree 4 f → ∀ i, 128 ≤ swings f i) ∧
    ∃ f : Finset (Fin 9) → Bool, Full f ∧ Degree 4 f ∧ mass f = 288 ∧ swings f 0 = 128 := by
  refine ⟨?_,Witness.model,Witness.full,Witness.degree,Witness.maxWeight,Witness.sharp⟩
  intro f h p i
  have m : 0 ≤ misses f i := add_nonneg (sum_nonneg fun _ _ => by split <;> decide)
    (by split <;> decide)
  have := influence h p (Fintype.card_fin 9) i
  omega

#print axioms sharpInfluence
end FourBias
