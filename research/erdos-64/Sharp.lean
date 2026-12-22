import Hex

namespace Hex
variable {V : Type} {E : V → V → Prop}

def Sized (E : V → V → Prop) (k : Nat) : Prop :=
  ∃ (x : V) (xs ys : List V), (x::xs).length = k ∧
    (x::xs).Nodup ∧ ys.Nodup ∧ links E x (x::xs) ys

/-- A walk checker. Lists U and W hold already visited vertices on each side. -/
def search [DecidableEq V] (f g : V → List V) (start : V) :
    Nat → V → List V → List V → Bool
  | 0, x, _, W => (f x).any fun y => !(W.contains y) && (g y).contains start
  | k+1, x, U, W => (f x).any fun y => !(W.contains y) &&
      (g y).any fun z => !((x::U).contains z) && search f g start k z (x::U) (y::W)

theorem complete [DecidableEq V] {f g : V → List V}
    (hf : ∀ i j, E i j → j ∈ f i) (hg : ∀ i j, E i j → i ∈ g j)
    (start x : V) (xs ys U W : List V)
    (h : links E start (x::xs) ys)
    (u : (x::xs).Nodup) (w : ys.Nodup)
    (du : ∀ i ∈ x::xs, i ∉ U) (dw : ∀ i ∈ ys, i ∉ W) :
    search f g start xs.length x U W = true := by
  induction xs generalizing x ys U W with
  | nil =>
    match ys with
    | [] => simp [links] at h
    | [y] =>
      simp only [links] at h
      rw [List.length_nil, search, List.any_eq_true]
      exact ⟨y, hf _ _ h.1, by simp [dw y (by simp), hg _ _ h.2]⟩
    | _ :: _ :: _ => simp [links] at h
  | cons z zs ih =>
    cases ys with
    | nil => simp [links] at h
    | cons y ys =>
      rw [links] at h
      rw [List.length_cons, search, List.any_eq_true]
      refine ⟨y, hf _ _ h.1, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨by simp [dw y (by simp)], ?_⟩
      rw [List.any_eq_true]
      obtain ⟨nu,hu⟩ := List.nodup_cons.mp u
      obtain ⟨nw,hw⟩ := List.nodup_cons.mp w
      have d₁ : ∀ i ∈ z::zs, i ∉ x::U := by
        intro i hi
        have := du i (List.mem_cons_of_mem _ hi)
        simp only [List.mem_cons]; grind
      have d₂ : ∀ i ∈ ys, i ∉ y::W := by
        intro i hi
        have := dw i (List.mem_cons_of_mem _ hi)
        simp only [List.mem_cons]; grind
      exact ⟨z, hg _ _ h.2.1, by rw [Bool.and_eq_true]; exact ⟨by simp [d₁ z (by simp)],
        ih _ _ _ _ h.2.2 hu hw d₁ d₂⟩⟩

theorem reject [DecidableEq V] {f g : V → List V}
    (hf : ∀ i j, E i j → j ∈ f i) (hg : ∀ i j, E i j → i ∈ g j)
    {k : Nat} (h : ∀ x, search f g x k x [] [] = false) : ¬ Sized E (k+1) := by
  rintro ⟨x,xs,ys,hl,hu,hw,he⟩
  have e := complete hf hg x x xs ys [] [] he hu hw (by simp) (by simp)
  rw [show xs.length = k by simpa using hl, h] at e
  contradiction

abbrev P := Fin 19
def shift (x : P) := x + 1
def jump (x : P) := x + 8
def out (x : P) := [x, shift x, jump x]
def back (x : P) := [x, x - 1, x - 8]
abbrev R := Edge shift jump

theorem forward (i j : P) (h : R i j) : j ∈ out i := by
  simp only [out,List.mem_cons,List.not_mem_nil]
  unfold R Edge at h
  grind only

theorem backward (i j : P) (h : R i j) : i ∈ back j := by
  unfold R Edge shift jump at h
  simp only [back,List.mem_cons,List.not_mem_nil]
  have h1 : ∀ i : P, i = i + 1 - 1 := by decide +kernel
  have h8 : ∀ i : P, i = i + 8 - 8 := by decide +kernel
  grind

set_option maxHeartbeats 4000000
theorem noEight : ¬ Sized R 4 := reject (k := 3) forward backward (by decide +kernel)
theorem noFour : ¬ Sized R 2 := reject (k := 1) forward backward (by decide +kernel)

theorem sharp : Separate shift jump ∧ (∀ x, Good shift jump x) ∧
    Sized R 8 ∧ ¬ Sized R 2 ∧ ¬ Sized R 4 := by
  have sa : Separate shift jump := by
    constructor
    · unfold Function.Injective; decide +kernel
    · unfold Function.Injective; decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  have g : ∀ x, Good shift jump x := by unfold Good; decide +kernel
  refine ⟨sa,g,?_,noFour,noEight⟩
  have c : Cycle R := patch sa (fun _ _ h => h) 0 (shift 0) rfl (g _) (g _) (g _) (g _)
  obtain ⟨x,xs,ys,h,hu,hw,he⟩ := c
  rcases h with e | e | e
  · exact False.elim (noFour ⟨x,xs,ys,e,hu,hw,he⟩)
  · exact False.elim (noEight ⟨x,xs,ys,e,hu,hw,he⟩)
  · exact ⟨x,xs,ys,e,hu,hw,he⟩

#print axioms sharp
end Hex
