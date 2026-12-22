import Walsh
namespace FourBias
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Not all equal. -/
def gate (a b c : Bool) := !((a == b) && (b == c))

private def Poly (d : ℕ) (f : Finset ι → ℝ) : Prop :=
  ∃ p : Finset ι → ℝ, (∀ s, d < s.card → p s = 0) ∧
    ∀ x, f x = ∑ s ∈ x.powerset, p s

variable {a b : Finset ι → ℝ} {d e : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem plus (ha : Poly d a) (hb : Poly d b) :
    Poly d (fun x => a x + b x) := by
  obtain ⟨p,hp,u⟩ := ha
  obtain ⟨q,hq,v⟩ := hb
  exact ⟨fun s => p s + q s,fun s h => by simp [hp s h,hq s h],
    fun x => by simp only [sum_add_distrib,u,v]⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem minus (ha : Poly d a) (hb : Poly d b) :
    Poly d (fun x => a x - b x) := by
  obtain ⟨p,hp,u⟩ := ha
  obtain ⟨q,hq,v⟩ := hb
  exact ⟨fun s => p s - q s,fun s h => by simp [hp s h,hq s h],
    fun x => by simp only [sum_sub_distrib,u,v]⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem twice (ha : Poly d a) : Poly (d+d) a := by
  obtain ⟨p,hp,u⟩ := ha
  exact ⟨p,fun s h => hp s (by omega),u⟩

private theorem times (ha : Poly d a) (hb : Poly e b) :
    Poly (d+e) (fun x => a x * b x) := by
  obtain ⟨p,hp,u⟩ := ha
  obtain ⟨q,hq,v⟩ := hb
  refine ⟨fun s => ∑ i, ∑ j, if i ∪ j = s then p i * q j else 0,?_,?_⟩
  · intro s l
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    split
    · subst s
      have := card_union_le i j
      by_cases t : d < i.card
      · simp [hp i t]
      · simp [hq j (by omega)]
    · rfl
  intro x
  dsimp only
  rw [u,v,sum_mul_sum,sum_comm (s := x.powerset) (t := univ)]
  conv => rhs; arg 2; ext i; rw [sum_comm]
  simp only [sum_ite_eq,mem_powerset,union_subset_iff]
  rw [← show univ.filter (fun i => i ⊆ x) = x.powerset by ext; simp]
  simp only [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases t : i ⊆ x <;> simp [t]

def bit (i : ι) (x : Finset ι) := decide (i ∈ x)

omit [Fintype ι] in
theorem coordinate (i : ι) : Degree 1 (bit i) := by
  refine ⟨fun s => if s = {i} then 1 else 0,?_,?_⟩
  · intro s hs
    dsimp only
    split
    · subst s; simp at hs
    · rfl
  · intro x
    rw [sum_ite_eq']
    simp [bit]

theorem compose {f g h : Finset ι → Bool} (a' : Degree d f) (b' : Degree d g) (c' : Degree d h) :
    Degree (d+d) (fun x => gate (f x) (g x) (h x)) := by
  let v (u : Finset ι → Bool) (x : Finset ι) : ℝ := if u x then 1 else 0
  have F : Poly d (v f) := a'
  have G : Poly d (v g) := b'
  have H : Poly d (v h) := c'
  have p := minus (twice (plus (plus F G) H))
    (plus (plus (times F G) (times G H)) (times F H))
  obtain ⟨q,hq,r⟩ := p
  refine ⟨q,hq,fun x => ?_⟩
  rw [← r]
  unfold v
  dsimp only
  by_cases hf : f x = true <;> by_cases hg : g x = true <;> by_cases hh : h x = true <;>
    simp only [Bool.not_eq_true] at * <;> norm_num [gate,hf,hg,hh]

def triple (i j k : Fin 9) (x : Finset (Fin 9)) := gate (bit i x) (bit j x) (bit k x)
def example9 (x : Finset (Fin 9)) :=
  gate (triple 0 1 2 x) (triple 3 4 5 x) (triple 6 7 8 x)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem exampleFull : Full example9 := by unfold Full; decide +kernel

theorem exampleDegree : Degree 4 example9 :=
  compose (compose (coordinate 0) (coordinate 1) (coordinate 2))
    (compose (coordinate 3) (coordinate 4) (coordinate 5))
    (compose (coordinate 6) (coordinate 7) (coordinate 8))

theorem exampleDefects : defects example9 = 0 := by
  have a : ∀ i j : Fin 9, i ≠ j → example9 {i,j} = true := by decide +kernel
  have b : ∀ i : Fin 9, example9 (univ.erase i) = true := by decide +kernel
  have t (i j : Fin 9) : ¬ (i ≠ j ∧ example9 {i,j} = false) := by
    rintro ⟨l,r⟩
    rw [a i j l] at r
    contradiction
  simp [defects,t,b]

theorem sharpMass :
    (∀ f : Finset (Fin 9) → Bool, Full f → Degree 4 f → mass f ≤ 288) ∧
    ∃ f : Finset (Fin 9) → Bool, Full f ∧ Degree 4 f ∧ mass f = 288 := by
  constructor
  · intro f h p
    have r := (nine h p (Fintype.card_fin 9)).2.1
    have := defect_nonneg f
    omega
  · refine ⟨example9,exampleFull,exampleDegree,?_⟩
    have r := (nine exampleFull exampleDegree (Fintype.card_fin 9)).2.1
    rw [exampleDefects] at r
    omega

#print axioms sharpMass
end FourBias
