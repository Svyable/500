module
public import QuenchCerts.GraphonDef
public import QuenchCerts.Witness89c
public import Mathlib.Tactic.Ring

@[expose] public section
namespace QuenchCerts
open Finset
set_option maxHeartbeats 1600000

private lemma contraction (a x y : ℚ) (ha : 0 ≤ a ∧ a ≤ 1) (h : |x| ≤ y) :
    |a*x| ≤ y := by
  rw [abs_mul, abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans h

private lemma unitProd {α : Type} (s : Finset α) (f : α → ℚ)
    (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ s.prod f ∧ s.prod f ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons]
    exact ⟨mul_nonneg (h a).1 ih.1, (mul_le_of_le_one_left ih.1 (h a).2).trans ih.2⟩

private lemma mirrorProd {α : Type} (s : Finset α) (f g b : α → ℚ) (r : ℚ)
    (hr : 0 ≤ r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (hm : ∀ i, f i + g i = 2*b i) (hd : ∀ i, |f i - b i| ≤ r) :
    |s.prod f - s.prod g| ≤ 2*s.card*r ∧
    |s.prod f + s.prod g - 2*s.prod b| ≤ (s.card:ℚ)*(s.card-1:ℚ)*r^2 := by
  induction s using Finset.cons_induction with
  | empty => norm_num
  | cons a s ha ih =>
    rw [prod_cons,prod_cons,prod_cons,card_cons]
    push_cast
    constructor
    · have h : |f a - g a| ≤ 2*r := by
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp (hd a)).1,(abs_le.mp (hd a)).2,hm a]
      rw [show f a*s.prod f - g a*s.prod g =
        f a*(s.prod f-s.prod g) + s.prod g*(f a-g a) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [contraction _ _ _ (hf a) ih.1, contraction _ _ _ (unitProd s g hg) h]
    · have h : |(f a-b a)*(s.prod f-s.prod g)| ≤ r*(2*s.card*r) := by
        rw [abs_mul]
        exact mul_le_mul (hd a) ih.1 (abs_nonneg _) hr
      rw [show f a*s.prod f + g a*s.prod g - 2*(b a*s.prod b) =
          b a*(s.prod f+s.prod g-2*s.prod b) + (f a-b a)*(s.prod f-s.prod g) by
            linarith only [congrArg (fun t => t * s.prod g) (hm a)]]
      refine (abs_add_le _ _).trans ?_
      linarith only [contraction _ _ _ (hb a) ih.2,h]

abbrev Kernel (M : ℕ) := Fin M → Fin M → ℚ

private def term {M : ℕ} (W : Kernel M) (u : Fin 6 → Fin M) :=
  ((edgeFinset 6).prod fun e => W (u e.1) (u e.2)) +
  ((edgeFinset 6).prod fun e => 1 - W (u e.1) (u e.2))

/-- An edgewise midpoint realized by a relabelling has quadratic cost. -/
theorem mirrorDensity {M : ℕ} (hM : 0 < M) (W B : Kernel M) (p : Equiv.Perm (Fin M))
    (r : ℚ) (hr : 0 ≤ r) (hW : ∀ i j, 0 ≤ W i j ∧ W i j ≤ 1)
    (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1)
    (hm : ∀ i j, W i j + W (p i) (p j) = 2*B i j)
    (hd : ∀ i j, |W i j - B i j| ≤ r) :
    graphonK6Density W ≤ graphonK6Density B + 210*r^2 := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin 6)) p
  have point (u : Fin 6 → Fin M) : term W u + term W (e u) ≤ 2*term B u + 420*r^2 := by
    let a (A : Kernel M) (v : Fin 6 → Fin M) (i : Fin 6 × Fin 6) := A (v i.1) (v i.2)
    have red := (mirrorProd (edgeFinset 6) (a W u) (a W (e u)) (a B u) r hr
      (fun _ => hW _ _) (fun _ => hW _ _) (fun _ => hB _ _)
      (fun _ => hm _ _) (fun _ => hd _ _)).2
    have flip (x : ℚ) (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ 1-x ∧ 1-x ≤ 1 := by constructor <;> linarith
    have blue := (mirrorProd (edgeFinset 6) (fun i => 1-a W u i)
      (fun i => 1-a W (e u) i) (fun i => 1-a B u i) r hr
      (fun _ => flip _ (hW _ _)) (fun _ => flip _ (hW _ _)) (fun _ => flip _ (hB _ _))
      (fun i => by have h : a W u i + a W (e u) i = 2*a B u i := hm _ _; linarith)
      (fun i => by rw [show 1-a W u i - (1-a B u i) = -(a W u i-a B u i) by ring,abs_neg]; exact hd _ _)).2
    rw [show (edgeFinset 6).card = 15 by decide] at red blue
    norm_num only [Nat.cast_ofNat] at red blue
    unfold term
    unfold a at red blue
    linarith only [(abs_le.mp red).2,(abs_le.mp blue).2]
  have t := sum_le_sum (s := univ) fun u _ => point u
  rw [sum_add_distrib,sum_add_distrib, e.sum_comp (term W), ← mul_sum, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,nsmul_eq_mul] at t
  push_cast at t
  change (∑ u, term W u)/(M:ℚ)^6 ≤ (∑ u, term B u)/(M:ℚ)^6 + 210*r^2
  have h : 0 < (M:ℚ)^6 := by positivity
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ h]
  linarith only [t]

#print axioms mirrorDensity
end QuenchCerts
