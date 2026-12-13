module

public import Rotation

@[expose] public section

/-! Small-rate examples.  We work directly with finite additive groups,
so there are no assumptions about dimensions or ranks of random matrices. -/
set_option autoImplicit false
namespace Contact399.Linear
open Finset
open ProofAtlas500.Trifference (supp)
open scoped Classical
variable {n : ℕ} {B : Finset (W n)} {x y : W n}

structure Space (B : Finset (W n)) : Prop where
  zero : 0 ∈ B
  sub : ∀ ⦃x y⦄, x ∈ B → y ∈ B → x - y ∈ B

theorem Space.neg (s : Space B) (m : x ∈ B) : -x ∈ B := by simpa using s.sub s.zero m
theorem Space.add (s : Space B) (mx : x ∈ B) (my : y ∈ B) : x+y ∈ B := by
  simpa using s.sub mx (s.neg my)

def zeros (x : W n) := (agreements x 0).card
theorem zeros_sub (x y : W n) : zeros (x-y) = (agreements x y).card := by
  simp [zeros,agreements,sub_eq_zero]

def Band (P : ℕ → Prop) (B : Finset (W n)) :=
  ∀ x ∈ B, x ≠ 0 → P (zeros x)

def Wide (n k : ℕ) : Prop := 3*n < 10*k ∧ 100*k < 52*n
def Narrow (n k : ℕ) : Prop := 32*n < 100*k ∧ 300*k < 104*n

theorem spaced (s : Space B) (w : Band (Wide n) B) (mx : x ∈ B) (my : y ∈ B) (ne : x ≠ y) :
    48*n < 100*(supp x y).card ∧ 10*(supp x y).card < 7*n := by
  have t := w _ (s.sub mx my) (sub_ne_zero.mpr ne)
  rw [zeros_sub] at t
  have := complementary x y
  unfold Wide at t
  omega

theorem far (s : Space B) (w : Band (Wide n) B) : ProofAtlas500.Trifference.far n B := by
  intro x mx y my ne
  have := spaced s w mx my ne
  omega

/-- The union of the three supports in the absence of a rainbow in a linear code. -/
theorem tri (s : Space B) (w : Band (Wide n) B) : Trifferent B := by
  intro x mx y my z mz xy xz yz
  by_contra! bad
  have a := (spaced s w mx my xy).1
  have b := (spaced s w mx mz xz).1
  have c := (spaced s w my mz yz).1
  have cap : 10*(supp x (y+z-x)).card ≤ 7*n := by
    by_cases ne : x = y+z-x
    · rw [← ne]; simp [supp]
    exact (spaced s w mx (s.sub (s.add my mz) mx) ne).2.le
  have e : (supp x y).card + (supp x z).card + (supp y z).card =
      2 * (supp x (y+z-x)).card := by
    simp only [supp,card_filter,← sum_add_distrib,mul_sum,Pi.sub_apply,Pi.add_apply]
    apply sum_congr rfl
    intro i _
    have aux : ∀ a b c : Fin 3, ¬(a ≠ b ∧ a ≠ c ∧ b ≠ c) →
        (if a ≠ b then 1 else 0) + (if a ≠ c then 1 else 0) +
          (if b ≠ c then 1 else 0) = 2 * (if a ≠ b+c-a then 1 else 0) := by decide
    exact aux _ _ _ (bad i)
  omega

def scale (k : Fin 3) (v : W n) : W n := fun i => k * v i

theorem scale_zero (v : W n) : scale 0 v = 0 := by ext i; simp [scale]
theorem scale_one (v : W n) : scale 1 v = v := by ext i; simp [scale]
theorem scale_two (v : W n) : scale 2 v = -v := by
  funext i
  exact (show ∀ a : Fin 3, 2*a = -a by decide) (v i)

def grow (B : Finset (W n)) (v : W n) :=
  (B ×ˢ (univ : Finset (Fin 3))).image fun p => p.1 + scale p.2 v

theorem in_grow {v : W n} (m : x ∈ B) (a : Fin 3) : x + scale a v ∈ grow B v :=
  mem_image.mpr ⟨(x,a),mem_product.mpr ⟨m,mem_univ _⟩,rfl⟩

theorem old (B : Finset (W n)) (v : W n) : B ⊆ grow B v := by
  intro x mx
  simpa only [scale_zero,add_zero] using in_grow (v := v) mx 0

theorem new (s : Space B) (v : W n) : v ∈ grow B v := by
  simpa only [scale_one,zero_add] using in_grow (v := v) s.zero 1

theorem space_grow (s : Space B) (v : W n) : Space (grow B v) := by
  refine ⟨old _ _ s.zero,?_⟩
  intro x y mx my
  obtain ⟨⟨a,k⟩,ma,rfl⟩ := mem_image.mp mx
  obtain ⟨⟨b,l⟩,mb,rfl⟩ := mem_image.mp my
  have eq : (a + scale k v) - (b + scale l v) = (a-b) + scale (k-l) v := by
    funext i
    exact (show ∀ a b k l t : Fin 3, a+k*t-(b+l*t)=a-b+(k-l)*t by decide) _ _ _ _ _
  rw [show (a,k).1 + scale (a,k).2 v - ((b,l).1 + scale (b,l).2 v) =
    (a-b) + scale (k-l) v from eq]
  exact in_grow (s.sub (mem_product.mp ma).1 (mem_product.mp mb).1) _

theorem card_grow (s : Space B) {v : W n} (fresh : v ∉ B) :
    (grow B v).card = B.card * 3 := by
  unfold grow
  rw [card_image_iff.mpr,card_product,card_univ,Fintype.card_fin]
  rintro ⟨a,k⟩ ma ⟨b,l⟩ mb e
  change a + scale k v = b + scale l v at e
  by_cases h : k = l
  · subst k
    exact Prod.ext (add_right_cancel e) rfl
  have v1 : v = b-a ∨ v = a-b := by
    have aux : ∀ k l : Fin 3, k ≠ l →
        (∀ a b t : Fin 3, a+k*t=b+l*t → t=b-a) ∨
        (∀ a b t : Fin 3, a+k*t=b+l*t → t=a-b) := by decide
    rcases aux k l h with f|f
    · exact .inl (funext fun i => f (a i) (b i) (v i) (congrFun e i))
    · exact .inr (funext fun i => f (a i) (b i) (v i) (congrFun e i))
  have m := (mem_product.mp ma).1
  have p := (mem_product.mp mb).1
  exact (fresh (v1.elim (fun eq => eq.symm ▸ s.sub p m) (fun eq => eq.symm ▸ s.sub m p))).elim

theorem band_grow {P : ℕ → Prop} (s : Space B) (b : Band P B)
    {v : W n} (h : ∀ a ∈ B, P (zeros (a+v))) : Band P (grow B v) := by
  intro x mx ne
  obtain ⟨⟨a,k⟩,m,rfl⟩ := mem_image.mp mx
  have ma := (mem_product.mp m).1
  change a + scale k v ≠ 0 at ne
  change P (zeros (a + scale k v))
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · simp only [scale_zero,add_zero] at ne ⊢; exact b _ ma ne
  · rw [scale_one]; exact h a ma
  · rw [scale_two]
    have e : zeros (a + -v) = zeros (-a + v) := by
      have aux : ∀ a b : Fin 3, (a + -b = 0) ↔ (-a + b = 0) := by decide
      simp only [zeros,agreements,Pi.add_apply,Pi.neg_apply,Pi.zero_apply,aux]
    rw [e]
    exact h _ (s.neg ma)

end Contact399.Linear
