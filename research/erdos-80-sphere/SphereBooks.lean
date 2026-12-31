/-
Copyright 2026 Sven Hardy Benson.
Released under Apache License 2.0.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Equal-radius lattice books with an exact edge-dependent offset cap

The finite tripartite construction is from Daniel Seijo, EPAD submission
7uxb8r and palmentropyc/erdos-80 at 1f9c076, §3, with the Fox–Loh
(arXiv:1106.0290) lattice-book method as prior art.
This is an independent proof of the finite geometry, not a copy of donor
code. The strengthened cap depends on the fixed AB edge, and the
correspondence is exact rather than just an injection into a uniform ball.

A and B are distinct copies of one finite set of integer vectors.
C is the admissible sum set; vertices from different classes remain
distinct even when their coordinate vectors agree. We count pages by
their third vertex in the remaining class. No analytic concentration,
blow-up density, lattice-point asymptotics, or original #80/#600
resolution is claimed here.
-/

@[expose] public section
open Finset BigOperators

namespace Erdos80Sphere

abbrev Vec (ι : Type*) := ι → ℤ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dot (a b : Vec ι) : ℤ := ∑ i, a i * b i

def normSq (a : Vec ι) : ℤ := dot a a

def Sphere (A : Finset (Vec ι)) (S : ℤ) : Prop :=
  ∀ a ∈ A, normSq a = S

def admissible (w : ℤ) (a b : Vec ι) : Prop :=
  -w ≤ dot a b ∧ dot a b ≤ w

instance (w : ℤ) (a b : Vec ι) : Decidable (admissible w a b) :=
  inferInstanceAs (Decidable (-w ≤ dot a b ∧ dot a b ≤ w))

def sums (A : Finset (Vec ι)) (w : ℤ) : Finset (Vec ι) :=
  ((A.product A).filter fun p => admissible w p.1 p.2).image
    fun p => p.1 + p.2

def Triangle (A : Finset (Vec ι)) (w : ℤ) (a b c : Vec ι) : Prop :=
  a ∈ A ∧ b ∈ A ∧ admissible w a b ∧ c ∈ sums A w ∧
    c - a ∈ A ∧ c - b ∈ A

def pagesAB (A : Finset (Vec ι)) (w : ℤ) (a b : Vec ι) : Finset (Vec ι) :=
  (sums A w).filter fun c => c - a ∈ A ∧ c - b ∈ A

def pagesAC (A : Finset (Vec ι)) (w : ℤ) (a c : Vec ι) : Finset (Vec ι) :=
  A.filter fun b => admissible w a b ∧ c - b ∈ A

def pagesBC (A : Finset (Vec ι)) (w : ℤ) (b c : Vec ι) : Finset (Vec ι) :=
  A.filter fun a => admissible w a b ∧ c - a ∈ A

def offsets (A : Finset (Vec ι)) (a b : Vec ι) (R : ℤ) : Finset (Vec ι) :=
  (A.image fun u => u - a).filter fun e => b + e ∈ A ∧ normSq e ≤ R

theorem dot_comm (a b : Vec ι) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_add_right (a b e : Vec ι) :
    dot a (b + e) = dot a b + dot a e := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem norm_add (a b : Vec ι) :
    normSq (a + b) = normSq a + normSq b + 2 * dot a b := by
  calc
    normSq (a + b) = ∑ i, (a i * a i + b i * b i + 2 * (a i * b i)) := by
      unfold normSq dot
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply]
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, normSq, dot]

theorem norm_nonneg (e : Vec ι) : 0 ≤ normSq e := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (e i)

theorem norm_zero_iff (e : Vec ι) : normSq e = 0 ↔ e = 0 := by
  constructor
  · intro he
    funext i
    have hi : e i * e i ≤ normSq e :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (e j)) (mem_univ i)
    rw [he] at hi
    change e i = 0
    exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg (e i)))
  · intro he
    simp [he, normSq, dot]

theorem mem_sums_iff {A : Finset (Vec ι)} {w : ℤ} {c : Vec ι} :
    c ∈ sums A w ↔
      ∃ a ∈ A, ∃ b ∈ A, admissible w a b ∧ a + b = c := by
  constructor
  · intro hc
    obtain ⟨⟨a,b⟩, hp, hab⟩ := mem_image.mp hc
    have hf := mem_filter.mp hp
    have hm := mem_product.mp hf.1
    exact ⟨a, hm.1, b, hm.2, hf.2, hab⟩
  · rintro ⟨a,ha,b,hb,hab,rfl⟩
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩, rfl⟩

/-- All decompositions of an admissible sum into two points of the same
sphere have the same inner product. -/
theorem admissible_of_sum {A : Finset (Vec ι)} {w S : ℤ}
    (hS : Sphere A S) {a b : Vec ι} (ha : a ∈ A) (hb : b ∈ A)
    (hc : a + b ∈ sums A w) : admissible w a b := by
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_sums_iff.mp hc
  have hnorm := congrArg normSq heq
  rw [norm_add, norm_add, hS u hu, hS v hv, hS a ha, hS b hb] at hnorm
  have hd : dot a b = dot u v := by omega
  simpa [admissible, hd] using huv

theorem edgeAB_covered {A : Finset (Vec ι)} {w : ℤ} {a b : Vec ι}
    (ha : a ∈ A) (hb : b ∈ A) (hab : admissible w a b) :
    Triangle A w a b (a + b) := by
  refine ⟨ha,hb,hab,mem_sums_iff.mpr ⟨a,ha,b,hb,hab,rfl⟩,?_,?_⟩
  · simpa [add_comm a b] using hb
  · simpa using ha

theorem edgeAC_covered {A : Finset (Vec ι)} {S w : ℤ} {a c : Vec ι}
    (hS : Sphere A S) (ha : a ∈ A) (hc : c ∈ sums A w)
    (hd : c - a ∈ A) : Triangle A w a (c - a) c := by
  have hab : admissible w a (c - a) :=
    admissible_of_sum hS ha hd (by simpa [add_comm a (c-a)] using hc)
  exact ⟨ha,hd,hab,hc,hd,by simpa using ha⟩

theorem edgeBC_covered {A : Finset (Vec ι)} {S w : ℤ} {b c : Vec ι}
    (hS : Sphere A S) (hb : b ∈ A) (hc : c ∈ sums A w)
    (hd : c - b ∈ A) : Triangle A w (c - b) b c := by
  have hab : admissible w (c - b) b :=
    admissible_of_sum hS hd hb (by simpa using hc)
  exact ⟨hd,hb,hab,hc,by simpa using hb,hd⟩

/-- Both endpoints see the same negative half squared offset norm. -/
theorem offset_inner {A : Finset (Vec ι)} {S : ℤ}
    (hS : Sphere A S) {a b e : Vec ι}
    (ha : a ∈ A) (hb : b ∈ A) (hae : a + e ∈ A) (hbe : b + e ∈ A) :
    2 * dot a e = -normSq e ∧ 2 * dot b e = -normSq e := by
  have h₁ := norm_add a e
  have h₂ := norm_add b e
  rw [hS _ hae, hS _ ha] at h₁
  rw [hS _ hbe, hS _ hb] at h₂
  exact ⟨by omega,by omega⟩

theorem offset_perpendicular {A : Finset (Vec ι)} {S : ℤ}
    (hS : Sphere A S) {a b e : Vec ι}
    (ha : a ∈ A) (hb : b ∈ A) (hae : a + e ∈ A) (hbe : b + e ∈ A) :
    dot (a - b) e = 0 := by
  obtain ⟨h₁,h₂⟩ := offset_inner hS ha hb hae hbe
  have h : dot (a - b) e = dot a e - dot b e := by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  omega

/-- Fixed AB edge: the condition on the offset is both necessary and
sufficient. The lower window face gives normSq e = 0. -/
theorem triangle_offset_iff {A : Finset (Vec ι)} {S w : ℤ}
    (hS : Sphere A S) {a b e : Vec ι}
    (ha : a ∈ A) (hb : b ∈ A) (hab : admissible w a b) :
    Triangle A w a b (a + b + e) ↔
      a + e ∈ A ∧ b + e ∈ A ∧ normSq e ≤ 2 * (w + dot a b) := by
  have haeq : a + b + e - b = a + e := by
    abel
  have hbeq : a + b + e - a = b + e := by
    abel
  constructor
  · rintro ⟨_,_,_,hc,hba,haa⟩
    rw [haeq] at haa
    rw [hbeq] at hba
    have hnew : admissible w a (b + e) :=
      admissible_of_sum hS ha hba (by simpa [add_assoc] using hc)
    have hinner := (offset_inner hS ha hb haa hba).1
    rw [admissible, dot_add_right] at hnew
    exact ⟨haa,hba,by omega⟩
  · rintro ⟨haa,hba,hn⟩
    have hinner := (offset_inner hS ha hb haa hba).1
    have hn0 := norm_nonneg e
    have hnew : admissible w a (b + e) := by
      rw [admissible, dot_add_right]
      unfold admissible at hab
      omega
    have hc : a + b + e ∈ sums A w :=
      mem_sums_iff.mpr ⟨a,ha,b+e,hba,hnew,by abel⟩
    exact ⟨ha,hb,hab,hc,by rw [hbeq]; exact hba,by rw [haeq]; exact haa⟩

theorem mem_offsets_iff {A : Finset (Vec ι)} {a b e : Vec ι} {R : ℤ} :
    e ∈ offsets A a b R ↔ a + e ∈ A ∧ b + e ∈ A ∧ normSq e ≤ R := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    exact ⟨by simpa [add_comm a (u-a)] using hu,h₂⟩
  · rintro ⟨ha,hb,hn⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨a+e,ha,?_⟩,hb,hn⟩
    abel

/-- The entire finite book is an image of precisely the admissible
offsets, not a relaxation. -/
theorem pagesAB_eq_image_offsets {A : Finset (Vec ι)} {S w : ℤ}
    (hS : Sphere A S) {a b : Vec ι} (ha : a ∈ A) (hb : b ∈ A)
    (hab : admissible w a b) :
    pagesAB A w a b =
      (offsets A a b (2 * (w + dot a b))).image fun e => a + b + e := by
  ext c
  constructor
  · intro hc
    obtain ⟨hcC,hca,hcb⟩ := mem_filter.mp hc
    let e := c - a - b
    have he : a + b + e = c := by dsimp [e]; abel
    have ht : Triangle A w a b (a + b + e) := by
      rw [he]
      exact ⟨ha,hb,hab,hcC,hca,hcb⟩
    exact mem_image.mpr ⟨e,mem_offsets_iff.mpr
      ((triangle_offset_iff hS ha hb hab).mp ht),he⟩
  · intro hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    obtain ⟨_,_,_,hC,hca,hcb⟩ :=
      (triangle_offset_iff hS ha hb hab).mpr (mem_offsets_iff.mp he)
    exact mem_filter.mpr ⟨hC,hca,hcb⟩

theorem pagesAB_card {A : Finset (Vec ι)} {S w : ℤ}
    (hS : Sphere A S) {a b : Vec ι} (ha : a ∈ A) (hb : b ∈ A)
    (hab : admissible w a b) :
    (pagesAB A w a b).card = (offsets A a b (2 * (w + dot a b))).card := by
  rw [pagesAB_eq_image_offsets hS ha hb hab]
  exact Finset.card_image_of_injective _ fun _ _ h => add_left_cancel h

/-- At the lower face of the band there is exactly one page, with
third vertex the actual sum. -/
theorem lower_face_singleton {A : Finset (Vec ι)} {S w : ℤ}
    (hS : Sphere A S) {a b : Vec ι} (ha : a ∈ A) (hb : b ∈ A)
    (hab : admissible w a b) (hface : dot a b = -w) :
    pagesAB A w a b = {a + b} := by
  rw [pagesAB_eq_image_offsets hS ha hb hab, hface, add_neg_cancel, mul_zero]
  have hset : offsets A a b 0 = {0} := by
    ext e
    rw [mem_offsets_iff, mem_singleton]
    constructor
    · intro h
      exact (norm_zero_iff e).mp (le_antisymm h.2.2 (norm_nonneg e))
    · rintro rfl
      simpa [normSq,dot] using And.intro ha hb
  rw [hset, image_singleton, add_zero]

/-- Uniform 4w bound for the same offset on ANY triangle. -/
theorem triangle_offset_uniform {A : Finset (Vec ι)} {S w : ℤ}
    (hS : Sphere A S) {a b c : Vec ι} (ht : Triangle A w a b c) :
    normSq (c - a - b) ≤ 4 * w := by
  have ha := ht.1
  have hb := ht.2.1
  have hab := ht.2.2.1
  have he : a + b + (c - a - b) = c := by abel
  have h' : Triangle A w a b (a + b + (c-a-b)) := by
    rw [he]
    exact ht
  have hcap := ((triangle_offset_iff hS ha hb hab).mp h').2.2
  unfold admissible at hab
  omega

/-- A supplied finite ball covering every short vector gives a common
book bound for each of the three classes of edges. -/
theorem all_pages_card_le {A B : Finset (Vec ι)} {S w : ℤ}
    (hS : Sphere A S) (hball : ∀ e, normSq e ≤ 4 * w → e ∈ B) :
    (∀ a ∈ A, ∀ b ∈ A, admissible w a b → (pagesAB A w a b).card ≤ B.card) ∧
    (∀ a ∈ A, ∀ c ∈ sums A w, c-a ∈ A → (pagesAC A w a c).card ≤ B.card) ∧
    (∀ b ∈ A, ∀ c ∈ sums A w, c-b ∈ A → (pagesBC A w b c).card ≤ B.card) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb hab
    rw [pagesAB_card hS ha hb hab]
    apply card_le_card
    intro e he
    have h := (mem_offsets_iff.mp he).2.2
    unfold admissible at hab
    exact hball e (by omega)
  · intro a ha c hc hca
    have hinj : Function.Injective (fun b : Vec ι => c-a-b) := by
      intro x y h
      funext i
      have hi := congrFun h i
      simp only [Pi.sub_apply] at hi
      omega
    rw [← Finset.card_image_of_injective (pagesAC A w a c) hinj]
    apply card_le_card
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨hbA,hab,hcb⟩ := mem_filter.mp hb
    exact hball _ (triangle_offset_uniform hS ⟨ha,hbA,hab,hc,hca,hcb⟩)
  · intro b hb c hc hcb
    have hinj : Function.Injective (fun a : Vec ι => c-a-b) := by
      intro x y h
      funext i
      have hi := congrFun h i
      simp only [Pi.sub_apply] at hi
      omega
    rw [← Finset.card_image_of_injective (pagesBC A w b c) hinj]
    apply card_le_card
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨haA,hab,hca⟩ := mem_filter.mp ha
    exact hball _ (triangle_offset_uniform hS ⟨haA,hb,hab,hc,hca,hcb⟩)

def square : Finset (Vec (Fin 2)) :=
  {![-1,-1], ![-1,1], ![1,-1], ![1,1]}

/-- The uniform 4w relaxed offset set includes an inadmissible page.
This example has radius squared 2, w=1 and AB inner product zero. -/
theorem strict_local_cap :
    (offsets square ![-1,-1] ![-1,1] 2).card = 1 ∧
    (offsets square ![-1,-1] ![-1,1] 4).card = 2 ∧
    pagesAB square 1 ![-1,-1] ![-1,1] = {![-2,0]} := by
  decide +kernel

def axes : Finset (Vec (Fin 2)) :=
  {![1,0], ![-1,0], ![0,1], ![0,-1]}

/-- At the upper face the zero offset need not be unique. -/
theorem upper_face_four :
    (pagesAB axes 1 ![-1,0] ![-1,0]).card = 4 ∧
    normSq (![2,0] : Vec (Fin 2)) = 4 := by decide +kernel

/-- Adding every sum instead of only admissible sums creates an
extra false page at zero for an orthogonal AB pair and w=0. -/
theorem all_sums_control :
    (![0,0] : Vec (Fin 2)) ∈ (axes.product axes).image (fun p => p.1+p.2) ∧
    (![0,0] : Vec (Fin 2)) ∉ sums axes 0 ∧
    admissible 0 (![1,0] : Vec (Fin 2)) ![0,1] ∧
    (![0,0] : Vec (Fin 2)) - ![1,0] ∈ axes ∧
    (![0,0] : Vec (Fin 2)) - ![0,1] ∈ axes ∧
    normSq (![1,1] : Vec (Fin 2)) = 2 := by decide +kernel

def unequal : Finset (Vec (Fin 2)) := {![0,0], ![1,0], ![-1,0]}

/-- With unequal radii, an AC edge can have no AB-compatible page. -/
theorem unequal_radius_control :
    (![0,0] : Vec (Fin 2)) ∈ sums unequal 0 ∧
    (![1,0] : Vec (Fin 2)) ∈ unequal ∧
    (![0,0] : Vec (Fin 2)) - ![1,0] ∈ unequal ∧
    pagesAC unequal 0 ![1,0] ![0,0] = ∅ := by decide +kernel

end Erdos80Sphere
