module
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Factorial.Basic

/-! Finite vertical-pair iteration after Katz and Tao. The Cauchy count is
adapted from Svyable/500 #213 and #326. -/
@[expose] public section
namespace Vertical
open Finset
/-- Fiber-pair Cauchy step: `|G|^2 ≤ |f(G)| * #{(x,y) ∈ G² : f x = f y}`. -/
theorem card_sq_le_image_mul_fiberPairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (f : α → β) :
    G.card ^ 2 ≤ (G.image f).card *
      ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card := by
  classical
  set c : β → ℕ := fun v => (G.filter (fun x => f x = v)).card with hc
  have hsum : ∑ v ∈ G.image f, c v = G.card := by
    simpa [hc] using (Finset.card_eq_sum_card_image f G).symm
  have hV : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).card
      = ∑ v ∈ G.image f, c v ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (s :=
      (G ×ˢ G).filter (fun p => f p.1 = f p.2)) (t := G.image f)
      (f := fun p => f p.1) ?_]
    · apply Finset.sum_congr rfl
      intro v hv
      have hfib : ((G ×ˢ G).filter (fun p => f p.1 = f p.2)).filter
            (fun p => f p.1 = v)
          = (G.filter (fun x => f x = v)) ×ˢ (G.filter (fun x => f x = v)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hxv⟩
          exact ⟨⟨hx, hxv⟩, ⟨hy, by rw [← hxy, hxv]⟩⟩
        · rintro ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩⟩
          exact ⟨⟨⟨hx, hy⟩, by rw [hxv, hyv]⟩, hxv⟩
      rw [hfib, Finset.card_product]
      show c v * c v = c v ^ 2
      ring
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f hp.1.1)
  have hCauchy : (∑ v ∈ G.image f, (c v : ℤ)) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, (c v : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hNat : (∑ v ∈ G.image f, c v) ^ 2
      ≤ (G.image f).card * ∑ v ∈ G.image f, c v ^ 2 := by
    apply Int.ofNat_le.mp
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul]
    exact hCauchy
  rw [hsum, ← hV] at hNat
  exact hNat

def atPos {α : Type} (a b : α → ℤ) (i : ℤ) (x : α) := a x + i * b x

def SD (S : Finset ℤ) (p q : ℕ) : Prop :=
  ∀ {α : Type} [DecidableEq α] (G : Finset α) (a b : α → ℤ) (N : ℕ),
    Set.InjOn b G → (∀ i ∈ S, (G.image (atPos a b i)).card ≤ N) →
    G.card ^ p ≤ N ^ q

theorem base : SD {0,1} 1 2 := by
  intro α _ G a b N hb h
  let f := atPos a b 0
  let g := atPos a b 1
  have hi : Set.InjOn (fun x => (f x, g x)) G := by
    intro x hx y hy e
    simp [f,g,atPos] at e
    exact hb hx hy (by omega)
  rw [pow_one, sq]
  refine (card_le_card_of_injOn (fun x => (f x, g x))
    (t := G.image f ×ˢ G.image g) ?_ hi).trans ?_
  · exact fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  · rw [card_product]
    exact Nat.mul_le_mul (h 0 (by simp)) (h 1 (by simp))

private theorem amplify {A B C : ℕ} (h : ∀ t : ℕ, A^t ≤ C * B^t) : A ≤ B := by
  by_contra! bad
  have hb : 0 < B := by
    have := h 1
    simp only [pow_one] at this
    by_contra! z
    rw [show B = 0 by omega, mul_zero] at this
    omega
  have grow (t : ℕ) : (t+B)*B^t ≤ B*A^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        _ ≤ (t+B)*B^t*(B+1) := by rw [pow_succ]; nlinarith [Nat.zero_le (t * B^t)]
        _ ≤ B*A^t*A := Nat.mul_le_mul ih bad
        _ = _ := by ring
  let t := B*C+1
  have l := (grow t).trans (Nat.mul_le_mul_left B (h t))
  rw [← mul_assoc B C] at l
  have := Nat.le_of_mul_le_mul_right l (pow_pos hb t)
  unfold t at this
  omega

/-- Tensor two families by separating their finite sets of steps in base M. -/
private theorem product {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : Finset α) (H : Finset β) (a b : α → ℤ) (c d : β → ℤ)
    (hb : Set.InjOn b G) (hd : Set.InjOn d H) :
    ∃ e f : α × β → ℤ, Set.InjOn f ↑(G ×ˢ H) ∧ ∀ i : ℤ,
      ((G ×ˢ H).image (atPos e f i)).card ≤
        (G.image (atPos a b i)).card * (H.image (atPos c d i)).card := by
  let D := fun z : α × α => (b z.1 - b z.2).natAbs
  let M := (G ×ˢ G).sup D + 1
  refine ⟨fun z => a z.1 + M * c z.2, fun z => b z.1 + M * d z.2, ?_, ?_⟩
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu eq
    obtain ⟨ax,ay⟩ := mem_product.mp hx
    obtain ⟨au,av⟩ := mem_product.mp hu
    change b x + M * d y = b u + M * d v at eq
    have lt : (b x - b u).natAbs < M :=
      Nat.lt_succ_of_le (le_sup (f := D) (show (x,u) ∈ G ×ˢ G from mem_product.mpr ⟨ax,au⟩))
    have dv : d y = d v := by
      by_contra h
      have hp := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
      rw [show b x - b u = (M : ℤ) * (d v - d y) by linarith,
        Int.natAbs_mul, Int.natAbs_natCast] at lt
      exact (Nat.not_le.mpr lt) (Nat.le_mul_of_pos_right _ hp)
    rw [dv] at eq
    exact Prod.ext (hb ax au (add_right_cancel eq)) (hd ay av dv)
  · intro i
    let P := G.image (atPos a b i) ×ˢ H.image (atPos c d i)
    refine (card_le_card (t := P.image (fun z => z.1 + (M : ℤ) * z.2)) ?_).trans
      (card_image_le.trans (card_product _ _).le)
    intro w hw
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_image.mpr ⟨(atPos a b i x, atPos c d i y),
      mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩, ?_⟩
    simp only [atPos]
    ring

theorem remove_constant {S : Finset ℤ} {p q C : ℕ}
    (h : ∀ {α : Type} [DecidableEq α] (G : Finset α) (a b : α → ℤ) (N : ℕ),
      Set.InjOn b G → (∀ i ∈ S, (G.image (atPos a b i)).card ≤ N) →
      G.card ^ p ≤ C * N ^ q) : SD S p q := by
  intro α _ G a b N hb hn
  have tensor (t : ℕ) : ∃ (β : Type) (_ : DecidableEq β) (H : Finset β) (c d : β → ℤ),
      H.card = G.card ^ t ∧ Set.InjOn d H ∧
      ∀ i ∈ S, (H.image (atPos c d i)).card ≤ N ^ t := by
    induction t with
    | zero =>
      refine ⟨Unit, inferInstance, {()}, fun _ => 0, fun _ => 0, by simp,
        fun _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
      intro i _
      simp
    | succ t ih =>
      obtain ⟨β,inst,H,c,d,hc,hd,hH⟩ := ih
      obtain ⟨e,f,hf,hp⟩ := product H G c d a b hd hb
      refine ⟨β × α, inferInstance, H ×ˢ G,e,f, by rw [card_product,hc,pow_succ],hf,?_⟩
      intro i hi
      rw [pow_succ]
      exact (hp i).trans (Nat.mul_le_mul (hH i hi) (hn i hi))
  apply amplify (C := C)
  intro t
  obtain ⟨β,inst,H,c,d,hc,hd,hH⟩ := tensor t
  rw [← pow_mul, mul_comm p t, pow_mul, ← hc, ← pow_mul, mul_comm q t, pow_mul]
  exact h H c d _ hd hH
end Vertical
