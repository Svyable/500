module
public import Four
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section


/-! The finite alphabet of profiles is independent of both rectangle dimensions.
Zero forbids a color, one provides a single slot, two a repeatable slot. -/
namespace Trifference.ThreeBlock.Profile
open Finset
set_option maxHeartbeats 1000000
abbrev Hue := Fin 4
abbrev Mark := Hue → Fin 3
abbrev Tag := Mark × Mark × Hue
def left (e : Tag) := e.1
def right (e : Tag) := e.2.1
def hue (e : Tag) := e.2.2

def Legal (p q : Mark) (i : Hue) : Prop :=
  p i ≠ 0 ∧ q i ≠ 0 ∧
  (∀ j, p j ≠ 0 → q j ≠ 0 → j = i) ∧
  (p i = 2 → q i = 1 ∧ ∀ j, q j ≠ 0 → j = i) ∧
  (q i = 2 → p i = 1 ∧ ∀ j, p j ≠ 0 → j = i)

instance (p q : Mark) (i : Hue) : Decidable (Legal p q i) := by
  unfold Legal
  infer_instance

def load (x : Tag → ℕ) (side : Tag → Mark) (p : Mark) (i : Hue) :=
  ∑ e : Tag, if side e = p ∧ hue e = i then x e else 0

def need (x : Tag → ℕ) (side : Tag → Mark) (p : Mark) :=
  univ.sup fun i : Hue =>
    if p i = 2 then min 1 (load x side p i) else load x side p i

def Fits (m n : ℕ) (x : Tag → ℕ) : Prop :=
  (∀ e, x e ≠ 0 → Legal (left e) (right e) (hue e)) ∧
  (∑ p, need x left p) ≤ m ∧ (∑ p, need x right p) ≤ n

instance (m n : ℕ) (x : Tag → ℕ) : Decidable (Fits m n x) := by
  unfold Fits
  infer_instance

def score (m n : ℕ) (x : Tag → Fin (m*n+1)) : ℕ :=
  if Fits m n (fun e => (x e).val) then ∑ e, (x e).val else 0

def value (m n : ℕ) := univ.sup (score m n)

def answer (m n : ℕ) : ℕ :=
  if m = 0 ∨ n = 0 then 0
  else if m = 1 ∧ n = 1 then 4
  else if m = 1 ∨ n = 1 then m+n+1
  else max (m+n) (value m n)

def Code (m n k : ℕ) : Prop := ∃ (a : Fin k → Fin m) (b : Fin k → Fin n)
  (c : Fin k → Hue), Separates univ a b c ∧ Faithful univ a b c

variable {W : Type} [Fintype W]

def count (g : W → Tag) (e : Tag) := Fintype.card {w // g w = e}

theorem total (g : W → Tag) : ∑ e, count g e = Fintype.card W := by
  simpa only [Fintype.card_sigma, count] using Fintype.card_congr (Equiv.sigmaFiberEquiv g)

abbrev Slot (g : W → Tag) (side : Tag → Mark) (p : Mark) (i : Hue) :=
  {w : W // side (g w) = p ∧ hue (g w) = i}

theorem load_eq (g : W → Tag) (side : Tag → Mark) (p : Mark) (i : Hue) :
    load (count g) side p i = Fintype.card (Slot g side p i) := by
  unfold Slot
  rw [Fintype.card_subtype]
  have b : (∑ w : W, if side (g w) = p ∧ hue (g w) = i then (1 : ℕ) else 0) =
      (univ.filter (fun w => side (g w) = p ∧ hue (g w) = i)).card := by
    rw [← sum_filter]; simp
  rw [← b]
  unfold load
  rw [← sum_fiberwise univ g]
  apply sum_congr rfl
  intro e _
  rw [count, Fintype.card_subtype]
  have eq : (∑ w : W with g w = e, if side (g w) = p ∧ hue (g w) = i then 1 else 0) =
      ∑ w : W with g w = e, if side e = p ∧ hue e = i then (1 : ℕ) else 0 := by
    apply sum_congr rfl
    intro w hw
    rw [(mem_filter.mp hw).2]
  rw [eq]
  split <;> simp


/-- Assign physical symbols independently for each color. -/
theorem assign (g : W → Tag) (side : Tag → Mark) (m : ℕ)
    (budget : (∑ p, need (count g) side p) ≤ m) :
    ∃ a : W → Fin m, (∀ x y, a x = a y → side (g x) = side (g y)) ∧
      ∀ x y, a x = a y → hue (g x) = hue (g y) → x ≠ y → side (g x) (hue (g x)) = 2 := by
  classical
  let N := need (count g) side
  have pick (p : Mark) (i : Hue) :
      ∃ f : Slot g side p i → Fin (N p), p i ≠ 2 → Function.Injective f := by
    have h := le_sup (s := univ) (f := fun j : Hue =>
      if p j = 2 then min 1 (load (count g) side p j) else load (count g) side p j) (mem_univ i)
    change (if p i = 2 then min 1 (load (count g) side p i) else load (count g) side p i) ≤ N p at h
    rw [load_eq] at h
    split at h
    · rename_i e
      refine ⟨fun w => ⟨0,?_⟩, fun ne => (ne e).elim⟩
      have : 0 < Fintype.card (Slot g side p i) := Fintype.card_pos_iff.mpr ⟨w⟩
      omega
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Slot g side p i) ≤ Fintype.card (Fin (N p)) by simpa using h)
      exact ⟨f, fun _ => f.injective⟩
  choose f inj using pick
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Σ p, Fin (N p)) ≤ Fintype.card (Fin m) by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using budget)
  let label (x : W) : Σ p, Fin (N p) := ⟨side (g x),f _ _ (⟨x,rfl,rfl⟩ :
    Slot g side (side (g x)) (hue (g x)))⟩
  refine ⟨fun x => emb (label x), fun x y e => congrArg Sigma.fst (emb.injective e), ?_⟩
  intro x y h hi ne
  have eq := emb.injective h
  have aux (p q : Mark) (i j : Hue) (u : Slot g side p i) (v : Slot g side q j)
      (e : (⟨p,f p i u⟩ : Σ r, Fin (N r)) = ⟨q,f q j v⟩)
      (same : i = j) (diff : u.val ≠ v.val) : p i = 2 := by
    have pq : p = q := congrArg Sigma.fst e
    subst q j
    by_contra h'
    exact diff (congrArg Subtype.val (inj p i h' (eq_of_heq (Sigma.mk.inj e).2)))
  exact aux _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ eq hi ne

end Trifference.ThreeBlock.Profile
