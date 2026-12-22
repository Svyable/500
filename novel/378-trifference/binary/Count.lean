import Binary
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open Finset
namespace Trifference.Binary
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

abbrev Word (n q : ℕ) := Fin 2 × Fin n × Fin q

def Sep {k n q : ℕ} (f : Fin k → Word n q) :=
  ∀ i j l, Apart i j l → Apart (f i).1 (f j).1 (f l).1 ∨
    Apart (f i).2.1 (f j).2.1 (f l).2.1 ∨ Apart (f i).2.2 (f j).2.2 (f l).2.2

/-- Unordered, labelled subsets. The indexing is existential only. -/
def MaxCode (n q : ℕ) (s : Finset (Word n q)) : Prop :=
  ∃ f : Fin (n+q-2) → Word n q, Function.Injective f ∧ Sep f ∧ s = univ.image f

def total (n q : ℕ) := Fintype.card {s // MaxCode n q s}

private theorem countGraphs {n q k : ℕ} (sz : n+q-2 = k)
    {C X B : Type} [Fintype C] [Fintype B]
    (pos : C → Fin k → X) (inj : ∀ c, Function.Injective (pos c))
    (rigid : ∀ c d, (∀ x, (∃ i, pos c i = x) ↔ ∃ i, pos d i = x) → c = d)
    (pr : Word n q → X) (bit : Word n q → B) (join : X → B → Word n q)
    (pj : ∀ x y, pr (join x y) = x) (bj : ∀ x y, bit (join x y) = y)
    (back : ∀ w, join (pr w) (bit w) = w)
    (spec : ∀ f : Fin k → Word n q, (Function.Injective f ∧ Sep f) ↔
      (Function.Injective (fun i => pr (f i)) ∧
       ∃ c, ∀ x, (∃ i, pr (f i) = x) ↔ ∃ i, pos c i = x)) :
    total n q = Fintype.card C * Fintype.card B ^ k := by
  subst k
  let make (u : C × (Fin (n+q-2) → B)) (i : Fin (n+q-2)) := join (pos u.1 i) (u.2 i)
  have valid (u) : MaxCode n q (univ.image (make u)) := by
    have h := (spec (make u)).mpr (by
      simp only [make, pj]
      exact ⟨inj u.1,u.1,fun _ => Iff.rfl⟩)
    exact ⟨_,h.1,h.2,rfl⟩
  let enc (u) : {s // MaxCode n q s} := ⟨_,valid u⟩
  have one : Function.Injective enc := by
    rintro ⟨c,a⟩ ⟨d,b⟩ e
    have eq : univ.image (make (c,a)) = univ.image (make (d,b)) := congrArg Subtype.val e
    have same := congrArg (Finset.image pr) eq
    simp only [image_image, Function.comp_def, make, pj] at same
    have cd := rigid c d (by
      intro x
      have t := Finset.ext_iff.mp same x
      simpa only [mem_image, mem_univ, true_and] using t)
    subst d
    have ab : a = b := by
      funext i
      have h : make (c,a) i ∈ univ.image (make (c,b)) := eq ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨j,_,h⟩ := mem_image.mp h
      have ji := congrArg pr h
      simp only [make,pj] at ji
      have := inj c ji
      subst j
      simpa only [make,bj] using congrArg bit h.symm
    rw [ab]
  have onto : Function.Surjective enc := by
    rintro ⟨s,f,hf,sep,rfl⟩
    obtain ⟨_,c,h⟩ := (spec f).mp ⟨hf,sep⟩
    have ex (i) := (h (pos c i)).mpr ⟨i,rfl⟩
    choose g hg using ex
    let u := (c,fun i => bit (f (g i)))
    refine ⟨u, Subtype.ext ?_⟩
    change univ.image (make u) = univ.image f
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      refine mem_image.mpr ⟨g i,mem_univ _,?_⟩
      change f (g i) = join (pos c i) (bit (f (g i)))
      rw [← hg i, back]
    · have hi : Function.Injective (make u) := by
        intro i j h'
        apply inj c
        simpa only [make,u,pj] using congrArg pr h'
      rw [card_image_of_injective _ hi, card_image_of_injective _ hf]
  unfold total
  rw [← Fintype.card_congr (Equiv.ofBijective enc ⟨one,onto⟩)]
  simp [Fintype.card_fun]

end
end Trifference.Binary
