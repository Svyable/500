module
public import Wiring
public import Trifference
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! From the shuffle law to the exact first moment for the (4,3,1⁷) block. -/
namespace Trifference.Wiring
open Finset Equiv
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem multinomial {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (u : I → S) :
    (univ.filter fun v : I → S => hist v = hist u).card *
      (∏ s, (hist u s).factorial) = (Fintype.card I).factorial := by
  let f := fun (p : Perm I) i => u (p i)
  have cnt (v : I → S) :
      (univ.filter fun p : Perm I => f p = v).card =
        if hist v = hist u then ∏ s, (hist u s).factorial else 0 := by
    have e (p : Perm I) : f p = v ↔ ∀ i, u (p i) = v i := funext_iff
    simp only [e,shuffle]
    split
    · rename_i eq
      rw [eq]
    rfl
  have c := Finset.sum_fiberwise (univ : Finset (Perm I)) f (fun _ => (1 : ℕ))
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,cnt,← sum_filter,
    Fintype.card_perm] using c

abbrev Local := Fin 14 → Label
def shape (p : Label × Label) (a : Label) : ℕ :=
  if a = p.1 then 4 else if a = p.2 then 3 else 1
def family (p : Label × Label) : Finset Local := univ.filter fun v => hist v = shape p

def localWords : Finset Local := (univ : Finset Label).offDiag.biUnion family

private def seed (i : Fin 14) : Label :=
  if i.val < 4 then (0,0) else if i.val < 7 then (0,1)
  else (⟨(i.val-5)/3 % 3,by omega⟩,⟨(i.val-5)%3,by omega⟩)

private theorem seed_hist : hist seed = shape ((0,0),(0,1)) := by
  apply funext
  simp only [hist,Fintype.card_subtype]
  decide

private theorem perm_hist (e : Perm Label) (v : Local) (a : Label) :
    hist (e ∘ v) (e a) = hist v a := by
  simp only [hist,Fintype.card_subtype,Function.comp_apply,e.injective.eq_iff]

theorem family_size (p : Label × Label) (hp : p.1 ≠ p.2) :
    (family p).card = 605404800 := by
  let s := swap (0,0) p.1
  have s0 : s (0,0) = p.1 := swap_apply_left _ _
  have s1 : p.1 ≠ s (0,1) := by rw [← s0]; exact s.injective.ne (by decide)
  let e := s.trans (swap (s (0,1)) p.2)
  have e0 : e (0,0) = p.1 := by simp [e,s0,swap_apply_of_ne_of_ne s1 hp]
  have e1 : e (0,1) = p.2 := by simp [e]
  have known : hist (e ∘ seed) = shape p := by
    funext a
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [perm_hist,seed_hist]
    simp only [shape,← e0,← e1,e.injective.eq_iff]
  have f : (∏ a, (hist (e ∘ seed) a).factorial) = 144 := by
    rw [← e.prod_comp (fun a => (hist (e ∘ seed) a).factorial)]
    simp only [perm_hist,seed_hist]
    decide
  have z := multinomial (e ∘ seed)
  rw [f,known,Fintype.card_fin] at z
  exact Nat.eq_of_mul_eq_mul_right (show 0 < 144 by decide) (z.trans (by decide))

theorem local_size : localWords.card = 43589145600 := by
  have dis : ((univ : Finset Label).offDiag : Set (Label × Label)).PairwiseDisjoint family := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro v hv hw
    have eq := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    have x := congrFun eq p.1
    have y := congrFun eq p.2
    have pn := (mem_offDiag.mp hp).2.2
    have qn := (mem_offDiag.mp hq).2.2
    unfold shape at x y
    apply ne
    apply Prod.ext <;> split_ifs at x y <;> simp_all
  unfold localWords
  rw [card_biUnion dis,sum_congr rfl (fun p hp => family_size p (mem_offDiag.mp hp).2.2),
    sum_const,nsmul_eq_mul,Nat.cast_id,offDiag_card,card_univ]
  decide


abbrev Slots (b : ℕ) := Fin b × Fin 14

def tables (b : ℕ) : Finset (Slots b → Label) :=
  univ.image fun w : Fin b → ↥localWords => fun i : Slots b => (w i.1).val i.2

theorem table_size (b : ℕ) : (tables b).card = 43589145600^b := by
  unfold tables
  rw [card_image_of_injective,card_univ,Fintype.card_pi_const,Fintype.card_coe,local_size]
  intro w z e
  funext i
  apply Subtype.ext
  funext j
  exact congrFun e (i,j)

theorem mem_tables {b : ℕ} (v : Slots b → Label) :
    v ∈ tables b ↔ ∀ i, (fun j => v (i,j)) ∈ localWords := by
  unfold tables
  generalize localWords = T
  constructor
  · intro hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact fun i => (w i).property
  intro h
  exact mem_image.mpr ⟨fun i => ⟨fun j => v (i,j),h i⟩,mem_univ _,rfl⟩

/-- Total retained words over all draws. Divide by (14b)! · (9!)^(14b)
to get the expected size. The read map need not have constant degree. -/
theorem retained {m b : ℕ} (read : Slots b → Fin m) :
    (∑ r : Draw (Slots b) Label, (univ.filter fun x : Word m =>
        ∀ i, (fun j => output (x ∘ read) r (i,j)) ∈ localWords).card) =
    9^m * (43589145600^b * ((b*14).factorial * 40320^(b*14))) := by
  have e := mean read (tables b)
  simpa only [mem_tables,table_size,Fintype.card_pi_const,Fintype.card_prod,
    Fintype.card_fin,show Fintype.card Label = 9 by decide,
    show (9-1 : ℕ).factorial = 40320 by decide,Word,Slots] using e

end Trifference.Wiring
