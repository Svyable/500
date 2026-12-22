module
public import Profile

@[expose] public section

namespace Trifference.ThreeBlock.Profile
open Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {W A B : Type} {m n k : ℕ}

noncomputable def mark (a : W → A) (c : W → Hue) (u : A) (i : Hue) : Fin 3 :=
  if ∃ x y, a x = u ∧ a y = u ∧ c x = i ∧ c y = i ∧ x ≠ y then 2
  else if ∃ x, a x = u ∧ c x = i then 1 else 0

private theorem used (a : W → A) (c : W → Hue) (u : A) (i : Hue) :
    mark a c u i ≠ 0 ↔ ∃ x, a x = u ∧ c x = i := by
  unfold mark
  split
  · rename_i h
    obtain ⟨x,_,hx,_,cx,_⟩ := h
    exact iff_of_true (by decide) ⟨x,hx,cx⟩
  split <;> simp_all

private theorem twice (a : W → A) (c : W → Hue) (u : A) (i : Hue) :
    mark a c u i = 2 ↔ ∃ x y, a x = u ∧ a y = u ∧ c x = i ∧ c y = i ∧ x ≠ y := by
  unfold mark
  split
  · rename_i h; exact iff_of_true rfl h
  · rename_i h; exact iff_of_false (by split <;> decide) h

variable [Fintype W] {a : W → A} {b : W → B} {c : W → Hue}

private theorem repeated_forces (h : Separates univ a b c) (f : Faithful univ a b c)
    (x : W) (hh : mark a c (a x) (c x) = 2) :
    mark b c (b x) (c x) = 1 ∧ ∀ j, mark b c (b x) j ≠ 0 → j = c x := by
  obtain ⟨y,z,ay,az,cy,cz,d⟩ := (twice _ _ _ _).mp hh
  have h' : Separates univ a c b := fun i hi j hj k hk u v w =>
    (h i hi j hj k hk u v w).imp_right Or.symm
  have f' : Faithful univ a c b := fun i hi j hj u v w => f i hi j hj u w v
  have single (t : W) (ht : b t = b x) : t = x := by
    by_contra ne
    have sh : Shared univ b x := ⟨t,mem_univ _,Ne.symm ne,ht.symm⟩
    by_cases e : x = y
    · subst y
      exact private_of_collision h' f' (mem_univ x) (mem_univ z) d az.symm cz.symm sh
    exact private_of_collision h' f' (mem_univ x) (mem_univ y) e ay.symm cy.symm sh
  constructor
  · have pos := (used b c (b x) (c x)).mpr ⟨x,rfl,rfl⟩
    have nt : mark b c (b x) (c x) ≠ 2 := by
      intro bad
      obtain ⟨u,v,p,q,_,_,r⟩ := (twice _ _ _ _).mp bad
      exact r ((single u p).trans (single v q).symm)
    omega
  · intro j hj
    obtain ⟨t,ht,ct⟩ := (used _ _ _ _).mp hj
    exact ct.symm.trans (congrArg c (single t ht))

private theorem legal_of_simple (h : Separates univ a b c) (f : Faithful univ a b c)
    (simple : ∀ x y, a x = a y → b x = b y → x = y) (x : W) :
    Legal (mark a c (a x)) (mark b c (b x)) (c x) := by
  have h' : Separates univ b a c := by
    intro i hi j hj k hk u v w
    exact (h i hi j hj k hk u v w).elim (fun p => .inr (.inl p)) (Or.imp_right Or.inr)
  have f' : Faithful univ b a c := fun i hi j hj u v w => f i hi j hj v u w
  refine ⟨(used _ _ _ _).mpr ⟨x,rfl,rfl⟩,(used _ _ _ _).mpr ⟨x,rfl,rfl⟩,?_,
    repeated_forces h f x,repeated_forces h' f' x⟩
  intro j u v
  obtain ⟨y,ay,cy⟩ := (used _ _ _ _).mp u
  obtain ⟨z,bz,cz⟩ := (used _ _ _ _).mp v
  by_contra ne
  have yx : y ≠ x := by grind
  have zx : z ≠ x := by grind
  have yz : y ≠ z := fun e => yx (simple y x ay (e.symm ▸ bz))
  rcases h y (mem_univ _) z (mem_univ _) x (mem_univ _) yz yx zx with p|p|p
  · exact p.2.1 ay
  · exact p.2.2 bz
  · exact p.1 (cy.trans cz.symm)

private theorem budget [Fintype A] (g : W → Tag) (side : Tag → Mark)
    (a : W → A) (c : W → Hue) (eq : ∀ x, side (g x) = mark a c (a x))
    (color : ∀ x, hue (g x) = c x) :
    (∑ p, need (count g) side p) ≤ Fintype.card A := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (mark a c)), Fintype.card_sigma]
  apply sum_le_sum
  intro p _
  apply Finset.sup_le_iff.mpr
  intro i _
  rw [load_eq]
  let dest : Slot g side p i → {u // mark a c u = p} :=
    fun w => ⟨a w.val,(eq w.val).symm.trans w.property.1⟩
  split
  · by_cases e : Nonempty (Slot g side p i)
    · obtain ⟨w⟩ := e
      exact (min_le_left _ _).trans (Fintype.card_pos_iff.mpr ⟨dest w⟩)
    · have z : Fintype.card (Slot g side p i) = 0 := by
        have := mt Fintype.card_pos_iff.mp e
        omega
      simp [z]
  · rename_i ne
    apply Fintype.card_le_of_injective dest
    rintro ⟨x,px,cx⟩ ⟨y,_,cy⟩ hxy
    have e : a x = a y := congrArg Subtype.val hxy
    apply Subtype.ext
    change x = y
    by_contra d
    apply ne
    rw [← px,eq,twice]
    exact ⟨x,y,rfl,e.symm,(color x).symm.trans cx,(color y).symm.trans cy,d⟩

private theorem bound_sup {α : Type} [Fintype α] (f : α → ℕ) (x : α) : f x ≤ univ.sup f :=
  Finset.le_sup (mem_univ x)

theorem compress {a : Fin k → Fin m} {b : Fin k → Fin n} {c : Fin k → Hue}
    (h : Separates univ a b c) (f : Faithful univ a b c)
    (simple : ∀ x y, a x = a y → b x = b y → x = y) : k ≤ value m n := by
  let g : Fin k → Tag := fun w => (mark a c (a w),mark b c (b w),c w)
  have fits : Fits m n (count g) := by
    refine ⟨?_,(budget g left a c (fun _ => rfl) (fun _ => rfl)).trans_eq (Fintype.card_fin _),
      (budget g right b c (fun _ => rfl) (fun _ => rfl)).trans_eq (Fintype.card_fin _)⟩
    intro e he
    obtain ⟨⟨w,rfl⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero he)
    exact legal_of_simple h f simple w
  have size : k ≤ m*n := by
    have h' := Fintype.card_le_of_injective (fun w => (a w,b w))
      (fun x y e => simple x y (congrArg Prod.fst e) (congrArg Prod.snd e))
    simpa [Fintype.card_prod] using h'
  have small (e : Tag) : count g e ≤ k :=
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun w => g w = e))).trans_eq
      (Fintype.card_fin _)
  let x : Tag → Fin (m*n+1) := fun e => ⟨count g e,Nat.lt_succ_of_le ((small e).trans size)⟩
  have eq : score m n x = k := by
    unfold score
    rw [ite_eq_left fits]
    exact (total g).trans (Fintype.card_fin _)
  unfold value
  exact eq.ge.trans (bound_sup (score m n) x)

end Trifference.ThreeBlock.Profile
