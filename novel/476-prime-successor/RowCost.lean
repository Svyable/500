import Quadratic

namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- A vertex with nonzero weight cannot occur in a zero-sum triangle. -/
lemma vertex_cost (two : (2:K) ≠ 0) (F : I → K) (E : Finset (I × I))
    (mask : ∀ i j, (i,j) ∉ E → F i + F j = 0) :
    (univ.filter (fun i => F i ≠ 0)).card * Fintype.card I ≤ 3*E.card := by
  let A := univ.filter (fun i => F i ≠ 0)
  let U := (univ : Finset I)
  let L := (E ×ˢ U).image (fun w => (w.1.1,w.1.2,w.2))
  let R := (E ×ˢ U).image (fun w => (w.1.1,w.2,w.1.2))
  let T := (E ×ˢ U).image (fun w => (w.2,w.1.1,w.1.2))
  have sub : A ×ˢ (U ×ˢ U) ⊆ L ∪ R ∪ T := by
    rintro ⟨i,j,k⟩ h
    have hi := (mem_filter.mp (mem_product.mp h).1).2
    by_cases ij : (i,j) ∈ E
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨((i,j),k),mem_product.mpr ⟨ij,mem_univ _⟩,rfl⟩))
    by_cases ik : (i,k) ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨((i,k),j),mem_product.mpr ⟨ik,mem_univ _⟩,rfl⟩))
    by_cases jk : (j,k) ∈ E
    · exact mem_union_right _ (mem_image.mpr ⟨((j,k),i),mem_product.mpr ⟨jk,mem_univ _⟩,rfl⟩)
    exfalso
    apply mul_ne_zero two hi
    linear_combination mask i j ij + mask i k ik - mask j k jk
  have l : L.card ≤ (E ×ˢ U).card := card_image_le
  have r : R.card ≤ (E ×ˢ U).card := card_image_le
  have t : T.card ≤ (E ×ˢ U).card := card_image_le
  have z := (card_le_card sub).trans (card_union_le _ _)
  have u := card_union_le L R
  have q : (A ×ˢ (U ×ˢ U)).card ≤ 3*(E ×ˢ U).card := by omega
  rw [card_product,card_product,card_product,← mul_assoc,← mul_assoc] at q
  by_cases zero : U.card = 0
  · change A.card * U.card ≤ 3*E.card
    rw [zero,mul_zero]
    exact Nat.zero_le _
  exact Nat.le_of_mul_le_mul_right q (Nat.pos_of_ne_zero zero)

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "D" => Option (ZMod p)
set_option maxHeartbeats 2000000

/-- Few supported permutations force every row to be almost constant. -/
theorem row_cost (h : 2 < p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1)
    (x y z : D) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let c := (W a b a b b a : K) - 2 * (M a b a b : K)
    let F := fun i => c + 4 * (M a b a b : K) * (B x i * Y i x)
    (univ.filter (fun i => F i ≠ 0)).card * (p+1) ≤
      18*(univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card + 3*(p+1) := by
  intro c F
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let L := fun u v : D => S.image (fun r => (r.symm u,r.symm v))
  let P := fun u v => L u v ∪ L v u
  let diagSet := (univ : Finset D).image (fun i => (i,i))
  let E := P x y ∪ P x z ∪ P y z ∪ diagSet
  have mask (i j : D) (no : (i,j) ∉ E) : F i + F j = 0 := by
    unfold E P at no
    simp only [mem_union,not_or] at no
    have ij : i ≠ j := fun e => no.2 (mem_image.mpr ⟨i,mem_univ _,by simp [e]⟩)
    have miss (u v : D) (m : (i,j) ∉ L u v) :
        placed (grid a b i j (proj B Y u) (proj B Y v)) = 0 :=
      blank_two ab ij nb by' (fun r hr e f => m (mem_image.mpr
        ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩,Prod.ext (r.symm_apply_eq.mpr e.symm)
          (r.symm_apply_eq.mpr f.symm)⟩))
    have t := empty_pair h ab ij xy by' (miss _ _ no.1.1.1.1) (miss _ _ no.1.1.1.2)
    have u := empty_pair h ab ij xz by' (miss _ _ no.1.1.2.1) (miss _ _ no.1.1.2.2)
    have v := empty_pair h ab ij yz by' (miss _ _ no.1.2.1) (miss _ _ no.1.2.2)
    dsimp only [F,c]
    linear_combination 2*t + 2*u - 2*v
  have sz : Fintype.card D = p+1 := by simp [ZMod.card]
  have cost := vertex_cost (odd_ne K h) F E mask
  rw [sz] at cost
  have pc (u v : D) : (P u v).card ≤ 2*S.card := by
    have l : (L u v).card ≤ S.card := card_image_le
    have r : (L v u).card ≤ S.card := card_image_le
    unfold P
    have := card_union_le (L u v) (L v u)
    omega
  have d : diagSet.card ≤ (univ : Finset D).card := card_image_le
  rw [card_univ,sz] at d
  have l := pc x y
  have r := pc x z
  have t := pc y z
  have l1 := card_union_le (P x y) (P x z)
  have l2 := card_union_le (P x y ∪ P x z) (P y z)
  have l3 := card_union_le (P x y ∪ P x z ∪ P y z) diagSet
  unfold E at cost
  change _ ≤ 18*S.card + 3*(p+1)
  omega

end PrimeRota.Two
#print axioms PrimeRota.Two.vertex_cost
#print axioms PrimeRota.Two.row_cost
