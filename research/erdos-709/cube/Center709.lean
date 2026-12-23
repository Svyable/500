module
public import Counts709
@[expose] public section
namespace Erdos709
open Finset
abbrev Row := ℕ × ℕ
def mark (s : ℕ) (p : Row) := s + (p.1 - s % p.1) + p.2*p.1
def diff (p : ℕ × ℕ) := (p.1:ℤ) - p.2
def rows (D : Finset ℕ) (k : ℕ) := D ×ˢ range (3*k)
def deg (D : Finset ℕ) (k s x : ℕ) := ((rows D k).filter fun p => mark s p = x).card
def spread (s : ℕ) (p : Row × Row) := diff (mark s p.1,mark s p.2)
private def move (p q : Row) : Pt := (p.1,(p.2:ℤ)-q.2)

theorem center (D : Finset ℕ) (k s : ℕ) :
    let R := rows D k
    let S := cloud D (12*k)
    norm2 (R ×ˢ R) (spread s) ≤ norm2 (S ×ˢ S) gap := by
  classical
  intro R S
  let T := ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun p => spread s p.1 = spread s p.2
  let key (p : (Row × Row) × Row × Row) := (p.1.1.1,p.1.2.1,p.2.1.1,p.2.2.1)
  have ex (z : ℕ × ℕ × ℕ × ℕ) : ∃ q, z ∈ T.image key → q ∈ T ∧ key q = z := by
    by_cases h : z ∈ T.image key
    · obtain ⟨q,a,b⟩ := mem_image.mp h
      exact ⟨q,fun _ => ⟨a,b⟩⟩
    · exact ⟨default,fun e => False.elim (h e)⟩
  choose base hb using ex
  let shift (p q : (Row × Row) × Row × Row) :=
    ((move p.1.1 q.1.1,move p.1.2 q.1.2),(move p.2.1 q.2.1,move p.2.2 q.2.2))
  have valid (p q : Row) (a : p ∈ R) (b : q ∈ R) : move p q ∈ S := by
    simp only [R,rows,mem_product,mem_range] at a b
    simp only [S,cloud,mem_product,mem_Icc,move]
    exact ⟨a.1,by omega,by omega⟩
  have eq (p q : Row) (e : q.1 = p.1) :
      val (move p q) = (mark s p:ℤ) - mark s q := by
    simp only [val,move,mark,e,Nat.cast_add,Nat.cast_mul]
    ring
  unfold norm2 rel
  apply card_le_card_of_injOn (fun p => shift p (base (key p)))
  · intro p hp
    let q := base (key p)
    obtain ⟨hq,e⟩ := hb _ (mem_image_of_mem key (show p ∈ T from hp))
    change q ∈ T at hq
    change key q = key p at e
    simp only [key,Prod.mk.injEq] at e
    simp only [mem_coe,T,mem_filter,mem_product] at hp hq
    change shift p q ∈ _
    simp only [mem_coe,shift,mem_filter,mem_product]
    refine ⟨⟨⟨valid _ _ hp.1.1.1 hq.1.1.1,valid _ _ hp.1.1.2 hq.1.1.2⟩,
      valid _ _ hp.1.2.1 hq.1.2.1,valid _ _ hp.1.2.2 hq.1.2.2⟩,?_⟩
    unfold gap
    dsimp only
    rw [eq _ _ e.1,eq _ _ e.2.1,eq _ _ e.2.2.1,eq _ _ e.2.2.2]
    simp only [spread,diff] at hp hq
    omega
  · intro p _ q _ h
    have same : key p = key q := by
      simp only [key,shift,move,Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1.1,h.1.2.1,h.2.1.1,h.2.2.1⟩
    dsimp only at h
    rw [same] at h
    simp only [shift,move,Prod.mk.injEq,sub_left_inj,Nat.cast_inj] at h
    exact Prod.ext (Prod.ext (Prod.ext h.1.1.1 h.1.1.2) (Prod.ext h.1.2.1 h.1.2.2))
      (Prod.ext (Prod.ext h.2.1.1 h.2.1.2) (Prod.ext h.2.2.1 h.2.2.2))

theorem lift_fourth {D U : Finset ℕ} {k s H : ℕ} (pop : ∀ x ∈ U, H ≤ deg D k s x) :
    norm2 (U ×ˢ U) diff * H^4 ≤ norm2 (rows D k ×ˢ rows D k) (spread s) := by
  let R := rows D k
  let T := ((R ×ˢ R) ×ˢ (R ×ˢ R)).filter fun p => spread s p.1 = spread s p.2
  let A := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun p => diff p.1 = diff p.2
  let f (p : (Row × Row) × Row × Row) := ((mark s p.1.1,mark s p.1.2),(mark s p.2.1,mark s p.2.2))
  let F (x : ℕ) := R.filter fun p => mark s p = x
  change A.card * H^4 ≤ T.card
  refine le_trans ?_ (card_filter_le T (fun p => f p ∈ A))
  rw [card_eq_sum_card_fiberwise (s := T.filter fun p => f p ∈ A) (t := A)
    (f := f) (fun _ h => (mem_filter.mp h).2),← smul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨⟨x,y⟩,w,z⟩ h
  have hh := h
  simp only [A,mem_filter,mem_product] at h
  refine le_trans (b := ((F x ×ˢ F y) ×ˢ (F w ×ˢ F z)).card) ?_ (card_le_card ?_)
  · rw [card_product,card_product,card_product,show H^4 = H*H*(H*H) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (pop _ h.1.1.1) (pop _ h.1.1.2))
      (Nat.mul_le_mul (pop _ h.1.2.1) (pop _ h.1.2.2))
  · intro p hp
    simp only [F,mem_product,mem_filter] at hp
    have he : f p = ((x,y),w,z) := by simp only [f,hp.1.1.2,hp.1.2.2,hp.2.1.2,hp.2.2.2]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hp.1.1.1,hp.1.2.1⟩,mem_product.mpr ⟨hp.2.1.1,hp.2.2.1⟩⟩,?_⟩,
      he.symm ▸ hh⟩,he⟩
    simpa only [spread,hp.1.1.2,hp.1.2.2,hp.2.1.2,hp.2.2.2] using h.2
end Erdos709
