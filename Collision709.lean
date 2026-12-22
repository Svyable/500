module
public import Sharp709
@[expose] public section
namespace Erdos709
open Finset

def equalProducts (D : Finset ℕ) (K : ℕ) :=
  let P := D ×ˢ Icc 1 K
  (P ×ˢ P).filter fun p => stepSize p.1 = stepSize p.2

def collisions (D : Finset ℕ) (K : ℕ) := (equalProducts D K).card

def offSet (D U : Finset ℕ) :=
  (U ×ˢ U ×ˢ D).filter fun p => p.1 ≠ p.2.1 ∧ 2*p.1 ≡ 2*p.2.1 [MOD p.2.2]

theorem split_energy (D U : Finset ℕ) :
    energy D U = U.card * D.card + (offSet D U).card := by
  unfold energy
  have eq (x y : ℕ) :
      (D.filter fun d => 2*x ≡ 2*y [MOD d]).card =
        (if x = y then D.card else 0) +
        (D.filter fun d => x ≠ y ∧ 2*x ≡ 2*y [MOD d]).card := by
    by_cases e : x = y
    · subst y; simp [Nat.ModEq]
    · simp [e]
  simp_rw [eq, sum_add_distrib]
  simp only [offSet,card_filter,sum_product]
  congr 1
  simp [sum_ite_eq]

private abbrev Edge := ℕ × ℕ × ℕ
private def ends (e : Edge) := (e.1,e.2.1)
private def delta (e : Edge) := 2*max e.1 e.2.1 - 2*min e.1 e.2.1
private def label (e : Edge) := (e.2.2, delta e / e.2.2)

variable {D U : Finset ℕ} {k M s : ℕ}

private theorem valid (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) {e : Edge} (h : e ∈ offSet D U) :
    label e ∈ D ×ˢ Icc 1 (12*k) ∧ stepSize (label e) = delta e := by
  rcases e with ⟨x,y,d⟩
  simp only [offSet,mem_filter,mem_product] at h
  obtain ⟨⟨hx,hy,hd⟩,ne,m⟩ := h
  obtain ⟨a,b⟩ := band d hd
  have dx := mem_Icc.mp (win hx)
  have dy := mem_Icc.mp (win hy)
  have dv : d ∣ 2*max x y - 2*min x y := by
    rcases lt_or_gt_of_ne ne with l | l
    · rw [max_eq_right l.le,min_eq_left l.le]
      exact (Nat.modEq_iff_dvd' (by omega : 2*x ≤ 2*y)).mp m
    · rw [max_eq_left l.le,min_eq_right l.le]
      exact (Nat.modEq_iff_dvd' (by omega : 2*y ≤ 2*x)).mp m.symm
  have eq := Nat.mul_div_cancel' dv
  refine ⟨mem_product.mpr ⟨hd,mem_Icc.mpr ⟨?_,?_⟩⟩,eq⟩
  · exact Nat.pos_of_mul_pos_left (show 0 < d*((2*max x y - 2*min x y)/d) by rw [eq]; omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    simp only [label,delta]
    rw [eq]
    have v : 2*(3*k*M) ≤ d*(12*k) := by
      calc
        _ ≤ 2*(3*k*(2*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.le)
        _ = _ := by ring
    omega

theorem off_sq (band : ∀ d ∈ D, M < 2*d ∧ d ≤ M)
    (win : U ⊆ window s (3*k*M)) :
    (offSet D U).card^2 ≤ 2 * U.card^3 * collisions D (12*k) := by
  let E := offSet D U
  let T := (E ×ˢ E).filter fun p => ends p.1 = ends p.2
  have h1 : (E.image ends).card ≤ U.card*U.card := by
    rw [← card_product]
    apply card_le_card
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨hx,(mem_product.mp hy).1⟩
  let code := fun p : Edge × Edge => (p.1.1,decide (p.1.1 < p.1.2.1),label p.1,label p.2)
  have h2 : T.card ≤ (U ×ˢ (univ : Finset Bool) ×ˢ equalProducts D (12*k)).card := by
    apply card_le_card_of_injOn code
    · intro p hp
      obtain ⟨a,e⟩ := mem_filter.mp hp
      obtain ⟨u,v⟩ := mem_product.mp a
      obtain ⟨b,c⟩ := valid band win u
      obtain ⟨d,f⟩ := valid band win v
      refine mem_product.mpr ⟨(mem_product.mp (mem_filter.mp u).1).1,
        mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_product.mpr ⟨b,d⟩,?_⟩⟩⟩
      change stepSize (label p.1) = stepSize (label p.2)
      rw [c,f]
      exact congrArg (fun z : ℕ × ℕ => 2*max z.1 z.2 - 2*min z.1 z.2) e
    · rintro ⟨⟨x,y,d⟩,⟨w,z,e⟩⟩ hp ⟨⟨X,Y,D'⟩,⟨W,Z,E'⟩⟩ hq he
      have h := (valid band win (mem_product.mp (mem_filter.mp hp).1).1).2
      have g := (valid band win (mem_product.mp (mem_filter.mp hq).1).1).2
      have eq := (mem_filter.mp hp).2
      have eq' := (mem_filter.mp hq).2
      simp only [ends,Prod.mk.injEq] at eq eq'
      simp only [code,Prod.mk.injEq,decide_eq_decide] at he
      have same := h.symm.trans ((congrArg stepSize he.2.2.1).trans g)
      have ed : d = D' := congrArg Prod.fst he.2.2.1
      have ee : e = E' := congrArg Prod.fst he.2.2.2
      simp only [delta] at same
      simp only [Prod.mk.injEq]
      omega
  refine (Vertical.card_sq_le_image_mul_fiberPairs E ends).trans
    ((Nat.mul_le_mul h1 h2).trans ?_)
  simp only [card_product,card_univ,Fintype.card_bool,collisions]
  exact le_of_eq (by ring)
end Erdos709
