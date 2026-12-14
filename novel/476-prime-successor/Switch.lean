import PathCut

namespace PrimeRota.Trade
open Equiv Finset ThreeMarks Latin
open scoped Classical
variable {I : Type} [Fintype I]

structure Box (I : Type) where
  a : I
  b : I
  i : I
  j : I
  x : I
  y : I
  z : I
  ab : a ≠ b
  ij : i ≠ j
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

namespace Box

variable (m : Box I)

def rect (L : Latin I) (q r s t : I) : Prop :=
  L.row m.a m.i = q ∧ L.row m.a m.j = r ∧ L.row m.b m.i = s ∧ L.row m.b m.j = t

def one (L : Latin I) := m.rect L m.x m.y m.y m.x
def two (L : Latin I) := m.rect L m.x m.y m.y m.z
def three (L : Latin I) := m.rect L m.y m.x m.z m.y

def live (L : Latin I) := m.one L ∨ m.two L ∨ m.three L

def inside (r c : I) := (r = m.a ∨ r = m.b) ∧ (c = m.i ∨ c = m.j)

def edges (L : Latin I) (r c : I) :=
  ¬ m.inside r c ∧ (L.row r c = m.x ∨ L.row r c = m.z)

abbrev Mask (I : Type) := I ⊕ I → Prop

def boundary (t : Mask I) : Prop :=
  ¬ t (.inl m.a) ∧
  ((t (.inl m.b) ∧ ¬ t (.inr m.i) ∧ t (.inr m.j)) ∨
   (t (.inl m.b) ∧ t (.inr m.i) ∧ ¬ t (.inr m.j)) ∨
   (¬ t (.inl m.b) ∧ t (.inr m.i) ∧ t (.inr m.j)))

def legal (L : Latin I) (t : Mask I) : Prop :=
  m.boundary t ∧ ∀ r c, m.edges L r c → (t (.inl r) ↔ t (.inr c))

noncomputable def pick (L : Latin I) : Mask I := Classical.epsilon (m.legal L)

def loc (L : Latin I) (s : I) : Perm I where
  toFun r := (L.row r).symm s
  invFun c := (L.col c).symm s
  left_inv r := by rw [Equiv.symm_apply_eq,← L.agree,Equiv.apply_symm_apply]
  right_inv c := by rw [Equiv.symm_apply_eq,L.agree,Equiv.apply_symm_apply]

omit [Fintype I] in
lemma loc_eq (L : Latin I) (s r c : I) : loc L s r = c ↔ L.row r c = s := by
  change (L.row r).symm s = c ↔ _
  rw [Equiv.symm_apply_eq,eq_comm]

def arrow (L : Latin I) : Perm (I ⊕ I) :=
  (Equiv.sumCongr (loc L m.x) (loc L m.z).symm).trans (Equiv.sumComm _ _)

omit [Fintype I] in
lemma left_arrow (L : Latin I) (r c : I) (h : L.row r c = m.x) :
    m.arrow L (.inl r) = .inr c := by
  change Sum.inr (loc L m.x r) = _
  rw [(loc_eq _ _ _ _).mpr h]

omit [Fintype I] in
lemma right_arrow (L : Latin I) (r c : I) (h : L.row r c = m.z) :
    m.arrow L (.inr c) = .inl r := by
  change Sum.inl ((loc L m.z).symm c) = _
  rw [Equiv.symm_apply_eq.mpr ((loc_eq _ _ _ _).mpr h).symm]

lemma picked (L : Latin I) (h : m.live L) : m.legal L (m.pick L) := by
  apply Classical.epsilon_spec
  have cut (v : I ⊕ I) (diff : Sum.inl m.a ≠ v)
      (ending : (v = .inl m.b ∧ m.arrow L (.inl m.a) = .inr m.i ∧ m.arrow L v = .inr m.j) ∨
        (v = .inr m.j ∧ m.arrow L (.inl m.a) = .inr m.i ∧ m.arrow L v = .inl m.b) ∨
        (v = .inr m.i ∧ m.arrow L (.inl m.a) = .inr m.j ∧ m.arrow L v = .inl m.b)) :
      ∃ t, m.legal L t := by
    obtain ⟨t,ta,ends,stable⟩ := pathCut (m.arrow L) _ _ diff
    have bd : m.boundary t := by
      unfold boundary
      rcases ending with ⟨ev,e,f⟩|⟨ev,e,f⟩|⟨ev,e,f⟩ <;> rw [e,f,ev] at ends <;> grind
    have block (r c : I) (bad : ¬ m.inside r c) (w : I ⊕ I)
        (hw : (w = .inl r ∧ m.arrow L w = .inr c) ∨
          (w = .inr c ∧ m.arrow L w = .inl r)) : w ≠ .inl m.a ∧ w ≠ v := by
      unfold inside at bad
      grind
    refine ⟨t,bd,?_⟩
    rintro r c ⟨bad,e|e⟩
    · have hr := m.left_arrow L r c e
      have u := block r c bad (.inl r) (.inl ⟨rfl,hr⟩)
      simpa only [hr] using stable _ u.1 u.2
    have hc := m.right_arrow L r c e
    have u := block r c bad (.inr c) (.inr ⟨rfl,hc⟩)
    simpa only [hc] using (stable _ u.1 u.2).symm
  rcases h with ⟨e,_,_,f⟩|⟨e,_,_,f⟩|⟨_,e,f,_⟩
  · exact cut (.inl m.b) (by simp [m.ab]) (.inl ⟨rfl,m.left_arrow L _ _ e,m.left_arrow L _ _ f⟩)
  · exact cut (.inr m.j) (by simp) (.inr (.inl ⟨rfl,m.left_arrow L _ _ e,m.right_arrow L _ _ f⟩))
  exact cut (.inr m.i) (by simp) (.inr (.inr ⟨rfl,m.left_arrow L _ _ e,m.right_arrow L _ _ f⟩))

noncomputable def bit (P : Prop) : ℤ := if P then 1 else 0

noncomputable def balance (t : Mask I) : ℤ :=
  (∑ r : I, bit (t (.inl r))) - ∑ c : I, bit (t (.inr c))

noncomputable def charge (L : Latin I) (t : Mask I) (s r c : I) : ℤ :=
  if L.row r c = s then bit (t (.inl r)) - bit (t (.inr c)) else 0

lemma flux (L : Latin I) (t : Mask I) (ht : m.legal L t) (s : I) (hs : s = m.x ∨ s = m.z) :
    balance t = charge L t s m.a m.i + charge L t s m.a m.j +
      (charge L t s m.b m.i + charge L t s m.b m.j) := by
  have aux (r : I) :
      bit (t (.inl r)) - bit (t (.inr (loc L s r))) =
        (if r = m.a then charge L t s m.a m.i + charge L t s m.a m.j else 0) +
        (if r = m.b then charge L t s m.b m.i + charge L t s m.b m.j else 0) := by
    let c := loc L s r
    have val := (loc_eq L s r c).mp rfl
    have e (u : I) : charge L t s r u =
        if c = u then bit (t (.inl r)) - bit (t (.inr u)) else 0 := by
      unfold charge c
      rw [loc_eq]
    change bit (t (.inl r)) - bit (t (.inr c)) = _
    by_cases cr : m.inside r c
    · rcases cr with ⟨rfl|rfl,hc|hc⟩ <;>
        simp [e,hc,m.ab,m.ab.symm,m.ij,m.ij.symm]
    have eq := ht.2 r c ⟨cr,by rw [val]; exact hs⟩
    rw [propext eq,sub_self]
    unfold inside at cr
    by_cases ra : r = m.a
    · subst r
      simp [e,m.ab,show c ≠ m.i by grind,show c ≠ m.j by grind]
    by_cases rb : r = m.b
    · subst r
      simp [e,m.ab.symm,show c ≠ m.i by grind,show c ≠ m.j by grind]
    simp [ra,rb]
  unfold balance
  rw [← Equiv.sum_comp (loc L s) (fun c => bit (t (.inr c))),← sum_sub_distrib]
  simp only [aux,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

end Box
end PrimeRota.Trade
