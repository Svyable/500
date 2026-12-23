module
public import Growth
@[expose] public section
namespace Piles
open Finset

/-- Keep an arbitrary subsequence, splice in a new block at the cut,
and pad the remaining space with zeroes. -/
theorem surgery {j q k : ℕ} (hk : 0 < k) (v : Finset (Idx j)) (a : ℕ)
    (space : v.card + q*q ≤ k*k)
    (x : Idx j → ℤ) (y : Idx q → ℤ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ l, 0 ≤ y l)
    (sep : ∀ i l, y l < x i) (S T : ℤ) (cx : Cap x S) (cy : Cap y T)
    (late : ∀ u ⊆ v, Chain (up x) u → (∀ i ∈ u, a ≤ i.val) → (∑ i ∈ u, x i) + T ≤ S)
    (early : ∀ u ⊆ v, Chain (down x) u → (∀ i ∈ u, i.val < a) → (∑ i ∈ u, x i) + T ≤ S) :
    S ∈ budgets k ((∑ i ∈ v, x i)+(∑ l, y l)) := by
  classical
  let r := fun b : ℕ => (v.filter (fun i => i.val < b)).card
  have mono : Monotone r := by
    intro b c bc
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_of_lt_of_le (mem_filter.mp hi).2 bc⟩
  have strict (i) (hi : i ∈ v) (b) (hb : i.val < b) : r i.val < r b := by
    apply card_lt_card
    constructor
    · intro l hl
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1,lt_trans (mem_filter.mp hl).2 hb⟩
    · intro sub
      exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,hb⟩))).2
  have rb (b) : r b ≤ v.card := card_filter_le _ _
  let e : Idx j → Idx k := fun i => if hi : i ∈ v then
    ⟨r i.val + if i.val < a then 0 else q*q, by
      have h := (strict i hi _ i.isLt).trans_le (rb _)
      split <;> omega⟩ else ⟨0,Nat.mul_pos hk hk⟩
  let f : Idx q → Idx k := fun l => ⟨r a + l.val,by have := rb a; omega⟩
  have hf : StrictMono f := by
    intro i l hil
    have hh : i.val < l.val := hil
    simp only [f,Fin.lt_def]; omega
  have he (i) (hi : i ∈ v) (l) (hl : l ∈ v) (hil : i < l) : e i < e l := by
    have hh := strict i hi l.val hil
    have hlt : i.val < l.val := hil
    simp only [e,hi,hl,↓reduceDIte,Fin.lt_def]
    split_ifs <;> omega
  have iffE (i) (hi : i ∈ v) (l) (hl : l ∈ v) : e i < e l ↔ i < l := by
    refine ⟨fun h => ?_,he i hi l hl⟩
    rcases lt_trichotomy i l with lt|eq|gt
    · exact lt
    · exact False.elim (h.ne (congrArg e eq))
    · exact False.elim (not_lt_of_ge (he l hl i hi gt).le h)
  have inj (i) (hi : i ∈ v) (l) (hl : l ∈ v) (eq : e i = e l) : i = l :=
    le_antisymm (le_of_not_gt fun h => (he l hl i hi h).ne eq.symm)
      (le_of_not_gt fun h => (he i hi l hl h).ne eq)
  have cross (i) (hi : i ∈ v) (l : Idx q) :
      (i.val < a ∧ e i < f l) ∨ (a ≤ i.val ∧ f l < e i) := by
    simp only [e,hi,↓reduceDIte,f,Fin.lt_def]
    split
    next h => have := strict i hi a h; omega
    next h => have := mono (le_of_not_gt h); omega
  have dis (i) (hi : i ∈ v) l : e i ≠ f l :=
    (cross i hi l).elim (fun h => h.2.ne) (fun h => h.2.ne.symm)
  let z := fun b => (∑ i ∈ v, if e i = b then x i else 0) + (∑ l, if f l = b then y l else 0)
  have ze (i) (hi : i ∈ v) : z (e i) = x i := by
    unfold z
    rw [sum_eq_single_of_mem i hi]
    · simp [fun l => (dis i hi l).symm]
    · intro l hl hne
      simp [show e l ≠ e i from fun h => hne (inj l hl i hi h)]
  have zf (l) : z (f l) = y l := by
    have hez : ∑ i ∈ v, (if e i = f l then x i else 0) = 0 := by
      exact sum_eq_zero fun i hi => by simp [dis i hi l]
    simp [z,hez,hf.injective.eq_iff]
  let keep := fun u : Finset (Idx k) => v.filter (fun i => e i ∈ u)
  have hz (u : Finset (Idx k)) :
      ∑ b ∈ u, z b = (∑ i ∈ keep u, x i) + ∑ l ∈ pulled f u, y l := by
    unfold z keep pulled
    rw [sum_add_distrib,sum_comm, sum_comm (s := u),sum_filter,sum_filter]
    simp
  refine ⟨z,?_,?_,?_⟩
  · intro b
    exact add_nonneg (sum_nonneg fun i _ => by split <;> simp [hx])
      (sum_nonneg fun l _ => by split <;> simp [hy])
  · simpa [keep,pulled] using hz univ
  intro u hu
  rw [hz]
  have sub : keep u ⊆ v := filter_subset _ _
  have px : (Chain (up z) u → Chain (up x) (keep u)) ∧
      (Chain (down z) u → Chain (down x) (keep u)) := by
    constructor <;> intro g i hi l hl ne <;>
      have hh := g (e i) (mem_filter.mp hi).2 (e l) (mem_filter.mp hl).2
        (fun h => ne (inj i (sub hi) l (sub hl) h))
    · simpa only [up,ze i (sub hi),ze l (sub hl),iffE i (sub hi) l (sub hl),
        iffE l (sub hl) i (sub hi)] using hh
    · simpa only [down,ze i (sub hi),ze l (sub hl),iffE i (sub hi) l (sub hl),
        iffE l (sub hl) i (sub hi)] using hh
  have py := pull_chain y z f hf zf u
  rcases (pulled f u).eq_empty_or_nonempty with h0|⟨l,hl⟩
  · rw [h0,sum_empty,add_zero]
    exact cx _ (hu.imp px.1 px.2)
  apply (add_le_add le_rfl (cy _ (hu.imp py.1 py.2))).trans
  rcases hu with g|g
  · apply late _ sub (px.1 g)
    intro i hi
    rcases g (e i) (mem_filter.mp hi).2 (f l) (mem_filter.mp hl).2 (dis i (sub hi) l) with h|h
    · exact False.elim ((not_le_of_gt (sep i l)) (by rw [← ze i (sub hi),← zf l]; exact h.2))
    · exact ((cross i (sub hi) l).resolve_left fun h' => (not_lt_of_ge h.1.le) h'.2).1
  · apply early _ sub (px.2 g)
    intro i hi
    rcases g (e i) (mem_filter.mp hi).2 (f l) (mem_filter.mp hl).2 (dis i (sub hi) l) with h|h
    · exact ((cross i (sub hi) l).resolve_right fun h' => (not_lt_of_ge h.1.le) h'.2).1
    · exact False.elim ((not_le_of_gt (sep i l)) (by rw [← ze i (sub hi),← zf l]; exact h.2))

#print axioms surgery
end Piles
