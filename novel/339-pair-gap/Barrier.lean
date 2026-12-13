module

public import Charge

@[expose] public section

namespace MatchingGap.Barrier
open Finset Frame Charge Cycles
open scoped Classical

/-- Both rows of the extension rectangle are completely present. -/
def Full (F : Edge → Prop) (T : Edge) (s x y : ℕ) : Prop :=
  ∃ a b p q, a ∈ T.powersetCard s ∧ b ∈ T.powersetCard s ∧ Disjoint a b ∧
    p ∈ T ∧ q ∈ T ∧ p ≠ q ∧ p ∉ a ∪ b ∧ q ∉ a ∪ b ∧
    row F x y p q a = 4 ∧ row F x y p q b = 4

private theorem full_of_two {k x y : ℕ} {T a R : Edge} {F : Edge → Prop}
    (at' : a ⊆ T) (rt : R ⊆ T) (ca : a.card = k+1) (cr : R.card = k+3)
    (ar : Disjoint a R) (many : 1 < (pivots F a R).card)
    (heads : ∀ e : Edge, e ⊆ T → e.card = k+1 → ∀ i ∈ T, F (insert i e) →
      F (insert x e) ∧ F (insert y e)) : Full F T (k+1) x y := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  obtain ⟨pr,pa,pb⟩ := mem_filter.mp hp
  obtain ⟨qr,qa,qb⟩ := mem_filter.mp hq
  let b := (R.erase p).erase q
  have bp : insert p b = R.erase q := by
    unfold b
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ne,pr⟩)]
  have bq : insert q b = R.erase p := insert_erase (mem_erase.mpr ⟨ne.symm,qr⟩)
  have br : b ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have cb : b.card = k+1 := by
    unfold b
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,qr⟩),card_erase_of_mem pr,cr]
    omega
  rw [← bp] at qb
  rw [← bq] at pb
  obtain ⟨xa,ya⟩ := heads a at' ca p (rt pr) pa
  obtain ⟨xb,yb⟩ := heads b (br.trans rt) cb p (rt pr) qb
  refine ⟨a,b,p,q,mem_powersetCard.mpr ⟨at',ca⟩,mem_powersetCard.mpr ⟨br.trans rt,cb⟩,
    disjoint_of_subset_right br ar,rt pr,rt qr,ne,?_,?_,?_,?_⟩
  · simp [b,disjoint_right.mp ar pr]
  · simp [b,disjoint_right.mp ar qr]
  · simp [row,flag,xa,ya,pa,qa]
  · simp [row,flag,xb,yb,pb,qb]

private theorem earlier {a : Edge} {i x : ℕ} (h : x ≤ i) (hx : x ∉ a) :
    RightOf (insert i a) (insert x a) := by
  intro t
  unfold height
  by_cases hi : i ∈ range t
  · rw [insert_inter_of_mem hi,insert_inter_of_mem (mem_range.mpr (h.trans_lt (mem_range.mp hi))),
      card_insert_of_notMem (notMem_mono inter_subset_left hx)]
    exact card_insert_le _ _
  · rw [insert_inter_of_notMem hi]
    exact card_le_card (inter_subset_inter (subset_insert _ _) le_rfl)

/-- For shifted families in rank at least five, the leading pair requires
all eight entries. Equivalently, excluding only full rectangles suffices. -/
theorem full_required {k : ℕ} {T : Edge} {F : Edge → Prop}
    (rank : 3 ≤ k) (ht : insert 0 (insert 1 T) = range (3*(k+2)+1))
    (size : T.card = 3*(k+1)+2) (h0 : 0 ∉ T) (h1 : 1 ∉ T)
    (hf : Family (3*(k+2)+1) (k+2) F)
    (big : (3*(k+2)+1).choose (k+2) - (3*(k+2)-1).choose (k+2) <
      ((range (3*(k+2)+1)).powersetCard (k+2) |>.filter F).card) :
    Full F T (k+1) 0 1 := by
  rw [← ht] at big
  obtain ⟨a,R,ha,hr,ca,cr,ar,heavy⟩ := heavy_pool size h0 h1 (by decide)
    (fun u v w _ _ _ => hf.free u v w) big
  have many : 1 < (pivots F a R).card := by
    by_contra! h
    have lim := heavy.trans_le (Nat.mul_le_mul_left _ h)
    have := Nat.mul_le_mul_left k rank
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm k 3] at lim this
    omega
  apply full_of_two ha hr ca cr ar many
  intro e et ce i hi fi
  have ip : 0 < i := Nat.pos_of_ne_zero (ne_of_mem_of_not_mem hi h0)
  have sub : T ⊆ insert 0 (insert 1 T) := (subset_insert 1 T).trans (subset_insert _ _)
  constructor
  · apply hf.shift _ _ fi
    · rw [← ht]; exact insert_subset (mem_insert_self _ _) (et.trans sub)
    · rw [card_insert_of_notMem (notMem_mono et h0), ce]
    · exact earlier ip.le (notMem_mono et h0)
  · apply hf.shift _ _ fi
    · rw [← ht]; exact insert_subset (mem_insert_of_mem (mem_insert_self _ _)) (et.trans sub)
    · rw [card_insert_of_notMem (notMem_mono et h1), ce]
    · exact earlier ip (notMem_mono et h1)

def eight (e : Edge) : Prop := 3 ≤ height e 8

theorem eight_family (n r : ℕ) : Family n r eight where
  shift _ _ h _ _ he := h.trans (he 8)
  free a b c ha hb hc ab ac bc := by
    have z := Balance.fit_of_disjoint (a := a) (b := b) (c := c)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) ab ac bc 8
    unfold eight at *
    omega

theorem eight_cycles (r : ℕ) (S : Finset ℕ) (E : ℕ → ℕ → Edge)
    (sizes : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (E i j).card = r)
    (fits : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → k ≠ i →
      Fit (E i j) (E j k) (E k i)) :
    2 * arcs S (fun i j => flag (i ≠ j ∧ eight (E i j))) ≤ S.card * S.card :=
  cycle_cut (eight_family (3*r+1) r) (by omega) S E sizes fits

private theorem has_three {u e : Edge} (sz : u.card = 3) (pre : u ⊆ range 8)
    (sub : u ⊆ e) : eight e := sz.ge.trans (card_le_card (subset_inter sub pre))

theorem eight_size :
    ((range 13).powersetCard 4 |>.filter eight).card = 350 ∧
      Nat.choose 13 4 - Nat.choose 11 4 = 385 := by
  let test := fun (t j : ℕ) => decide (t ≠ 8 ∨ 3 ≤ j)
  have pass (e : Edge) : Pass test 13 e ↔ eight e := by
    constructor
    · intro h
      simpa [test,eight] using h 8 (by decide) (by decide)
    · intro he t _ _
      exact decide_eq_true (or_iff_not_imp_left.mpr fun g => by
        have : t = 8 := not_not.mp g
        rwa [this])
  have z := count_correct test 13 4
  simp only [pass, flag, sum_boole, Nat.cast_id] at z
  rw [z]
  unfold test
  decide +kernel

/-- In every rank r=k+2 ≥ 4, for every pair, the same family has
full rectangles and at least r-2 successful pivots in one pool. -/
theorem eight_every_pair {k x y : ℕ} {T : Edge} (rank : 2 ≤ k)
    (size : T.card = 3*(k+1)+2) (cover : range 8 ⊆ insert x (insert y T)) :
    Full eight T (k+1) x y ∧
    ∃ a R : Edge, a ⊆ T ∧ R ⊆ T ∧ a.card = k+1 ∧ R.card = k+3 ∧ Disjoint a R ∧
      k ≤ (pivots eight a R).card ∧ (k+3)*(k+1) < 2*(2*k+5)*(pivots eight a R).card := by
  let D := T ∩ range 8
  have six : 6 ≤ D.card := by
    have h : range 8 ⊆ insert x (insert y D) := by
      intro i hi
      have := cover hi
      simp only [mem_insert] at this ⊢
      exact this.imp_right (fun g => g.imp_right fun it => mem_inter.mpr ⟨it,hi⟩)
    have z := card_le_card h
    rw [card_range] at z
    have := card_insert_le x (insert y D)
    have := card_insert_le y D
    omega
  obtain ⟨u,ud,cu⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
  obtain ⟨v,vd,cv⟩ := exists_subset_card_eq
    (show 3 ≤ (D \ u).card by rw [card_sdiff_of_subset ud]; omega)
  obtain ⟨vd',vu⟩ := subset_sdiff.mp vd
  have ut : u ⊆ T := ud.trans inter_subset_left
  have vt : v ⊆ T := vd'.trans inter_subset_left
  obtain ⟨a,ua,atv,ca⟩ := exists_subsuperset_card_eq (subset_sdiff.mpr ⟨ut,vu.symm⟩)
    (show u.card ≤ k+1 by omega) (by rw [card_sdiff_of_subset vt]; omega)
  obtain ⟨at',av⟩ := subset_sdiff.mp atv
  obtain ⟨R,vr,rta,cr⟩ := exists_subsuperset_card_eq (subset_sdiff.mpr ⟨vt,av.symm⟩)
    (show v.card ≤ k+3 by omega) (by rw [card_sdiff_of_subset at']; omega)
  obtain ⟨rt,ra⟩ := subset_sdiff.mp rta
  have fa (i : ℕ) : eight (insert i a) :=
    has_three cu (ud.trans inter_subset_right) (ua.trans (subset_insert _ _))
  have sub : R \ v ⊆ pivots eight a R := by
    intro i hi
    obtain ⟨ir,iv⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨ir,fa i,has_three cv (vd'.trans inter_subset_right)
      (subset_erase.mpr ⟨vr,iv⟩)⟩
  have num : (R \ v).card = k := by rw [card_sdiff_of_subset vr,cr,cv]; omega
  have many := num.ge.trans (card_le_card sub)
  constructor
  · obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < (R \ v).card by omega)
    obtain ⟨pr,pv⟩ := mem_sdiff.mp hp
    obtain ⟨qr,qv⟩ := mem_sdiff.mp hq
    let b := (R.erase p).erase q
    have vb : v ⊆ b := subset_erase.mpr ⟨subset_erase.mpr ⟨vr,pv⟩,qv⟩
    have br : b ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
    have fb (i : ℕ) : eight (insert i b) :=
      has_three cv (vd'.trans inter_subset_right) (vb.trans (subset_insert _ _))
    refine ⟨a,b,p,q,mem_powersetCard.mpr ⟨at',ca⟩,mem_powersetCard.mpr ⟨br.trans rt,?_⟩,
      disjoint_of_subset_right br ra.symm,rt pr,rt qr,ne,?_,?_,?_,?_⟩
    · unfold b
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,qr⟩),card_erase_of_mem pr,cr]
      omega
    · simp [b,disjoint_left.mp ra pr]
    · simp [b,disjoint_left.mp ra qr]
    · simp [row,flag,fa]
    · simp [row,flag,fb]
  · refine ⟨a,R,at',rt,ca,cr,ra.symm,many,lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ many)⟩
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,mul_assoc]
    omega

end MatchingGap.Barrier
