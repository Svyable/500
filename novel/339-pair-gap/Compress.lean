module

public import Defect

@[expose] public section

namespace MatchingGap.Hall
open Finset Frame
open scoped Classical

variable {T V : Edge} {x y i r k : ℕ} {A U S : Layer} {F : Edge → Prop}

def flip (x i : ℕ) (e : Edge) := e.map (Equiv.swap x i).toEmbedding

/-- Shift x towards i, keeping both members of every occupied two-point orbit. -/
def compress (x i : ℕ) (F : Edge → Prop) (e : Edge) : Prop :=
  if x ∈ e then F e ∧ F (flip x i e) else F e ∨ F (flip x i e)

private theorem fixed {e : Edge} (h : x ∈ e ↔ i ∈ e) : flip x i e = e := by
  ext j
  rw [flip,mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs with hx hi
  · rwa [hx,iff_comm]
  · rwa [hi]
  · rfl

private theorem mapped (hx : x ∈ V) (hi : i ∈ V) {e : Edge} (he : e ∈ V.powersetCard r) :
    flip x i e ∈ V.powersetCard r := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
  have mv := fixed (show x ∈ V ↔ i ∈ V from iff_of_true hx hi)
  have le : flip x i e ⊆ flip x i V := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
    exact mem_map.mpr ⟨j,sub hj,rfl⟩
  rw [mv] at le
  exact mem_powersetCard.mpr ⟨le,by rw [flip,card_map,sz]⟩

private theorem twice (x i : ℕ) (e : Edge) : flip x i (flip x i e) = e := by
  ext j
  simp [flip,mem_map_equiv]

private theorem conserve (x i : ℕ) (F : Edge → Prop) (e : Edge) :
    flag (compress x i F e) + flag (compress x i F (flip x i e)) =
      flag (F e) + flag (F (flip x i e)) := by
  have z : x ∈ flip x i e ↔ i ∈ e := by simp [flip,mem_map_equiv]
  unfold compress
  rw [twice]
  by_cases h : x ∈ e ↔ i ∈ e
  · simp [fixed h]
  simp only [z]
  by_cases hx : x ∈ e
  · have hi : i ∉ e := fun a => h (iff_of_true hx a)
    simp only [hx,hi,ite_true,ite_false,flag]
    split_ifs <;> first | decide | tauto
  · have hi : i ∈ e := by by_contra hn; exact h (iff_of_false hx hn)
    simp only [hx,hi,ite_true,ite_false,flag]
    split_ifs <;> first | decide | tauto

theorem compress_size (hx : x ∈ V) (hi : i ∈ V) (F : Edge → Prop) (r : ℕ) :
    (takeLayer V r (compress x i F)).card = (takeLayer V r F).card := by
  let M := V.powersetCard r
  have same (P : Edge → Prop) :
      (∑ e ∈ M, flag (P (flip x i e))) = ∑ e ∈ M, flag (P e) := by
    let f := (mapEmbedding (Equiv.swap x i).toEmbedding).toEmbedding
    have eq : M.map f = M := by
      refine eq_of_subset_of_card_le ?_ (by rw [card_map])
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp ha
      exact mapped hx hi hj
    conv => rhs; rw [← eq,sum_map]
    rfl
  have h := sum_congr (s₁ := M) rfl (fun e _ => conserve x i F e)
  rw [sum_add_distrib,sum_add_distrib,same,same] at h
  have eq (P : Edge → Prop) : (∑ e ∈ M, flag (P e)) = (takeLayer V r P).card := by
    simp only [M,takeLayer,flag,sum_boole,Nat.cast_id]
  rw [eq,eq] at h
  omega

theorem compress_free (hx : x ∈ V) (hi : i ∈ V) (hf : Free F V r) :
    Free (compress x i F) V r := by
  have other {e : Edge} (h : compress x i F e) (he : i ∉ e) : F (flip x i e) := by
    unfold compress at h
    split at h
    · exact h.2
    · rename_i hn
      rw [fixed (iff_of_false hn he)] at h ⊢
      exact h.elim id id
  have new {e : Edge} (h : compress x i F e) (hn : ¬ F e) : i ∈ e := by
    unfold compress at h
    split at h
    · exact (hn h.1).elim
    · rename_i hx'
      by_contra hi'
      rw [fixed (iff_of_false hx' hi')] at h
      exact hn (h.elim id id)
  intro a b c ha hb hc fa fb fc ab ac bc
  have move : F (flip x i a) → F (flip x i b) → F (flip x i c) → False :=
    fun u v w => hf _ _ _ (mapped hx hi ha) (mapped hx hi hb) (mapped hx hi hc) u v w
      ((disjoint_map _).mpr ab) ((disjoint_map _).mpr ac) ((disjoint_map _).mpr bc)
  have shifted {e : Edge} (h : compress x i F e) (hn : ¬ F e) : F (flip x i e) := by
    unfold compress at h
    split at h
    · exact h.2
    · exact h.resolve_left hn
  by_cases g : F a
  · by_cases j : F b
    · by_cases l : F c
      · exact hf _ _ _ ha hb hc g j l ab ac bc
      · exact move (other fa (disjoint_right.mp ac (new fc l)))
          (other fb (disjoint_right.mp bc (new fc l))) (shifted fc l)
    · exact move (other fa (disjoint_right.mp ab (new fb j))) (shifted fb j)
        (other fc (disjoint_left.mp bc (new fb j)))
  · exact move (shifted fa g) (other fb (disjoint_left.mp ab (new fa g)))
      (other fc (disjoint_left.mp ac (new fa g)))

def MaxTail (V T : Edge) (r M : ℕ) (A : Layer) : Prop :=
  ∀ F : Edge → Prop, Free F V r → M < (takeLayer V r F).card →
    A ⊆ takeLayer T r F →
    (takeLayer T r F).card ≤ A.card

/-- Every selected single extension in any completion of a maximal
offending tail forces all its tail replacements. -/
theorem force (hx : x ∈ V) (out : x ∉ T) (tv : T ⊆ V) {M : ℕ}
    (best : MaxTail V T (k+2) M A) (hf : Free F V (k+2))
    (big : M < (takeLayer V (k+2) F).card) (tail : takeLayer T (k+2) F = A)
    {u : Edge} (su : u ∈ T.powersetCard (k+1)) (fu : F (insert x u))
    (hi : i ∈ T) (iu : i ∉ u) : insert i u ∈ A := by
  have z := best _ (compress_free hx (tv hi) hf) (by rw [compress_size hx (tv hi)]; exact big)
  have sub : A ⊆ takeLayer T (k+2) (compress x i F) := by
    rw [← tail]
    intro e he
    obtain ⟨s,f⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨s,by rw [compress,ite_eq_right (notMem_mono (mem_powersetCard.mp s).1 out)]; exact Or.inl f⟩
  rw [eq_of_subset_of_card_le sub (z sub)]
  obtain ⟨s,c⟩ := mem_powersetCard.mp su
  have inT := insert_subset hi s
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inT,by rw [card_insert_of_notMem iu,c]⟩,?_⟩
  rw [compress,ite_eq_right (notMem_mono inT out)]
  right
  have fix := fixed (iff_of_false (notMem_mono s out) iu)
  unfold flip at *
  rw [map_insert,fix,Equiv.coe_toEmbedding,Equiv.swap_apply_right]
  exact fu

/-- Every available (r-1)-set has the complete upper shadow in A. -/
def ClosedTail (T : Edge) (k : ℕ) (A : Layer) : Prop :=
  ∀ u ∈ avail T (k+1) A, ∀ i ∈ T, i ∉ u → insert i u ∈ A

theorem no_links (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2))
    (ok : S ⊆ avail T (k+1) A)
    (full : ∀ u ∈ S, ∀ i ∈ T, i ∉ u → insert i u ∈ A) :
    nbr (avail T (k+1) A) A S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨vc,u,hu,uv,a,ha,au,av⟩ := mem_nbr.mp hv
  obtain ⟨sv,safe⟩ := mem_filter.mp vc
  have cv := (mem_powersetCard.mp sv).2
  have cu := (mem_powersetCard.mp (mem_filter.mp (ok hu)).1).2
  have ca := (mem_powersetCard.mp (sub ha)).2
  have z : ¬ T ⊆ a ∪ u ∪ v := by
    intro t
    have lt := card_le_card t
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨av,uv⟩),card_union_of_disjoint au] at lt
    omega
  obtain ⟨i,hi,h⟩ := not_subset.mp z
  simp only [mem_union,not_or] at h
  exact safe a ha _ (full u hu i hi h.1.2) (disjoint_insert_right.mpr ⟨h.1.1,au⟩) av
    (disjoint_insert_left.mpr ⟨h.2,uv⟩)

theorem closed_no_links (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2))
    (h : ClosedTail T k A) (ok : S ⊆ avail T (k+1) A) :
    nbr (avail T (k+1) A) A S = ∅ :=
  no_links size sub ok (fun u hu => h u (ok hu))

/-- Optimize the extensions of a maximal bad tail once more. Every
chosen left core is full by compression, so no right core is blocked.
Consequently all available cores are full by right compression. -/
theorem maximal_closed (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) {M : ℕ}
    (best : MaxTail (insert x (insert y T)) T (k+2) M A)
    (bad : ¬ Bound T x y k A M) : ClosedTail T k A := by
  rw [bound_iff_expansion hx hy ne size sub] at bad
  unfold Expansion at bad
  push Not at bad
  obtain ⟨B,ok,h⟩ := bad
  let V := insert x (insert y T)
  let G := Fill x y k T A B
  have tv : T ⊆ V := (subset_insert _ _).trans (subset_insert _ _)
  have hf : Free G V (k+2) := fill_free size sub ok
  have tail : takeLayer T (k+2) G = A := fill_tail hx hy sub
  have big : M < (takeLayer V (k+2) G).card := by
    have z := fill_lower hx hy ne sub ok
    dsimp only at z
    unfold start at h
    unfold V G
    omega
  have no := no_links size sub ok (fun u hu i hi iu =>
    force (mem_insert_self _ _) hx tv best hf big tail (mem_filter.mp (ok hu)).1 (.left hu) hi iu)
  intro v hv i hi iv
  have g : G (insert y v) := .right (by rw [no,sdiff_empty]; exact hv)
  exact force (mem_insert_of_mem (mem_insert_self _ _)) hy tv best hf big tail
    (mem_filter.mp hv).1 g hi iv

/-- Exact best completion cost on closed tails. -/
noncomputable def total (T : Edge) (k : ℕ) (A : Layer) :=
  start T k A + (avail T (k+1) A).card

theorem closed_bound (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2))
    (cl : ClosedTail T k A) (M : ℕ) :
    Bound T x y k A M ↔ total T k A ≤ M := by
  rw [bound_iff_expansion hx hy ne size sub]
  unfold total
  constructor
  · intro h
    have z := h _ (Subset.refl _)
    rwa [closed_no_links size sub cl (Subset.refl _),card_empty,Nat.add_zero] at z
  · intro h S ok
    exact (Nat.add_le_add_left (card_le_card ok) _).trans
      (h.trans (Nat.le_add_right _ _))

/-- Eliminate the matching search globally. The bound holds for all
families iff it holds for canonical completions of closed tails. -/
theorem closed_iff (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (M : ℕ) :
    (∀ F : Edge → Prop, Free F (insert x (insert y T)) (k+2) →
      (takeLayer (insert x (insert y T)) (k+2) F).card ≤ M) ↔
    ∀ B ⊆ T.powersetCard (k+2), ClosedTail T k B → total T k B ≤ M := by
  constructor
  · exact fun h _ sub cl => (closed_bound hx hy ne size sub cl M).mp (fun F hf _ => h F hf)
  · intro all F hf
    by_contra! big
    let bad := (T.powersetCard (k+2)).powerset.filter fun B => ¬ Bound T x y k B M
    have someBad : bad.Nonempty := by
      refine ⟨takeLayer T (k+2) F,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩⟩
      exact fun bound => (not_le.mpr big) (bound F hf rfl)
    obtain ⟨B,hb,largest⟩ := exists_max_image bad card someBad
    obtain ⟨s,nb⟩ := mem_filter.mp hb
    have sub := mem_powerset.mp s
    have best : MaxTail (insert x (insert y T)) T (k+2) M B := by
      intro G hg bg _
      exact largest _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        fun bound => (not_le.mpr bg) (bound G hg rfl)⟩)
    have cl := maximal_closed hx hy ne size sub best nb
    exact nb ((closed_bound hx hy ne size sub cl M).mpr (all B sub cl))

/-- The safe cores themselves have matching number at most two, on
3(r-1)+2 vertices. -/
theorem safe_free (size : T.card = 3*(k+1)+2) (cl : ClosedTail T k A) :
    Free (Safe A) T (k+1) := by
  intro a b c sa sb sc fa fb fc ab ac bc
  obtain ⟨ta,ca⟩ := mem_powersetCard.mp sa
  obtain ⟨tb,cb⟩ := mem_powersetCard.mp sb
  obtain ⟨tc,cc⟩ := mem_powersetCard.mp sc
  have z : (T \ (a ∪ b ∪ c)).card = 2 := by
    rw [card_sdiff_of_subset (union_subset (union_subset ta tb) tc),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
    omega
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < (T \ (a ∪ b ∪ c)).card by omega)
  simp only [mem_sdiff,mem_union,not_or] at hp hq
  exact fc _ (cl a (mem_filter.mpr ⟨sa,fa⟩) p hp.1 hp.2.1.1)
    _ (cl b (mem_filter.mpr ⟨sb,fb⟩) q hq.1 hq.2.1.2)
    (extend_apart ab hp.2.1.2 hq.2.1.1 pq)
    (disjoint_insert_left.mpr ⟨hp.2.2,ac⟩) (disjoint_insert_left.mpr ⟨hq.2.2,bc⟩)

/-- A failing closed tail gives a concrete matching-free family. -/
theorem realize (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2))
    (cl : ClosedTail T k A) :
    let F := Fill x y k T A (avail T (k+1) A)
    Free F (insert x (insert y T)) (k+2) ∧
      (takeLayer (insert x (insert y T)) (k+2) F).card = total T k A := by
  have hf := fill_free (x := x) (y := y) size sub (Subset.refl _)
  refine ⟨hf,le_antisymm ((closed_bound hx hy ne size sub cl _).mpr le_rfl _ hf
    (fill_tail hx hy sub)) ?_⟩
  have z := fill_lower hx hy ne sub (Subset.refl _)
  dsimp only at z
  rw [closed_no_links size sub cl (Subset.refl _),card_empty,Nat.add_zero] at z
  exact z

end MatchingGap.Hall
