module
public import Excess
@[expose] public section
namespace MatchingGap.Hall
open Finset Frame
open scoped Classical
def StarBound (V : Edge) (r : ℕ) : Prop :=
  ∀ F : Edge → Prop, Free F V r →
    (takeLayer V r F).card ≤ V.card.choose r - (V.card-2).choose r

variable {V T : Edge} {x k : ℕ}

theorem extend (hx : x ∉ T) (large : 3*(k+2) ≤ T.card)
    (del : StarBound T (k+2)) (link : StarBound T (k+1)) :
    StarBound (insert x T) (k+2) := by
  let V := insert x T
  let M := V.card.choose (k+2) - (V.card-2).choose (k+2)
  intro F hf
  by_contra! big
  let bad := (T.powersetCard (k+2)).powerset.filter fun B =>
    ∃ G : Edge → Prop, Free G V (k+2) ∧ M < (takeLayer V (k+2) G).card ∧ takeLayer T (k+2) G = B
  obtain ⟨A,hA,ma⟩ := exists_max_image bad card
    (show bad.Nonempty from ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),F,hf,big,rfl⟩⟩)
  obtain ⟨_,G,hg,gb,tail⟩ := mem_filter.mp hA
  have best : MaxTail V T (k+2) M A := fun H hh bh _ =>
    ma _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),H,hh,bh,rfl⟩)
  have up {e : Edge} (he : e ∈ T.powersetCard (k+2)) : e ∈ V.powersetCard (k+2) :=
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans (subset_insert _ _),(mem_powersetCard.mp he).2⟩
  have d := del G (fun a b c ha hb hc => hg a b c (up ha) (up hb) (up hc))
  have l := link (fun a => G (insert x a)) (by
    intro a b c ha hb hc fa fb fc ab ac bc
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
    obtain ⟨sc,cc⟩ := mem_powersetCard.mp hc
    have z : 1 < (T \ (a ∪ b ∪ c)).card := by
      rw [card_sdiff_of_subset (union_subset (union_subset sa sb) sc),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
      omega
    obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp z
    simp only [mem_sdiff,mem_union,not_or] at hp hq
    have pa := force (mem_insert_self x T) hx (subset_insert x T) best hg gb tail ha fa hp.1 hp.2.1.1
    have qb := force (mem_insert_self x T) hx (subset_insert x T) best hg gb tail hb fb hq.1 hq.2.1.2
    rw [← tail] at pa qb
    obtain ⟨spa,gpa⟩ := mem_filter.mp pa
    obtain ⟨sqb,gqb⟩ := mem_filter.mp qb
    exact hg _ _ _ (up spa) (up sqb) (mem_powersetCard.mpr ⟨insert_subset_insert _ sc,
      by rw [card_insert_of_notMem (notMem_mono sc hx),cc]⟩) gpa gqb fc
      (extend_apart ab hp.2.1.2 hq.2.1.1 pq)
      (extend_apart ac hp.2.2 (notMem_mono sa hx) (ne_of_mem_of_not_mem hp.1 hx))
      (extend_apart bc hq.2.2 (notMem_mono sb hx) (ne_of_mem_of_not_mem hq.1 hx)))
  have eq : (takeLayer V (k+2) G).card = (takeLayer T (k+2) G).card +
      (takeLayer T (k+1) (fun e => G (insert x e))).card := by
    have conv (s : Edge) (j : ℕ) (P : Edge → Prop) :
        (takeLayer s j P).card = ∑ e ∈ s.powersetCard j, flag (P e) := by
      simp only [takeLayer,flag,sum_boole,Nat.cast_id]
    rw [conv,conv,conv]
    exact Frame.split hx (k+1) (fun e => flag (G e))
  rw [eq] at gb
  unfold M V at gb
  rw [card_insert_of_notMem hx,show T.card+1-2 = (T.card-2)+1 by omega,
    Nat.choose_succ_succ',Nat.choose_succ_succ',show k+1+1 = k+2 by rfl] at gb
  have := Nat.choose_le_choose (k+1) (show T.card-2 ≤ T.card by omega)
  have := Nat.choose_le_choose (k+2) (show T.card-2 ≤ T.card by omega)
  omega

theorem zero (V : Edge) : StarBound V 0 := by
  intro F hf
  have h : ¬ F ∅ := fun f => hf ∅ ∅ ∅ (by simp) (by simp) (by simp) f f f
    (by simp) (by simp) (by simp)
  simp [takeLayer,h]

theorem one (large : 4 ≤ V.card) : StarBound V 1 := by
  intro F hf
  let B := takeLayer V 1 F
  simp only [Nat.choose_one_right]
  change B.card ≤ _
  by_contra! bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp (show 1 < (B.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  have dis {u v : Edge} (hu : u ∈ B) (hv : v ∈ B) (ne : u ≠ v) : Disjoint u v := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp (mem_filter.mp hu).1).2
    obtain ⟨j,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp (mem_filter.mp hv).1).2
    simpa using ne
  exact hf a b c (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mem_filter.mp hc).1
    (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2
    (dis ha hb ba.symm) (dis ha hc ca.symm) (dis hb hc bc)

/-- A single tail must simultaneously clear the two lower-rank
thresholds and violate the exact shadow bound. -/
def Witness (T : Edge) (k : ℕ) (B : Layer) : Prop :=
  B ⊆ T.powersetCard (k+2) ∧ ClosedTail T k B ∧
  (T.card-2).choose (k+1) ≤ (blocked T k B).card ∧
  (T.card-2).choose k ≤ (lower T k (blocked T k B)).card ∧
  2*(blocked T k B).card + (lower T k (blocked T k B)).card < B.card

private theorem shortage {P : Edge → Prop} {r : ℕ} (bound : StarBound T r)
    (free : Free P T r) :
    (T.card-2).choose r ≤ (T.powersetCard r \ takeLayer T r P).card := by
  have z := bound P free
  rw [card_sdiff_of_subset (show takeLayer T r P ⊆ T.powersetCard r from filter_subset _ _),
    card_powersetCard]
  have := Nat.choose_le_choose r (show T.card-2 ≤ T.card by omega)
  omega

theorem descent (V : Edge) (r : ℕ) (large : 3*r+1 ≤ V.card)
    (bad : ¬ StarBound V r) :
    ∃ k, k+2 ≤ r ∧ ∃ T ⊆ V, T.card = 3*(k+1)+2 ∧ ∃ B, Witness T k B := by
  induction V using Finset.strongInductionOn generalizing r with
  | _ V ih =>
    match r with
    | 0 => exact (bad (zero V)).elim
    | 1 => exact (bad (one large)).elim
    | k+2 =>
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
      let D := V.erase x
      have out : x ∉ D := notMem_erase _ _
      have vd : insert x D = V := insert_erase hx
      have sz : D.card + 1 = V.card := card_erase_add_one hx
      have ds : D ⊂ V := ⟨erase_subset _ _,fun h => out (h hx)⟩
      have down {E : Edge} (sub : E ⊂ V) {j : ℕ} (le : j ≤ k+2) (n : 3*j+1 ≤ E.card)
          (h : ¬ StarBound E j) :
          ∃ l, l+2 ≤ k+2 ∧ ∃ T ⊆ V, T.card = 3*(l+1)+2 ∧ ∃ B, Witness T l B := by
        obtain ⟨l,lj,T,ts,tc,w⟩ := ih E sub j n h
        exact ⟨l,lj.trans le,T,ts.trans sub.1,tc,w⟩
      by_cases more : 3*(k+2)+1 ≤ D.card
      · by_cases h : StarBound D (k+2)
        · apply down ds (j := k+1) (by omega) (by omega)
          intro link
          exact bad (vd ▸ extend out (by omega) h link)
        · exact down ds le_rfl more h
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < D.card by omega)
      let T := D.erase y
      have ty : y ∉ T := notMem_erase _ _
      have tx : x ∉ T := notMem_mono (erase_subset y D) out
      have ne := (ne_of_mem_of_not_mem hy out).symm
      have back : insert x (insert y T) = V := by rw [show insert y T = D from insert_erase hy,vd]
      have tc : T.card = 3*(k+1)+2 := by
        have : T.card+1 = D.card := card_erase_add_one hy
        omega
      have tv : T ⊂ V := ⟨(erase_subset _ _).trans ds.1,fun h => tx (h hx)⟩
      by_cases u : StarBound T (k+1)
      · by_cases w : StarBound T k
        · refine ⟨k,le_rfl,T,tv.1,tc,?_⟩
          by_contra non
          apply bad
          have eq : V.card.choose (k+2) - (V.card-2).choose (k+2) = target k := by
            unfold target
            rw [show V.card = 3*(k+2)+1 by omega,show 3*(k+2)+1-2 = 3*(k+2)-1 by omega]
          unfold StarBound
          rw [eq,← back]
          apply (shadow_iff tx ty ne tc).mpr
          intro B sub cl
          by_contra! b
          apply non
          refine ⟨B,sub,cl,shortage u (safe_free tc cl),?_,b⟩
          rw [shadow_eq tc sub]
          exact shortage w (lower_free tc cl)
        · exact down tv (by omega) (by omega) w
      · exact down tv (by omega) (by omega) u

theorem all_of_excess (V : Edge) (r : ℕ) (large : 3*r+1 ≤ V.card)
    (estimate : ∀ k, k+2 ≤ r → ∀ T ⊆ V, T.card = 3*(k+1)+2 → SharpExcess T k) :
    StarBound V r := by
  by_contra bad
  obtain ⟨k,le,T,tv,tc,B,sub,cl,_,low,hi⟩ := descent V r large bad
  have := estimate k le T tv tc B sub cl
  omega

end MatchingGap.Hall
