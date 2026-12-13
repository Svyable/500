module
public import Shadow
@[expose] public section
namespace MatchingGap.Hall
open Finset Frame
open scoped Classical

variable {T : Edge} {x y k : ℕ} {A : Layer}

def SharpExcess (T : Edge) (k : ℕ) : Prop :=
  ∀ B ⊆ T.powersetCard (k+2), ClosedTail T k B →
    B.card ≤ 2*(blocked T k B).card + (T.card-2).choose k

def cap (T : Edge) (k : ℕ) := 2*T.card.choose (k+1) + (T.card-2).choose k

theorem reform {B : Layer} :
    B.card ≤ 2*(blocked T k B).card + (T.card-2).choose k ↔
    total T k B ≤ cap T k + (avail T k B).card := by
  have h : avail T (k+1) B ⊆ T.powersetCard (k+1) := filter_subset _ _
  have c := card_le_card h
  unfold blocked total start cap
  rw [card_sdiff_of_subset h,card_powersetCard]
  rw [card_powersetCard] at c
  omega

/-- Charging every available double extension is exact even though
the allowed number depends on the choice of the tail. -/
theorem sharp_iff_charge (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) :
    SharpExcess T k ↔ ∀ B ⊆ T.powersetCard (k+2),
      Bound T x y k B (cap T k + (avail T k B).card) := by
  constructor
  · intro sharp A sub
    by_contra badA
    let bad := (T.powersetCard (k+2)).powerset.filter fun B =>
      ¬ Bound T x y k B (cap T k + (avail T k B).card)
    obtain ⟨B,hb,largest⟩ := exists_max_image bad card
      (show bad.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr sub,badA⟩⟩)
    obtain ⟨s,nb⟩ := mem_filter.mp hb
    have bs := mem_powerset.mp s
    have best : MaxTail (insert x (insert y T)) T (k+2) (cap T k + (avail T k B).card) B := by
      intro G hg big ext
      have rev : avail T k (takeLayer T (k+2) G) ⊆ avail T k B := by
        intro u hu
        obtain ⟨su,ok⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨su,fun a ha b hh => ok a (ext ha) b (ext hh)⟩
      apply largest
      refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),fun bound => ?_⟩
      exact (not_le.mpr big) ((bound G hg rfl).trans (Nat.add_le_add_left (card_le_card rev) _))
    have cl := maximal_closed hx hy ne size bs best nb
    exact nb ((closed_bound hx hy ne size bs cl _).mpr (reform.mp (sharp B bs cl)))
  · intro h B sub cl
    exact reform.mpr ((closed_bound hx hy ne size sub cl _).mp (h B sub))

/-- The safe cores which already have every one-point extension. -/
def AllExt (T : Edge) (A : Layer) (u : Edge) : Prop := ∀ i ∈ T, i ∉ u → insert i u ∈ A

noncomputable def live (T : Edge) (k : ℕ) (A : Layer) :=
  (avail T (k+1) A).filter (AllExt T A)

/-- A hypothesis-free optimization over the tail variables. -/
theorem sharp_iff_live (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) :
    SharpExcess T k ↔ ∀ B ⊆ T.powersetCard (k+2),
      B.card + 2 * (live T k B).card ≤ cap T k := by
  constructor
  · intro sharp B sub
    have z := (bound_iff_expansion hx hy ne size sub _).mp
      ((sharp_iff_charge hx hy ne size).mp sharp B sub)
    have ok : live T k B ⊆ avail T (k+1) B := filter_subset _ _
    have q := z _ ok
    rw [no_links size sub ok (fun _ hu => (mem_filter.mp hu).2),card_empty] at q
    have := card_le_card ok
    unfold start at q
    omega
  · intro h B sub cl
    have eq : live T k B = avail T (k+1) B := filter_eq_self.mpr cl
    have z := h B sub
    rw [eq] at z
    apply reform.mpr
    unfold total start
    omega

/-- A fixed pair is forbidden in every member. -/
def Avoid (x y : ℕ) (F : Edge → Prop) : Prop := ∀ e, F e → x ∈ e → y ∉ e

private theorem take_mem {e : Edge} {P : Edge → Prop} :
    e ∈ takeLayer T k P ↔ e ∈ T.powersetCard k ∧ P e := mem_filter

theorem sharp_iff_avoid (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) :
    SharpExcess T k ↔ ∀ F : Edge → Prop, Free F (insert x (insert y T)) (k+2) →
      Avoid x y F → (takeLayer (insert x (insert y T)) (k+2) F).card ≤ cap T k := by
  constructor
  · intro sh F hf avoid
    let A := takeLayer T (k+2) F
    have sub : A ⊆ T.powersetCard (k+2) := filter_subset _ _
    let G := fun e => F e ∨ ∃ w ∈ avail T k A, e = insert x (insert y w)
    have tail : takeLayer T (k+2) G = A := by
      ext e
      simp only [takeLayer,A,mem_filter,G]
      constructor
      · rintro ⟨s,h|⟨w,_,rfl⟩⟩
        · exact ⟨s,h⟩
        · exact (hx ((mem_powersetCard.mp s).1 (mem_insert_self _ _))).elim
      · exact fun h => ⟨h.1,Or.inl h.2⟩
    have pair {a b w : Edge} (ha : a ∈ (insert x (insert y T)).powersetCard (k+2))
        (hb : b ∈ (insert x (insert y T)).powersetCard (k+2))
        (fa : G a) (fb : G b) (hw : w ∈ avail T k A)
        (ab : Disjoint a b) (aw : Disjoint a (insert x (insert y w)))
        (bw : Disjoint b (insert x (insert y w))) : False := by
      have get {u : Edge} (hu : u ∈ (insert x (insert y T)).powersetCard (k+2))
          (fu : G u) (uw : Disjoint u (insert x (insert y w))) : u ∈ A ∧ Disjoint u w := by
        rw [← tail]
        simp only [disjoint_insert_right] at uw
        obtain ⟨s,c⟩ := mem_powersetCard.mp hu
        refine ⟨take_mem.mpr ⟨mem_powersetCard.mpr ⟨?_,c⟩,fu⟩,uw.2.2⟩
        intro i hi
        exact (mem_insert.mp ((mem_insert.mp (s hi)).resolve_left
          (ne_of_mem_of_not_mem hi uw.1))).resolve_left (ne_of_mem_of_not_mem hi uw.2.1)
      exact (mem_filter.mp hw).2 a (get ha fa aw).1 b (get hb fb bw).1 ab (get ha fa aw).2 (get hb fb bw).2
    have fg : Free G (insert x (insert y T)) (k+2) := by
      intro a b c ha hb hc fa fb fc ab ac bc
      rcases fa with f|⟨w,hw,rfl⟩
      · rcases fb with g|⟨w,hw,rfl⟩
        · rcases fc with j|⟨w,hw,rfl⟩
          · exact hf _ _ _ ha hb hc f g j ab ac bc
          · exact pair ha hb (.inl f) (.inl g) hw ab ac bc
        · exact pair ha hc (.inl f) fc hw ac ab bc.symm
      · exact pair hb hc fb fc hw bc ab.symm ac.symm
    have big := (sharp_iff_charge hx hy ne size).mp sh A sub G fg tail
    have w : avail T k A ⊆ takeLayer T k (fun u => G (insert x (insert y u))) :=
      fun u hu => take_mem.mpr ⟨(mem_filter.mp hu).1,Or.inr ⟨u,hu,rfl⟩⟩
    have mono (f : Edge → Edge) : takeLayer T (k+1) (fun u => F (f u)) ⊆
        takeLayer T (k+1) (fun u => G (f u)) :=
      fun _ h => take_mem.mpr ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
    have empty : takeLayer T k (fun u => F (insert x (insert y u))) = ∅ :=
      eq_empty_of_forall_notMem fun _ h => avoid _ (mem_filter.mp h).2 (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_self _ _))
    rw [layer_split hx hy ne,tail] at big
    rw [layer_split hx hy ne,empty,card_empty]
    have := card_le_card w
    have := card_le_card (mono (insert x))
    have := card_le_card (mono (insert y))
    unfold A at *
    omega
  · intro h
    apply (sharp_iff_live hx hy ne size).mpr
    intro B sub
    let S := live T k B
    let G := Fill x y k T B S
    let F := fun e => G e ∧ ¬ (x ∈ e ∧ y ∈ e)
    have ok : S ⊆ avail T (k+1) B := filter_subset _ _
    have no := no_links size sub ok (fun _ hu => (mem_filter.mp hu).2)
    have hf : Free F (insert x (insert y T)) (k+2) :=
      fun a b c ha hb hc fa fb fc => fill_free size sub ok a b c ha hb hc fa.1 fb.1 fc.1
    have z := h F hf (fun _ he xe ye => he.2 ⟨xe,ye⟩)
    have a : B ⊆ takeLayer T (k+2) F := fun _ hb => take_mem.mpr
      ⟨sub hb,.plain hb,fun t => hx ((mem_powersetCard.mp (sub hb)).1 t.1)⟩
    have l : S ⊆ takeLayer T (k+1) (fun u => F (insert x u)) := by
      intro u hu
      have m := (mem_filter.mp (ok hu)).1
      exact take_mem.mpr ⟨m,.left hu,fun t => (notMem_mono (mem_powersetCard.mp m).1 hy)
        ((mem_insert.mp t.2).resolve_left ne.symm)⟩
    have r : S ⊆ takeLayer T (k+1) (fun u => F (insert y u)) := by
      intro u hu
      have m := (mem_filter.mp (ok hu)).1
      exact take_mem.mpr ⟨m,.right (by rw [no,sdiff_empty]; exact ok hu),
        fun t => (notMem_mono (mem_powersetCard.mp m).1 hx) ((mem_insert.mp t.1).resolve_left ne)⟩
    rw [layer_split hx hy ne] at z
    have := card_le_card a
    have := card_le_card l
    have := card_le_card r
    change B.card + 2*S.card ≤ _
    omega

end MatchingGap.Hall
