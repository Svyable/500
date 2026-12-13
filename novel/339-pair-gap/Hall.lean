module

public import Charge
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

namespace MatchingGap.Hall
open Finset Frame
open scoped Classical

abbrev Layer := Finset Edge

/-- A core is available if it leaves no two disjoint tail members. -/
def Safe (A : Layer) (u : Edge) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, Disjoint a b → Disjoint a u → Disjoint b u → False

noncomputable def avail (T : Edge) (j : ℕ) (A : Layer) : Layer :=
  (T.powersetCard j).filter (Safe A)

/-- Conflict between a left core and a right core. -/
def Link (A : Layer) (u v : Edge) : Prop :=
  Disjoint u v ∧ ∃ a ∈ A, Disjoint a u ∧ Disjoint a v

noncomputable def adj (U A : Layer) (u : Edge) := U.filter (Link A u)
noncomputable def nbr (U A S : Layer) := S.biUnion (adj U A)

variable {T : Edge} {x y k : ℕ} {A U S : Layer}

theorem mem_nbr {v : Edge} :
    v ∈ nbr U A S ↔ v ∈ U ∧ ∃ u ∈ S, Link A u v := by
  simp only [nbr,adj,mem_biUnion,mem_filter]
  constructor
  · rintro ⟨u,hu,hv,h⟩
    exact ⟨hv,u,hu,h⟩
  · rintro ⟨hv,u,hu,h⟩
    exact ⟨u,hu,hv,h⟩

theorem nbr_sub : nbr U A S ⊆ U := fun _ h => (mem_nbr.mp h).1

noncomputable def takeLayer (T : Edge) (r : ℕ) (F : Edge → Prop) :=
  (T.powersetCard r).filter F

private theorem layer_split (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y) (k : ℕ)
    (F : Edge → Prop) :
    (takeLayer (insert x (insert y T)) (k+2) F).card =
    (takeLayer T (k+2) F).card +
      (takeLayer T (k+1) (fun u => F (insert y u))).card +
      ((takeLayer T (k+1) (fun u => F (insert x u))).card +
      (takeLayer T k (fun u => F (insert x (insert y u)))).card) := by
  have eq (V : Edge) (j : ℕ) (P : Edge → Prop) :
      (takeLayer V j P).card = ∑ e ∈ V.powersetCard j, flag (P e) := by
    simp only [takeLayer,flag,sum_boole,Nat.cast_id]
  rw [eq,Frame.split (by simp [ne,hx] : x ∉ insert y T),Frame.split hy,Frame.split hy,
    eq,eq,eq,eq]

private theorem inside {j : ℕ} {u : Edge} (h : u ∈ T.powersetCard j) :
    u ∈ (insert x (insert y T)).powersetCard j := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨s.trans ((subset_insert _ _).trans (subset_insert _ _)),c⟩

private theorem single {j : ℕ} {u : Edge} (hx : x ∉ T) (h : u ∈ T.powersetCard j) :
    insert x u ∈ (insert x T).powersetCard (j+1) := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨insert_subset_insert _ s,by rw [card_insert_of_notMem (notMem_mono s hx),c]⟩

private theorem grow {j : ℕ} {u : Edge} (h : u ∈ T.powersetCard j) :
    u ∈ (insert x T).powersetCard j := by
  obtain ⟨s,c⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨s.trans (subset_insert _ _),c⟩

/-- Any completion is bounded by keeping its whole left side and
taking all compatible right and double extensions. -/
theorem upper (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    {F : Edge → Prop} (hf : Free F (insert x (insert y T)) (k+2))
    (tail : takeLayer T (k+2) F = A) :
    let C := avail T (k+1) A
    ∃ B ⊆ C, (takeLayer (insert x (insert y T)) (k+2) F).card + (nbr C A B).card ≤
      A.card + C.card + (avail T k A).card + B.card := by
  subst A
  let A := takeLayer T (k+2) F
  let C := avail T (k+1) A
  let B := takeLayer T (k+1) (fun u => F (insert x u))
  let R := takeLayer T (k+1) (fun u => F (insert y u))
  let W := takeLayer T k (fun u => F (insert x (insert y u)))
  have fresh {a : Edge} (ha : a ∈ A) : x ∉ a ∧ y ∉ a :=
    let sub := (mem_powersetCard.mp (mem_filter.mp ha).1).1
    ⟨notMem_mono sub hx,notMem_mono sub hy⟩
  have out {a b c : Edge} (ha : a ∈ A) (hb : b ∈ A)
      (hc : c ∈ (insert x (insert y T)).powersetCard (k+2)) (fc : F c)
      (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) : False :=
    hf a b c (inside (mem_filter.mp ha).1) (inside (mem_filter.mp hb).1) hc
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 fc ab ac bc
  have hB : B ⊆ C := by
    intro u hu
    obtain ⟨su,fu⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨su,fun a ha b hb ab au bu =>
      out ha hb (single (by simp [hx,ne]) (grow su)) fu ab
        (disjoint_insert_right.mpr ⟨(fresh ha).1,au⟩) (disjoint_insert_right.mpr ⟨(fresh hb).1,bu⟩)⟩
  have hR : R ⊆ C \ nbr C A B := by
    intro v hv
    obtain ⟨sv,fv⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sv,fun a ha b hb ab av bv =>
      out ha hb (grow (single hy sv)) fv ab
        (disjoint_insert_right.mpr ⟨(fresh ha).2,av⟩) (disjoint_insert_right.mpr ⟨(fresh hb).2,bv⟩)⟩,?_⟩
    intro h
    obtain ⟨_,u,hu,uv,a,ha,au,av⟩ := mem_nbr.mp h
    obtain ⟨su,fu⟩ := mem_filter.mp hu
    exact hf a _ _ (inside (mem_filter.mp ha).1) (single (by simp [hx,ne]) (grow su))
      (grow (single hy sv)) (mem_filter.mp ha).2 fu fv
      (disjoint_insert_right.mpr ⟨(fresh ha).1,au⟩) (disjoint_insert_right.mpr ⟨(fresh ha).2,av⟩)
      (extend_apart uv (notMem_mono (mem_powersetCard.mp sv).1 hx)
        (notMem_mono (mem_powersetCard.mp su).1 hy) ne)
  have hW : W ⊆ avail T k A := by
    intro w hw
    obtain ⟨sw,fw⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨sw,fun a ha b hb ab aw bw =>
      out ha hb (single (by simp [hx,ne]) (single hy sw)) fw ab ?_ ?_⟩
    · exact disjoint_insert_right.mpr ⟨(fresh ha).1,disjoint_insert_right.mpr ⟨(fresh ha).2,aw⟩⟩
    · exact disjoint_insert_right.mpr ⟨(fresh hb).1,disjoint_insert_right.mpr ⟨(fresh hb).2,bw⟩⟩
  refine ⟨B,hB,?_⟩
  rw [layer_split hx hy ne]
  have r := card_le_card hR
  rw [card_sdiff_of_subset nbr_sub] at r
  have := card_le_card (nbr_sub (U := C) (A := A) (S := B))
  have := card_le_card hW
  change A.card + R.card + (B.card + W.card) + (nbr C A B).card ≤
    A.card + C.card + (avail T k A).card + B.card
  omega

/-- Actual family recovered from a set of left cores. -/
inductive Fill (x y k : ℕ) (T : Edge) (A S : Layer) : Edge → Prop
  | plain {e} : e ∈ A → Fill x y k T A S e
  | left {u} : u ∈ S → Fill x y k T A S (insert x u)
  | right {v} : v ∈ avail T (k+1) A \ nbr (avail T (k+1) A) A S →
      Fill x y k T A S (insert y v)
  | both {w} : w ∈ avail T k A → Fill x y k T A S (insert x (insert y w))

private theorem no_tail_three (size : T.card = 3*(k+1)+2)
    (sub : A ⊆ T.powersetCard (k+2)) {a b c : Edge}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) : False := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (sub ha)
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp (sub hb)
  obtain ⟨sc,cc⟩ := mem_powersetCard.mp (sub hc)
  have z := card_le_card (union_subset (union_subset sa sb) sc)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab] at z
  omega

private theorem heads {e : Edge} (h : Fill x y k T A S e) :
    e ∈ A ∨ x ∈ e ∨ y ∈ e := by
  cases h with
  | plain ha => exact Or.inl ha
  | left _ => simp
  | right _ => simp
  | both _ => simp

theorem fill_free (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2))
    (ok : S ⊆ avail T (k+1) A) :
    Free (Fill x y k T A S) (insert x (insert y T)) (k+2) := by
  let C := avail T (k+1) A
  have two {a b c : Edge} (ha : a ∈ A) (hb : b ∈ A) (hc : Fill x y k T A S c)
      (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) : False := by
    cases hc with
    | plain h => exact no_tail_three size sub ha hb h ab ac bc
    | left h =>
      exact (mem_filter.mp (ok h)).2 a ha b hb ab (disjoint_insert_right.mp ac).2
        (disjoint_insert_right.mp bc).2
    | right h =>
      exact (mem_filter.mp (mem_sdiff.mp h).1).2 a ha b hb ab (disjoint_insert_right.mp ac).2
        (disjoint_insert_right.mp bc).2
    | both h =>
      exact (mem_filter.mp h).2 a ha b hb ab (disjoint_insert_right.mp (disjoint_insert_right.mp ac).2).2
        (disjoint_insert_right.mp (disjoint_insert_right.mp bc).2).2
  have conflict {a u v : Edge} (ha : a ∈ A) (hu : u ∈ S) (hv : v ∈ C \ nbr C A S)
      (au : Disjoint a (insert x u)) (av : Disjoint a (insert y v))
      (uv : Disjoint (insert x u) (insert y v)) : False := by
    obtain ⟨vc,vn⟩ := mem_sdiff.mp hv
    exact vn (mem_nbr.mpr ⟨vc,u,hu,(disjoint_insert_right.mp (disjoint_insert_left.mp uv).2).2,
      a,ha,(disjoint_insert_right.mp au).2,(disjoint_insert_right.mp av).2⟩)
  have one {a b c : Edge} (ha : a ∈ A) (hb : Fill x y k T A S b) (hc : Fill x y k T A S c)
      (ab : Disjoint a b) (ac : Disjoint a c) (bc : Disjoint b c) : False := by
    cases hb with
    | plain h => exact two ha h hc ab ac bc
    | left h =>
      cases hc with
      | plain g => exact two ha g (.left h) ac ab bc.symm
      | right g => exact conflict ha h g ab ac bc
      | _ => simp at bc
    | right h =>
      cases hc with
      | plain g => exact two ha g (.right h) ac ab bc.symm
      | left g => exact conflict ha g h ac ab bc.symm
      | _ => simp [disjoint_insert_left] at bc
    | both h =>
      rcases heads hc with g|g|g
      · exact two ha g (.both h) ac ab bc.symm
      · exact (disjoint_insert_left.mp bc).1 g
      · exact (disjoint_insert_left.mp (disjoint_insert_left.mp bc).2).1 g
  intro a b c _ _ _ fa fb fc ab ac bc
  rcases heads fa with ha|ha
  · exact one ha fb fc ab ac bc
  rcases heads fb with hb|hb
  · exact one hb fa fc ab.symm bc ac
  rcases heads fc with hc|hc
  · exact one hc fa fb ac.symm bc.symm ab
  rw [disjoint_left] at ab ac bc
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    first | exact ab ha hb | exact ac ha hc | exact bc hb hc

theorem fill_tail (hx : x ∉ T) (hy : y ∉ T) (sub : A ⊆ T.powersetCard (k+2)) :
    takeLayer T (k+2) (Fill x y k T A S) = A := by
  ext e
  constructor
  · intro h
    obtain ⟨he,fe⟩ := mem_filter.mp h
    rcases heads fe with h|h|h
    · exact h
    · exact (hx ((mem_powersetCard.mp he).1 h)).elim
    · exact (hy ((mem_powersetCard.mp he).1 h)).elim
  · exact fun h => mem_filter.mpr ⟨sub h,.plain h⟩

theorem fill_lower (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (sub : A ⊆ T.powersetCard (k+2)) (ok : S ⊆ avail T (k+1) A) :
    let C := avail T (k+1) A
    A.card + C.card + (avail T k A).card + S.card ≤
      (takeLayer (insert x (insert y T)) (k+2) (Fill x y k T A S)).card + (nbr C A S).card := by
  let F := Fill x y k T A S
  let C := avail T (k+1) A
  have l : S ⊆ takeLayer T (k+1) (fun u => F (insert x u)) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp (ok h)).1,.left h⟩
  have r : C \ nbr C A S ⊆ takeLayer T (k+1) (fun u => F (insert y u)) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,.right h⟩
  have w : avail T k A ⊆ takeLayer T k (fun u => F (insert x (insert y u))) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,.both h⟩
  have z := card_le_card r
  rw [card_sdiff_of_subset nbr_sub] at z
  have := card_le_card l
  have := card_le_card w
  dsimp only
  rw [layer_split hx hy ne,fill_tail hx hy sub]
  unfold C F at *
  omega

/-- Sharp formulation for a fixed tail, at any proposed bound M. -/
def Expansion (U A : Layer) (base M : ℕ) : Prop :=
  ∀ S ⊆ U, base + S.card ≤ M + (nbr U A S).card

def Bound (T : Edge) (x y k : ℕ) (A : Layer) (M : ℕ) : Prop :=
  ∀ F : Edge → Prop, Free F (insert x (insert y T)) (k+2) → takeLayer T (k+2) F = A →
    (takeLayer (insert x (insert y T)) (k+2) F).card ≤ M

noncomputable def start (T : Edge) (k : ℕ) (A : Layer) :=
  A.card + (avail T (k+1) A).card + (avail T k A).card

theorem bound_iff_expansion (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) (M : ℕ) :
    Bound T x y k A M ↔ Expansion (avail T (k+1) A) A (start T k A) M := by
  constructor
  · intro bound S ok
    have z := bound (Fill x y k T A S) (fill_free size sub ok) (fill_tail hx hy sub)
    have w := fill_lower hx hy ne sub ok
    dsimp only at w
    unfold start
    omega
  · intro exp F hf ha
    obtain ⟨S,hS,h⟩ := upper hx hy ne hf ha
    have := exp S hS
    unfold start at this
    omega

/-- Each left vertex is assigned either a distinct conflicting right
vertex or one of d distinct exceptions. -/
def Assignment (U A : Layer) (d : ℕ) : Prop :=
  ∃ f : ↥U → Edge ⊕ Fin d, Function.Injective f ∧
    ∀ u, f u ∈ (adj U A u.val).disjSum univ

private theorem hall_test (U A : Layer) (d : ℕ) :
    Assignment U A d ↔ ∀ S ⊆ U, S.card ≤ (nbr U A S).card + d := by
  let t := fun u : ↥U => (adj U A u.val).disjSum (univ : Finset (Fin d))
  let e : ↥U ↪ Edge := Function.Embedding.subtype _
  have eq (B : Finset ↥U) (hb : B.Nonempty) :
      B.biUnion t = (nbr U A (B.map e)).disjSum (univ : Finset (Fin d)) := by
    ext z
    cases z with
    | inl v =>
      simp only [t,nbr,mem_biUnion,inl_mem_disjSum,mem_map]
      constructor
      · rintro ⟨u,hu,h⟩
        exact ⟨u.val,⟨u,hu,rfl⟩,h⟩
      · rintro ⟨_,⟨u,hu,rfl⟩,h⟩
        exact ⟨u,hu,h⟩
    | inr j =>
      obtain ⟨u,hu⟩ := hb
      simp only [t,mem_biUnion,inr_mem_disjSum,mem_univ,iff_true]
      exact ⟨u,hu,trivial⟩
  change (∃ f, Function.Injective f ∧ ∀ u, f u ∈ t u) ↔ _
  rw [← all_card_le_biUnion_card_iff_existsInjective' t]
  constructor
  · intro h S hs
    let R := S.subtype (· ∈ U)
    have back : R.map e = S := by
      unfold R e
      rw [subtype_map,filter_eq_self.mpr (fun _ hi => hs hi)]
    have z := h R
    by_cases hr : R.Nonempty
    · rw [eq R hr,back,card_disjSum,card_univ,Fintype.card_fin] at z
      rwa [← card_map (f := e),back] at z
    · rw [← back,card_map,not_nonempty_iff_eq_empty.mp hr,card_empty]
      exact Nat.zero_le _
  · intro h B
    by_cases hb : B.Nonempty
    · rw [eq B hb,card_disjSum,card_univ,Fintype.card_fin]
      have z := h (B.map e) (by
        intro u hu
        obtain ⟨v,_,rfl⟩ := mem_map.mp hu
        exact v.property)
      rwa [card_map] at z
    · rw [not_nonempty_iff_eq_empty.mp hb,card_empty]
      exact Nat.zero_le _

theorem expansion_iff_assignment (U A : Layer) (base M : ℕ) :
    Expansion U A base M ↔ base ≤ M ∧ Assignment U A (M-base) := by
  rw [hall_test]
  constructor
  · intro h
    have z := h ∅ (empty_subset _)
    simp [nbr] at z
    exact ⟨z,fun S hs => by have := h S hs; omega⟩
  · rintro ⟨le,h⟩ S hs
    have := h S hs
    omega

theorem bound_iff_assignment (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (size : T.card = 3*(k+1)+2) (sub : A ⊆ T.powersetCard (k+2)) (M : ℕ) :
    Bound T x y k A M ↔ start T k A ≤ M ∧
      Assignment (avail T (k+1) A) A (M - start T k A) :=
  (bound_iff_expansion hx hy ne size sub M).trans (expansion_iff_assignment _ _ _ _)

end MatchingGap.Hall
