import Repeat

/-! Split one word, prescribing the exact rainbow set of each resulting triple. -/
namespace ProofAtlas500.Trifference
open Finset
variable {n : ℕ} (D : Finset (Fin n))

noncomputable def outside : ↥(Dᶜ : Finset (Fin n)) ≃ Fin (n - D.card) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def project (z : Word n) : Word (n - D.card) :=
  fun i => z ((outside D).symm i).val

noncomputable def glue (u : Word (n - D.card)) (a : Word n) : Word n :=
  fun i => if h : i ∈ D then a i else u (outside D ⟨i,mem_compl.mpr h⟩)

@[simp] theorem project_glue (u : Word (n - D.card)) (a : Word n) :
    project D (glue D u a) = u := by
  funext i
  have h := mem_compl.mp ((outside D).symm i).property
  simp [project,glue,h]

theorem project_distance (x y : Word n) :
    (supp (project D x) (project D y)).card ≤ (supp x y).card := by
  apply card_le_card_of_injOn (fun i => ((outside D).symm i).val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact (outside D).symm.injective (Subtype.ext h)

private theorem triple {A : Finset (Word (n-D.card))} (hc : Trifferent A)
    {x y z : Word n} (hx : project D x ∈ A) (hy : project D y ∈ A)
    (hz : project D z ∈ A) (a : project D x ≠ project D y)
    (b : project D x ≠ project D z) (c : project D y ≠ project D z) :
    ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i := by
  obtain ⟨i,hi⟩ := hc _ hx _ hy _ hz a b c
  exact ⟨((outside D).symm i).val,hi⟩

private theorem add_pair {Z : Finset (Word n)} {A : Finset (Word (n-D.card))}
    {p : Word (n-D.card)} {x y : Word n} (hc : Trifferent A) (hp : p ∈ A)
    (hx : project D x = p) (hy : project D y = p)
    (hz : ∀ z ∈ Z, project D z ∈ A.erase p)
    (hinj : Set.InjOn (project D) ↑Z)
    (hr : ∀ z ∈ Z, (rain x y z).Nonempty) :
    Trifferent (insert x (insert y Z)) := by
  have hh (a b c : Word n) (ha : a ∈ Z) (hb : b ∈ Z) (hne : a ≠ b)
      (h : project D c = p ∨ c ∈ Z) (h1 : c ≠ a) (h2 : c ≠ b) :
      ∃ i, c i ≠ a i ∧ c i ≠ b i ∧ a i ≠ b i := by
    have aux (u) (hu : u ∈ Z) (hn : c ≠ u) : project D c ≠ project D u := by
      rcases h with e|e
      · rw [e]; exact Ne.symm (mem_erase.mp (hz u hu)).1
      exact fun g => hn (hinj e hu g)
    have hc' : project D c ∈ A := h.elim (fun e => e.symm ▸ hp)
      (fun e => (mem_erase.mp (hz c e)).2)
    exact triple D hc hc' (mem_erase.mp (hz a ha)).2 (mem_erase.mp (hz b hb)).2
      (aux a ha h1) (aux b hb h2) (fun e => hne (hinj ha hb e))
  have pair (z) (h : z ∈ Z) : ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i := by
    obtain ⟨i,hi⟩ := hr z h
    exact ⟨i,(mem_filter.mp hi).2⟩
  have swap (a b c : Word n) (h : ∃ i, a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i) :
      ∃ i, b i ≠ a i ∧ b i ≠ c i ∧ a i ≠ c i := by
    obtain ⟨i,g,h,j⟩ := h
    exact ⟨i,Ne.symm g,j,h⟩
  have rot (a b c : Word n) (h : ∃ i, a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i) :
      ∃ i, c i ≠ a i ∧ c i ≠ b i ∧ a i ≠ b i := by
    obtain ⟨i,g,h,j⟩ := h
    exact ⟨i,Ne.symm h,Ne.symm j,g⟩
  have side (a b : Word n) (h : project D a = p)
      (g : ∀ z ∈ Z, ∃ i, a i ≠ b i ∧ a i ≠ z i ∧ b i ≠ z i)
      (v w) (hv : v = b ∨ v ∈ Z) (hw : w = b ∨ w ∈ Z)
      (e : a ≠ v) (f : a ≠ w) (j : v ≠ w) :
      ∃ i, a i ≠ v i ∧ a i ≠ w i ∧ v i ≠ w i := by
    rcases hv with rfl|hv <;> rcases hw with rfl|hw
    · contradiction
    · exact g w hw
    · exact swap _ _ _ (rot _ _ _ (g v hv))
    exact hh v w a hv hw j (.inl h) e f
  intro a ha b hb c hc' ab ac bc
  simp only [mem_insert] at ha hb hc'
  have atX (v w) (hv : v = x ∨ v = y ∨ v ∈ Z) (hw : w = x ∨ w = y ∨ w ∈ Z)
      (e : x ≠ v) (f : x ≠ w) := side x y hx pair v w
        (hv.resolve_left (Ne.symm e)) (hw.resolve_left (Ne.symm f)) e f
  rcases ha with rfl|ha
  · exact atX b c hb hc' ab ac bc
  rcases hb with rfl|hb
  · exact swap _ _ _ (atX a c (.inr ha) hc' (Ne.symm ab) bc ac)
  rcases hc' with rfl|hc'
  · exact rot _ _ _ (rot _ _ _ (atX a b (.inr ha) (.inr hb) (Ne.symm ac) (Ne.symm bc) ab))
  rcases ha with rfl|ha
  · exact side _ x hy (fun z h => swap _ _ _ (pair z h)) b c (.inr (hb.resolve_left
      (Ne.symm ab))) (.inr (hc'.resolve_left (Ne.symm ac))) ab ac bc
  rcases hb with rfl|hb
  · exact swap _ _ _ (hh a c _ ha (hc'.resolve_left (Ne.symm bc)) ac (.inl hy) (Ne.symm ab) bc)
  exact rot _ _ _ (rot _ _ _ (hh a b c ha hb ab (hc'.imp_left (fun e : c = y => e.symm ▸ hy))
    (Ne.symm ac) (Ne.symm bc)))

/-- All nonempty rainbow sets on D can be prescribed independently.
Distances in the original coordinates survive. -/
theorem split_word {A : Finset (Word (n-D.card))} (hc : Trifferent A)
    {p : Word (n-D.card)} (hp : p ∈ A)
    (P : Word (n-D.card) → Finset (Fin n))
    (hD : D.Nonempty) (hP : ∀ u ∈ A.erase p, (P u).Nonempty ∧ P u ⊆ D) :
    ∃ (C : Finset (Word n)) (x y : Word n), Trifferent C ∧ C.card = A.card + 1 ∧
      x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ supp x y = D ∧
      (∀ T, multiplicity C x y T = ((A.erase p).filter fun u => P u = T).card) ∧
      ∀ r, Separated A r → r < D.card → Separated C r := by
  let x := glue D p (fun _ => 0)
  let y := glue D p (fun _ => 1)
  let f := fun u => glue D u (fun i => if i ∈ P u then 2 else 0)
  let Z := (A.erase p).image f
  let C := insert x (insert y Z)
  have hx : project D x = p := project_glue ..
  have hy : project D y = p := project_glue ..
  have hf (u) : project D (f u) = u := project_glue ..
  have inj : Function.Injective f := Function.LeftInverse.injective hf
  have hZ (z) (hz : z ∈ Z) : project D z ∈ A.erase p := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rwa [hf]
  have hI : Set.InjOn (project D) ↑Z := by
    intro a ha b hb h
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    rw [hf,hf] at h
    rw [h]
  have hd : supp x y = D := by
    ext i
    by_cases hi : i ∈ D <;> simp [supp,x,y,glue,hi]
  have ne : x ≠ y := by
    obtain ⟨i,hi⟩ := hD
    rw [← hd] at hi
    exact fun e => (mem_filter.mp hi).2 (congrFun e i)
  have nx : x ∉ Z := fun h => (mem_erase.mp (hZ x h)).1 hx
  have ny : y ∉ Z := fun h => (mem_erase.mp (hZ y h)).1 hy
  have rainP (u) (hu : u ∈ A.erase p) : rain x y (f u) = P u := by
    ext i
    by_cases hi : i ∈ D
    · by_cases g : i ∈ P u <;> simp [rain,x,y,f,glue,hi,g]
    have g : i ∉ P u := fun h => hi ((hP u hu).2 h)
    simp [rain,x,y,f,glue,hi,g]
  have hr (z) (hz : z ∈ Z) : (rain x y z).Nonempty := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rw [rainP u hu]
    exact (hP u hu).1
  refine ⟨C,x,y,add_pair D hc hp hx hy hZ hI hr,?_,mem_insert_self ..,
    mem_insert_of_mem (mem_insert_self ..),ne,hd,?_,?_⟩
  · unfold C
    rw [card_insert_of_notMem (by simp [ne,nx]),card_insert_of_notMem ny]
    unfold Z
    rw [card_image_of_injective _ inj,card_erase_add_one hp]
  · intro T
    have e : (C.erase x).erase y = Z := by
      unfold C
      rw [erase_insert (by simp [ne,nx]),erase_insert ny]
    rw [multiplicity,e,← card_image_of_injective _ inj]
    congr 1
    ext z
    constructor
    · intro h
      obtain ⟨hz,he⟩ := mem_filter.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,(rainP u hu).symm.trans he⟩,rfl⟩
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_image_of_mem f hu,(rainP u hu).trans he⟩
  · intro r hs hk a ha b hb hab
    have casesC (v) (hv : v ∈ C) : project D v ∈ A ∧
        ((v = x ∨ v = y) ∧ project D v = p ∨ v ∈ Z ∧ project D v ≠ p) := by
      simp only [C,mem_insert] at hv
      rcases hv with rfl|rfl|h
      · exact ⟨hx.symm ▸ hp,.inl ⟨.inl rfl,hx⟩⟩
      · exact ⟨hy.symm ▸ hp,.inl ⟨.inr rfl,hy⟩⟩
      exact ⟨(mem_erase.mp (hZ v h)).2,.inr ⟨h,(mem_erase.mp (hZ v h)).1⟩⟩
    obtain ⟨ha,ea⟩ := casesC a ha
    obtain ⟨hb,eb⟩ := casesC b hb
    by_cases e : project D a = project D b
    · have es : supp y x = D := by rw [← hd]; ext; simp [supp,ne_comm]
      rcases ea with ⟨h,g⟩|⟨h,g⟩ <;> rcases eb with ⟨j,l⟩|⟨j,l⟩
      · rcases h with rfl|rfl <;> rcases j with rfl|rfl <;> first | contradiction | rwa [hd] | rwa [es]
      · exact False.elim (l (e.symm.trans g))
      · exact False.elim (g (e.trans l))
      exact False.elim (hab (hI h j e))
    exact (hs _ ha _ hb e).trans_le (project_distance D a b)

#print axioms split_word
end ProofAtlas500.Trifference
