import Repeat

/-! Distance alone does not cap multiplicities. Two distinguished words
have the same singleton rainbow set with 3^13 - 1 different third words. -/
namespace ProofAtlas500.Trifference.Example400
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev I := Fin 13
abbrev Msg := I → Fin 3
abbrev Edge := {p : I × I // p.1 < p.2}
abbrev Pos := (Edge × Fin 4) ⊕ (Fin 28 ⊕ Fin 60)
private theorem edges : Fintype.card Edge = 78 := by
  rw [Fintype.card_subtype]
  decide +kernel

noncomputable def idx : Pos ≃ Fin 400 :=
  Fintype.equivFinOfCardEq (by simp [Pos,Fintype.card_prod,edges])

def part (x : Msg) (e : Edge) := (x e.val.1,x e.val.2)
def block (a : Fin 3 × Fin 3) (j : Fin 4) : Fin 3 :=
  match j.val with
  | 0 => a.1
  | 1 => a.2
  | 2 => a.1+a.2
  | _ => a.1+2*a.2

private theorem bdist : ∀ a b : Fin 3 × Fin 3, a ≠ b →
    3 ≤ ∑ j : Fin 4, if block a j ≠ block b j then 1 else (0:ℕ) := by decide +kernel

private theorem brain : ∀ a b c : Fin 3 × Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∃ j : Fin 4, block a j ≠ block b j ∧ block a j ≠ block c j ∧
      block b j ≠ block c j := by decide +kernel

def incident (i : I) (e : Edge) : Prop := i = e.val.1 ∨ i = e.val.2
instance (i : I) (e : Edge) : Decidable (incident i e) := by unfold incident; infer_instance

private theorem degree : ∀ i : I, (univ.filter (incident i)).card = 12 := by decide +kernel

private theorem meet (i j : I) (h : i ≠ j) :
    ((univ.filter (incident i)) ∩ (univ.filter (incident j))).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  simp only [mem_inter,mem_filter,incident] at he hf
  have := e.property
  have := f.property
  apply Subtype.ext
  apply Prod.ext <;> grind

private theorem edge_for (i j : I) : ∃ e : Edge, incident i e ∧ incident j e := by
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨⟨(i,j),h⟩,Or.inl rfl,Or.inr rfl⟩
  · subst j
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (univ.filter (incident i)).card by rw [degree]; decide)
    exact ⟨e,(mem_filter.mp he).2,(mem_filter.mp he).2⟩
  · exact ⟨⟨(j,i),h⟩,Or.inr rfl,Or.inl rfl⟩

private theorem project {x y : Msg} {i : I} {e : Edge}
    (hi : incident i e) (hne : x i ≠ y i) : part x e ≠ part y e := by
  intro he
  rcases hi with rfl | rfl
  · exact hne (congrArg Prod.fst he)
  · exact hne (congrArg Prod.snd he)

private theorem split3 (x y z : Msg) (h : x ≠ y) (g : x ≠ z) (k : y ≠ z) :
    ∃ e, part x e ≠ part y e ∧ part x e ≠ part z e ∧ part y e ≠ part z e := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  by_cases hx : x i = z i
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp g
    obtain ⟨e,a,b⟩ := edge_for i j
    exact ⟨e,project a hi,project b hj,project a (by grind)⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp k
    obtain ⟨e,a,b⟩ := edge_for i j
    exact ⟨e,project a hi,project a hx,project b hj⟩

def checkSum (x : Msg) := ∑ i, x i
def changed (x y : Msg) := univ.filter fun e => part x e ≠ part y e

private theorem differ (x y : Msg) (h : x ≠ y) :
    19 ≤ (changed x y).card ∨ (12 ≤ (changed x y).card ∧ checkSum x ≠ checkSum y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have sub (a) (ha : x a ≠ y a) : univ.filter (incident a) ⊆ changed x y :=
    fun e he => mem_filter.mpr ⟨mem_univ _,project (mem_filter.mp he).2 ha⟩
  by_cases ex : ∃ j, i ≠ j ∧ x j ≠ y j
  · obtain ⟨j,ne,hj⟩ := ex
    have hu := card_le_card (union_subset (sub i hi) (sub j hj))
    have hm := meet i j ne
    have he := card_union_add_card_inter (univ.filter (incident i)) (univ.filter (incident j))
    rw [degree,degree] at he
    left; omega
  · refine Or.inr ⟨(degree i).symm.le.trans (card_le_card (sub i hi)),?_⟩
    have he : ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j := by
      exact sum_congr rfl fun j hj => by
        by_contra ne
        exact ex ⟨j,Ne.symm (mem_erase.mp hj).1,ne⟩
    unfold checkSum
    rw [← sum_erase_add _ x (mem_univ i),← sum_erase_add _ y (mem_univ i),he]
    exact fun e => hi (add_left_cancel e)

def msg : Option Msg → Msg := fun m => m.getD 0

def symbol (a : Option Msg) : Pos → Fin 3
  | .inl (e,j) => block (part (msg a) e) j
  | .inr (.inl _) => checkSum (msg a)
  | .inr (.inr j) => if a = none then 1 else if msg a ≠ 0 ∧ j = 0 then 2 else 0

noncomputable def word (a : Option Msg) : Word 400 := symbol a ∘ idx.symm

theorem read (a : Option Msg) (p : Pos) : word a (idx p) = symbol a p := by simp [word]

private theorem dist (a b : Option Msg) (h : a ≠ b) :
    56 < (supp (word a) (word b)).card := by
  unfold supp
  rw [card_filter,← Equiv.sum_comp idx,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  simp only [read,symbol]
  by_cases e : msg a = msg b
  · have he : (a = none ∧ b = some 0) ∨ (b = none ∧ a = some 0) := by
      cases a <;> cases b <;> simp_all [msg]
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [msg]
  have hb : (changed (msg a) (msg b)).card * 3 ≤
      ∑ e : Edge, ∑ j : Fin 4, if block (part (msg a) e) j ≠ block (part (msg b) e) j
        then 1 else (0:ℕ) := by
    rw [← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (changed (msg a) (msg b))))
    exact sum_le_sum fun i hi => bdist _ _ (mem_filter.mp hi).2
  rcases differ _ _ e with u | ⟨u,v⟩
  · omega
  · simp only [ite_eq_left v,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega

private noncomputable def mark : Fin 400 := idx (.inr (.inr 0))

private theorem dup (a b c : Option Msg) (h : a ≠ b) (g : a ≠ c) (k : b ≠ c)
    (e : msg a = msg b) :
    word a mark ≠ word b mark ∧ word a mark ≠ word c mark ∧ word b mark ≠ word c mark := by
  unfold mark
  rw [read,read,read]
  cases a <;> cases b <;> cases c <;> simp_all [symbol,msg] <;> grind

private theorem separate (a b c : Option Msg) (h : a ≠ b) (g : a ≠ c) (k : b ≠ c) :
    ∃ i, word a i ≠ word b i ∧ word a i ≠ word c i ∧ word b i ≠ word c i := by
  by_cases e : msg a = msg b
  · exact ⟨mark,dup a b c h g k e⟩
  by_cases f : msg a = msg c
  · have := dup a c b g h k.symm f
    exact ⟨mark,this.2.1,this.1,this.2.2.symm⟩
  by_cases r : msg b = msg c
  · have := dup b c a k h.symm g.symm r
    exact ⟨mark,this.2.1.symm,this.2.2.symm,this.1⟩
  obtain ⟨p,hab,hac,hbc⟩ := split3 _ _ _ e f r
  obtain ⟨j,hj⟩ := brain _ _ _ hab hac hbc
  refine ⟨idx (.inl (p,j)),?_⟩
  rw [read,read,read]
  exact hj

noncomputable def code := univ.image word

private theorem injective : Function.Injective word := by
  intro a b h
  by_contra ne
  have := dist a b ne
  simp [h,supp] at this

private theorem exactRain (m : Msg) (hm : m ≠ 0) :
    rain (word none) (word (some 0)) (word (some m)) = {mark} := by
  ext i
  obtain ⟨p,rfl⟩ := idx.surjective i
  simp only [rain,mem_filter,mem_univ,true_and,read,mem_singleton,mark,idx.injective.eq_iff]
  rcases p with ⟨e,j⟩ | j | j
  · simp [symbol,msg]
  · simp [symbol,msg]
  · by_cases hj : j = 0 <;> simp [symbol,msg,hm,hj]

theorem witness : ∃ C : Finset (Word 400), Trifferent C ∧ far 400 C ∧
    C.card = 1594324 ∧ ¬fewRepeats 400 C ∧
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∃ i, 1594322 ≤ multiplicity C x y {i} := by
  have hw (a) : word a ∈ code := mem_image_of_mem _ (mem_univ a)
  have ne : word none ≠ word (some 0) := injective.ne (by simp)
  have count : 1594322 ≤ multiplicity code (word none) (word (some 0)) {mark} := by
    let A := (univ : Finset Msg).erase 0
    have size : A.card = 1594322 := by
      simp [A,card_erase_of_mem,Msg,I]
    rw [← size]
    apply card_le_card_of_injOn (fun m => word (some m))
    · intro m hm
      have hne := (mem_erase.mp hm).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨injective.ne (by simpa using hne),
        mem_erase.mpr ⟨injective.ne (by simp),hw _⟩⟩,exactRain m hne⟩
    · exact fun _ _ _ _ h => Option.some.inj (injective h)
  refine ⟨code,?_,?_,?_,?_,word none,hw _,word (some 0),hw _,ne,mark,count⟩
  · intro x hx y hy z hz hab hac hbc
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    exact separate a b c (mt (congrArg word) hab) (mt (congrArg word) hac)
      (mt (congrArg word) hbc)
  · intro x hx y hy h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact dist a b (mt (congrArg word) h)
  · rw [code,card_image_of_injective _ injective,card_univ]
    simp [Msg,I]
  · intro h
    have hu := h _ (hw none) _ (hw (some 0)) ne {mark} (singleton_nonempty _) (by simp)
    exact (by decide : ¬(1594322 ≤ 2^(400/25))) (count.trans hu)

#print axioms witness
end ProofAtlas500.Trifference.Example400
