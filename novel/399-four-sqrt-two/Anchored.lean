module

public import Packing

/-!
# Local rigidity of six-contact representations

We orient the other contact pairs using a fixed direction. A triple
through that direction can have an alternate representation of degree
at least four only at an edge lying in a directed triangle with every
other vertex. Such an edge is unique on four or more vertices.
-/

public section
namespace Contact399
open Finset
open scoped Classical

variable {n : ℕ} {C : Finset (W n)} {q : W n} {a b c : Fin n}

/-- A second mask on the same exterior supports the triple and an extra direction. -/
def Extendible (C : Finset (W n)) (q : W n) (a b c : Fin n) : Prop :=
  Valid C q a b c ∧ ∃ r, q ≠ r ∧ Same a b c q r ∧ Valid C r a b c ∧ 4 ≤ (dirs C r).card

theorem Extendible.swap (e : Extendible C q a b c) : Extendible C q a c b := by
  obtain ⟨⟨ab,ac,bc,pa,pb,pc⟩,r,ne,s,⟨_,_,_,ra,rb,rc⟩,big⟩ := e
  exact ⟨⟨ac,ab,bc.symm,pa,pc,pb⟩,r,ne,fun i hi => s i ⟨hi.1,hi.2.2,hi.2.1⟩,
    ⟨ac,ab,bc.symm,ra,rc,rb⟩,big⟩

theorem Extendible.no_twin (e : Extendible C q a b c) (h : Trifferent C) :
    ¬ Twin C q a b c := by
  intro tw
  obtain ⟨⟨ab,ac,bc,t⟩,r,ne,s,v,big⟩ := e
  obtain ⟨A,D,B,E,X,Y,f⟩ := frame_exists h t ab ac bc
  rcases f.alternatives h v.2.2.2 s with eq|o|o
  · exact ne eq
  · have := (small v (f.no_extension h o tw)).2
    omega
  · have := (small v (f.flip.no_extension h o tw)).2
    omega

section Tournament
variable {α : Type} [DecidableEq α] {S : Finset α} {R : α → α → Prop}

/-- A directed edge which forms a cycle with every remaining vertex. -/
def CyclicEdge (S : Finset α) (R : α → α → Prop) (i j : α) : Prop :=
  i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ R i j ∧
    ∀ k ∈ S, k ≠ i → k ≠ j → R k i ∧ ¬ R k j

private theorem fourth (big : 4 ≤ S.card) (i j k : α) :
    ∃ t ∈ S, t ≠ i ∧ t ≠ j ∧ t ≠ k := by
  by_contra! no
  have sub : S ⊆ {i,j,k} := by
    intro t mt
    simp only [mem_insert, mem_singleton]
    by_cases a : t = i
    · exact Or.inl a
    by_cases b : t = j
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (no t mt a b))
  have := card_le_card sub
  have := card_insert_le i ({j,k} : Finset α)
  have := card_insert_le j ({k} : Finset α)
  have := card_singleton k
  omega

private theorem no_chain (big : 4 ≤ S.card) {i j k : α}
    (h : CyclicEdge S R i j) (g : CyclicEdge S R j k) : False := by
  obtain ⟨t,mt,ti,tj,tk⟩ := fourth big i j k
  exact (h.2.2.2.2 t mt ti tj).2 (g.2.2.2.2 t mt tj tk).1

theorem CyclicEdge.unique (big : 4 ≤ S.card)
    (tour : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (R i j ↔ ¬ R j i))
    {i j u v : α} (h : CyclicEdge S R i j) (g : CyclicEdge S R u v) :
    i = u ∧ j = v := by
  have ju : j ≠ u := by rintro rfl; exact no_chain big h g
  have vi : v ≠ i := by rintro rfl; exact no_chain big g h
  obtain ⟨mi,mj,ij,_,hi⟩ := h
  obtain ⟨mu,mv,uv,_,hu⟩ := g
  have iu : i = u := by
    by_contra ne
    exact (tour i mi u mu ne).mp (hu i mi ne vi.symm).1 (hi u mu ne.symm ju.symm).1
  refine ⟨iu,?_⟩
  by_contra ne
  exact (hu j mj ju ne).2 ((tour j mj v mv ne).mpr (hi v mv vi ne.symm).2)

end Tournament

/-- Fix one word at a. At each other direction i take the contact with
one prescribed symbol at a. Orient i toward j when it agrees with that
fixed word at j. Trifference forces a tournament. -/
theorem anchor_orientation (h : Trifferent C) (ha : PairAt C q a) :
    ∃ R : Fin n → Fin n → Prop,
      (∀ i ∈ (dirs C q).erase a, ∀ j ∈ (dirs C q).erase a, i ≠ j → (R i j ↔ ¬ R j i)) ∧
      ∀ i j, Extendible C q a i j → R i j → CyclicEdge ((dirs C q).erase a) R i j := by
  let S := (dirs C q).erase a
  obtain ⟨A,D,hA,hD,ad⟩ := ha
  have pa : PairAt C q a := ⟨A,D,hA,hD,ad⟩
  obtain ⟨s,t,hs,ht,st⟩ : ∃ s t : Fin 3, s ≠ q a ∧ t ≠ q a ∧ s ≠ t := by
    generalize q a = w
    revert w
    decide
  have pick (i : Fin n) : ∃ x y, i ∈ S →
      Touch C q i x ∧ Touch C q i y ∧ x ≠ y ∧ x a = s ∧ y a = t := by
    by_cases mi : i ∈ S
    · obtain ⟨ia,pi⟩ := mem_erase.mp mi
      obtain ⟨x,y,p⟩ := orient (x := fun _ => s) (y := fun _ => t) h
        (mem_dirs.mp pi) pa ia hs ht st
      exact ⟨x,y,fun _ => p⟩
    · exact ⟨A,D,fun m => (mi m).elim⟩
  choose x y good using pick
  let R := fun i j => x i j = A j
  have tour : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (R i j ↔ ¬ R j i) := by
    intro i mi j mj ij
    obtain ⟨ia,pi⟩ := mem_erase.mp mi
    obtain ⟨ja,pj⟩ := mem_erase.mp mj
    obtain ⟨xi,_,_,si,_⟩ := good i mi
    obtain ⟨xj,_,_,sj,_⟩ := good j mj
    have forced (z : W n) (hz : Touch C q a z) : x i j ≠ z j ∨ x j i ≠ z i := by
      obtain ⟨k,r⟩ := h (x i) xi.mem (x j) xj.mem z hz.mem
        (xi.ne xj ij) (xi.ne hz ia) (xj.ne hz ja)
      by_cases ka : k = a
      · subst k; exact False.elim (r.1 (si.trans sj.symm))
      by_cases ki : k = i
      · subst k; exact Or.inr r.2.2
      by_cases kj : k = j
      · subst k; exact Or.inl r.2.1
      exact False.elim (three _ _ _ _ (xi.miss k ki) (xj.miss k kj) (hz.miss k ka) r)
    have alt (l : Fin n) (ml : l ∈ S) (z : Fin 3) (nz : z ≠ q l) :
        z = A l ∨ z = D l := by
      obtain ⟨la,pl⟩ := mem_erase.mp ml
      exact (two _ _ _ _ nz (hA.miss l la) (hD.miss l la)).elim Or.inl
        fun e => Or.inr (e.resolve_right (opposite h hA hD ad (mem_dirs.mp pl) la.symm))
    have p := forced A hA
    have d := forced D hD
    have f := alt j mj _ (xi.miss j ij.symm)
    have g := alt i mi _ (xj.miss i ij)
    unfold R
    grind only
  refine ⟨R,tour,?_⟩
  have diff {i j k} (e : Extendible C q a i j) (mk : k ∈ S) (ki : k ≠ i) (kj : k ≠ j) :
      x k i ≠ x j i := by
    have mj : j ∈ S := mem_erase.mpr ⟨e.1.2.1.symm,mem_dirs.mpr e.1.2.2.2.2.2⟩
    obtain ⟨u,v,uv,us,vt⟩ := good j mj
    obtain ⟨p,r,pr,ps,rt⟩ := good k mk
    intro eq
    exact e.no_twin h (match_pair h e.1.2.2.2.2.1
      ⟨(mem_erase.mp mk).1,ki,kj⟩ e.1.2.2.1.symm u v uv p r pr
      (us.trans ps.symm) (vt.trans rt.symm) eq.symm)
  intro i j e rij
  obtain ⟨ai,aj,ij,_,pi,pj⟩ := e.1
  have mi : i ∈ S := mem_erase.mpr ⟨ai.symm,mem_dirs.mpr pi⟩
  have mj : j ∈ S := mem_erase.mpr ⟨aj.symm,mem_dirs.mpr pj⟩
  refine ⟨mi,mj,ij,rij,?_⟩
  intro k mk ki kj
  have ji : x j i ≠ A i := (tour i mi j mj ij).mp rij
  have kj' := diff e mk ki kj
  have z := two _ _ _ _ ((good k mk).1.miss i ki.symm) ((good j mj).1.miss i ij) (hA.miss i ai.symm)
  exact ⟨(z.resolve_left kj').resolve_right ji,fun u => diff e.swap mk kj ki (u.trans (Eq.symm rij))⟩

/-- At degree at least five, the extendible triples through any one
direction have at most one underlying unordered pair of other directions. -/
theorem unique_anchored (h : Trifferent C) (big : 5 ≤ (dirs C q).card)
    {u v : Fin n} (e : Extendible C q a b c) (f : Extendible C q a u v) :
    (b = u ∧ c = v) ∨ (b = v ∧ c = u) := by
  obtain ⟨R,tour,edge⟩ := anchor_orientation h e.1.2.2.2.1
  have large : 4 ≤ ((dirs C q).erase a).card := by
    rw [card_erase_of_mem (mem_dirs.mpr e.1.2.2.2.1)]
    omega
  have reverse {i j} (g : Extendible C q a i j) (z : ¬ R i j) : R j i := by
    obtain ⟨ai,aj,ij,_,pi,pj⟩ := g.1
    exact (tour j (mem_erase.mpr ⟨aj.symm,mem_dirs.mpr pj⟩)
      i (mem_erase.mpr ⟨ai.symm,mem_dirs.mpr pi⟩) ij.symm).mpr z
  by_cases p : R b c
  · by_cases t : R u v
    · exact Or.inl (CyclicEdge.unique large tour (edge _ _ e p) (edge _ _ f t))
    · exact Or.inr (CyclicEdge.unique large tour (edge _ _ e p) (edge _ _ f.swap (reverse f t)))
  · by_cases t : R u v
    · exact Or.inr (CyclicEdge.unique large tour (edge _ _ e.swap (reverse e p)) (edge _ _ f t)).symm
    · exact Or.inl (CyclicEdge.unique large tour (edge _ _ e.swap (reverse e p))
        (edge _ _ f.swap (reverse f t))).symm

end Contact399
