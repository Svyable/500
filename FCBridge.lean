module
public import Mathlib
public import Seventeen

@[expose] public section
namespace SimpleGraph
open scoped Classical in
/-- FC utility: the 3-cliques containing the unordered edge. -/
noncomputable def trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)
end SimpleGraph

open Finset SimpleGraph
namespace Erdos80

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

noncomputable def bookNumber : ℕ :=
  G.edgeFinset.sup fun e => #(G.trianglesContaining e)

def EveryEdgeInTriangle : Prop :=
  ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty

def Admissible (c : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  c * (n : ℝ) ^ 2 ≤ #G.edgeFinset ∧ EveryEdgeInTriangle G

open Classical in
noncomputable def f (c : ℝ) (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m}

end Erdos80


open scoped BigOperators
open Erdos600
namespace FCQuarter
open Classical

/-- The FC triangle finset and the list packet count exactly the same
third vertices of an edge. -/
noncomputable def pages {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : Finset V :=
  Finset.univ.filter (fun z => G.Adj x z ∧ G.Adj y z)

theorem pages_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (x y z : V) :
    z ∈ pages G x y ↔ G.Adj x z ∧ G.Adj y z := by
  classical
  simp [pages]

theorem triangles_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V} (h : G.Adj x y) :
    (G.trianglesContaining s(x,y)).card = (pages G x y).card := by
  classical
  have hxy : x≠y := G.ne_of_adj h
  symm
  apply Finset.card_bij (fun z _ => ({x,y,z} : Finset V))
  · intro z hz
    obtain ⟨hxz,hyz⟩ := (pages_mem G x y z).mp hz
    have hxzn := G.ne_of_adj hxz
    have hyzn := G.ne_of_adj hyz
    rw [SimpleGraph.trianglesContaining,Finset.mem_filter,SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff,Sym2.toFinset_mk_eq]
    refine ⟨⟨?_,by simp [hxy,hxzn,hyzn]⟩,?_⟩
    · rw [SimpleGraph.isClique_iff]
      intro a ha b hb ne
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
        first | exact False.elim (ne rfl) | exact h | exact G.adj_symm h |
          exact hxz | exact G.adj_symm hxz | exact hyz | exact G.adj_symm hyz
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp
  · intro z hz w hw eq
    obtain ⟨a,b⟩ := (pages_mem G x y z).mp hz
    have zx := (G.ne_of_adj a).symm
    have zy := (G.ne_of_adj b).symm
    have m : z ∈ ({x,y,w} : Finset V) := by rw [←eq]; simp
    simpa [zx,zy] using m
  · intro t ht
    rw [SimpleGraph.trianglesContaining,Finset.mem_filter,SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff,Sym2.toFinset_mk_eq] at ht
    obtain ⟨⟨cl,card⟩,sub⟩ := ht
    have hx : x∈t := sub (by simp)
    have hy : y∈t := sub (by simp)
    have ex : ∃ z∈t, z≠x ∧ z≠y := by
      by_contra! no
      have hh : t⊆({x,y}:Finset V) := by
        intro z hz
        have a := no z hz
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_cases e : z=x
        · exact Or.inl e
        · exact Or.inr (a e)
      have le := Finset.card_le_card hh
      simp [hxy,card] at le
    obtain ⟨z,hz,zx,zy⟩ := ex
    have a : G.Adj x z := cl (show x ∈ (↑t : Set V) from hx) (show z ∈ (↑t : Set V) from hz) zx.symm
    have b : G.Adj y z := cl (show y ∈ (↑t : Set V) from hy) (show z ∈ (↑t : Set V) from hz) zy.symm
    refine ⟨z,(pages_mem G x y z).mpr ⟨a,b⟩,?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    simp [hxy,zx.symm,zy.symm,card]

theorem toFinset_univ {V : Type} [Fintype V] [DecidableEq V] (L : List V)
    (all : ∀ x, x ∈ L) : L.toFinset=Finset.univ := by
  ext x
  simp [all x]

theorem count_filter {V : Type} [Fintype V] [DecidableEq V] (L : List V)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (p : V → Prop) [DecidablePred p] :
    L.countP (fun x => decide (p x)) = (Finset.univ.filter p).card := by
  rw [←toFinset_univ L all]
  exact (nd.card_eq_countP (P := p)).symm

theorem count_filter_classical {V : Type} [Fintype V] [DecidableEq V] (L : List V)
    (nd : L.Nodup) (all : ∀ x, x ∈ L) (p : V → Prop) [DecidablePred p] :
    L.countP (fun x => @decide (p x) (Classical.propDecidable (p x))) = (Finset.univ.filter p).card := by
  have eq : (fun x => @decide (p x) (Classical.propDecidable (p x))) = (fun x => decide (p x)) := by
    funext x
    by_cases h : p x <;> simp [h]
  rw [eq]
  exact count_filter L nd all p

theorem pages_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : List V) (nd : L.Nodup) (all : ∀ x, x ∈ L) (x y : V) :
    Erdos600.Lower.pg G.Adj L x y = (pages G x y).card := by
  classical
  unfold Erdos600.Lower.pg Erdos600.Lower.cnt Erdos600.Page pages
  exact count_filter_classical L nd all (fun z => G.Adj x z ∧ G.Adj y z)

theorem degree_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) (nd : L.Nodup) (all : ∀ x, x ∈ L) (x : V) :
    Erdos600.deg G.Adj L x = G.degree x := by
  classical
  rw [←SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  unfold Erdos600.deg
  exact count_filter_classical L nd all (fun z => G.Adj x z)

theorem arcs_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) (nd : L.Nodup) (all : ∀ x, x ∈ L) :
    Erdos600.arcs G.Adj L=2*G.edgeFinset.card := by
  classical
  have hh : Erdos600.deg G.Adj L = (fun x : V => G.degree x) := funext (degree_count G L nd all)
  unfold Erdos600.arcs
  rw [hh,←List.sum_toFinset _ nd,toFinset_univ L all,G.sum_degrees_eq_twice_card_edges]

theorem book_iff_pages {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : List V) (nd : L.Nodup) (all : ∀ x, x ∈ L) (x y : V) (b : ℕ) :
    Erdos600.Book G.Adj b x y ↔ 0<(pages G x y).card ∧ (pages G x y).card≤b := by
  classical
  constructor
  · rintro ⟨⟨z,hz⟩,T,le,sub⟩
    have pos : 0<(pages G x y).card := Finset.card_pos.mpr ⟨z,(pages_mem G x y z).mpr hz⟩
    have c := Erdos600.Lower.cover L T nd (fun z _ => sub z)
    change Erdos600.Lower.pg G.Adj L x y≤T.length at c
    rw [pages_count G L nd all] at c
    exact ⟨pos,c.trans le⟩
  · intro h
    obtain ⟨z,hz⟩ := Finset.card_pos.mp h.1
    refine ⟨⟨z,(pages_mem G x y z).mp hz⟩,(pages G x y).toList,?_,?_⟩
    · simpa using h.2
    intro w hw
    simpa using (pages_mem G x y w).mpr hw

theorem cap_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) (nd : L.Nodup) (all : ∀ x, x ∈ L) (b : ℕ) :
    (∀ x y, G.Adj x y → Erdos600.Book G.Adj b x y) ↔
      Erdos80.EveryEdgeInTriangle G ∧ Erdos80.bookNumber G≤b := by
  classical
  constructor
  · intro h
    constructor
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have ad : G.Adj x y := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
        have p := ((book_iff_pages G L nd all x y b).mp (h x y ad)).1
        exact Finset.card_pos.mp (by simpa [triangles_card G ad] using p)
    · unfold Erdos80.bookNumber
      apply Finset.sup_le
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have ad : G.Adj x y := (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he)
        rw [triangles_card G ad]
        exact ((book_iff_pages G L nd all x y b).mp (h x y ad)).2
  · rintro ⟨cover,cap⟩ x y ad
    have he : s(x,y) ∈ G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr ad)
    have pos := Finset.card_pos.mpr (cover _ he)
    have le : (G.trianglesContaining s(x,y)).card≤b :=
      (Finset.le_sup (f := fun e => (G.trianglesContaining e).card) he).trans cap
    rw [triangles_card G ad] at pos le
    exact (book_iff_pages G L nd all x y b).mpr ⟨pos,le⟩

/-- A graph on Fin n produces the original finite-list packet with an
identical edge count and cap. -/
theorem realized_of_graph {n b : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : Erdos80.EveryEdgeInTriangle G) (cap : Erdos80.bookNumber G≤b) :
    Erdos600.Realized n (b+1) (2*G.edgeFinset.card) := by
  classical
  let L : List (Fin n) := Finset.univ.toList
  have nd : L.Nodup := Finset.nodup_toList _
  have all (x : Fin n) : x∈L := by simp [L]
  have len : L.length=n := by simp [L]
  have books := (cap_iff G L nd all b).mpr ⟨h,cap⟩
  refine ⟨Fin n,L,G.Adj,len,nd,all, (fun x => G.loopless.irrefl x), (fun h => G.adj_symm h),?_,?_⟩
  · intro x y e
    simpa using books x y e
  exact arcs_eq G L nd all

/-- Conversely every packet graph can be relabeled on Fin n. No restriction
to a particular witness construction is introduced. -/
theorem graph_of_realized {n b m : ℕ} (gr : Erdos600.Realized n (b+1) m) :
    ∃ G : SimpleGraph (Fin n), Erdos80.EveryEdgeInTriangle G ∧
      Erdos80.bookNumber G≤b ∧ 2*G.edgeFinset.card=m := by
  classical
  obtain ⟨V,L,R,len,nd,all,irr,sym,old,arcs⟩ := gr
  let : Fintype V := Fintype.ofList L all
  have card : Fintype.card V=n := by
    rw [←Finset.card_univ,←toFinset_univ L all,List.toFinset_card_of_nodup nd,len]
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq card
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y => R (e.symm x) (e.symm y)
      symm := ⟨fun a b h => sym h⟩
      loopless := ⟨fun a => irr _⟩ }
  let L' := L.map e
  have nd' : L'.Nodup := nd.map e.injective
  have all' (x : Fin n) : x∈L' := List.mem_map.mpr ⟨e.symm x,all _,e.apply_symm_apply _⟩
  have old' (x y : Fin n) (a : G.Adj x y) : Erdos600.Book G.Adj b x y := by
    obtain ⟨⟨z,hz⟩,T,hT,sub⟩ := old (e.symm x) (e.symm y) a
    refine ⟨⟨e z,?_⟩,T.map e,?_,?_⟩
    · simpa [G,Erdos600.Page] using hz
    · simpa using hT
    intro w hw
    exact List.mem_map.mpr ⟨e.symm w,sub _ (by simpa [G,Erdos600.Page] using hw),e.apply_symm_apply _⟩
  have cap := (cap_iff G L' nd' all' b).mp old'
  have ae := arcs_eq G L' nd' all'
  have same : Erdos600.arcs G.Adj L'=Erdos600.arcs R L := by
    unfold Erdos600.arcs Erdos600.deg
    simp [L',G,List.map_map,List.countP_map,Function.comp_def]
  exact ⟨G,cap.1,cap.2,by rw [←ae,same,arcs]⟩

/-- Transport the certified least-level theorem to the exact FC sInf
over triangle-covered SimpleGraphs at real density 1/4. -/
theorem fc_of_leastLevel {n b : ℕ} (hb : 2≤b)
    (lev : Erdos600.LeastLevel 1 4 n (b+1)) : Erdos80.f (1/4) n=b := by
  classical
  obtain ⟨G,cov,cap,ar⟩ := graph_of_realized (Erdos600.maximum_A (b+1) n).1
  have den : (1/4:ℝ)*(n:ℝ)^2≤G.edgeFinset.card := by
    have p := lev.2.1
    rw [←ar,Nat.mul_assoc (2*1)] at p
    have q : n*n≤4*G.edgeFinset.card := by omega
    have hq : (n:ℝ)*(n:ℝ)≤4*(G.edgeFinset.card:ℝ) := by exact_mod_cast q
    nlinarith
  have adm : Erdos80.Admissible (1/4) G := ⟨den,cov⟩
  have admissible : {m : ℕ | ∃ G : SimpleGraph (Fin n),
      Erdos80.Admissible (1/4) G ∧ Erdos80.bookNumber G=m}.Nonempty :=
    ⟨Erdos80.bookNumber G,G,adm,rfl⟩
  apply le_antisymm
  · change sInf {m : ℕ | ∃ H : SimpleGraph (Fin n), Erdos80.Admissible (1/4) H ∧ Erdos80.bookNumber H=m}≤b
    exact (Nat.sInf_le (s := {m : ℕ | ∃ H : SimpleGraph (Fin n), Erdos80.Admissible (1/4) H ∧ Erdos80.bookNumber H=m}) ⟨G,adm,rfl⟩).trans cap
  have every (H : SimpleGraph (Fin n)) (ha : Erdos80.Admissible (1/4) H) :
      b≤Erdos80.bookNumber H := by
    by_contra! bad
    let c := max 1 (Erdos80.bookNumber H)
    have gr := realized_of_graph H ha.2 (show Erdos80.bookNumber H≤c by exact Nat.le_max_right _ _)
    have top := (Erdos600.maximum_A (c+1) n).2 _ gr
    have density : n*n≤4*H.edgeFinset.card := by
      have hh := ha.1
      have zz : (n:ℝ)^2≤4*(H.edgeFinset.card:ℝ) := by linarith
      exact_mod_cast (show (n:ℝ)*(n:ℝ)≤4*(H.edgeFinset.card:ℝ) by simpa [pow_two] using zz)
    have hh : 2*1*n*n≤4*Erdos600.A (c+1) n := by rw [Nat.mul_assoc (2*1)]; omega
    have min := lev.2.2 (c+1) (by unfold c; omega) hh
    unfold c at min
    omega
  obtain ⟨H,hH,eq⟩ := (Nat.sInf_mem admissible)
  change b ≤ sInf {m : ℕ | ∃ H : SimpleGraph (Fin n), Erdos80.Admissible (1/4) H ∧ Erdos80.bookNumber H=m}
  rw [←eq]
  exact every H hH
end FCQuarter
