/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Actual graph demand necessity from short walks starting on the nine-cycle.
-/
import CycleNineM9T4Graph
import C9Loss4ReachComplete
namespace C9NineFourKey
open C9Loss4
def demandOK (g : Graph) : Bool :=
  let rs := (List.range 18).map fun u=>reach g (bit u) 3
  (List.range 9).all fun i=>
    let a := rs.getD i 0 ||| rs.getD ((i+1)%9) 0
    (List.range 9).all (fun j=>a.testBit j || a.testBit (9+j))
end C9NineFourKey
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Cycle9Frame
namespace NineSpokeFourContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {T : Cycle9Frame G} {F : NineSpokeFourContext T}
structure NativeCoreContext (F : NineSpokeFourContext T) where
  xs : List V
  lengthEq : xs.length+T.twoParent8.card=10
  nodup : xs.Nodup
  image : xs.toFinset=T.L9s
  masks : xs.map T.childLabels9=F.nativeParents.map C9NineFourKey.toMask

theorem exists_NativeCoreContext (F : NineSpokeFourContext T) :
    Nonempty (NativeCoreContext F) := by
  obtain ⟨xs,hl,hn,he,hm⟩ := F.actual_numeric_parent_order9
  exact ⟨⟨xs,hl,hn,he,hm⟩⟩

namespace NativeCoreContext
variable (K : NativeCoreContext F)
include K
noncomputable abbrev lab := nativeLab T K.xs
noncomputable abbrev g (_K : NativeCoreContext F) : C9Loss4.Graph := C9Loss4.addEdges (List.replicate 32 0) F.nativeFullCoreEdges
abbrev n := 18+K.xs.length

theorem core_lt_n {a : Nat} (ha : a<18) : a<K.n := by
  change a<18+K.xs.length
  omega

theorem positive_lt_n {u : Nat} (hu : u<K.xs.length) : 18+u<K.n := by
  change 18+u<18+K.xs.length
  omega

theorem len_parents : K.xs.length=F.nativeParents.length := F.native_parent_length K.xs K.masks

theorem lab_inj {a b : Nat} (ha : a<K.n) (hb : b<K.n)
    (h : K.lab a=K.lab b) : a=b := F.nativeLab_injective K.xs K.nodup K.image ha hb h

theorem lab_cycle (i : Fin 9) : K.lab i.val=T.C i := by
  have hi : i.val<18 := by omega
  change nativeLab T K.xs i.val=T.C i
  rw [nativeLab_core _ hi]
  simp [coreLab,i.isLt]

theorem lab_spoke (i : Fin 9) : K.lab (9+i.val)=T.X i := by
  have hi : 9+i.val<18 := by omega
  change nativeLab T K.xs (9+i.val)=T.X i
  rw [nativeLab_core _ hi,coreLab_spoke]

theorem lab_positive {u : Nat} (hu : u<K.xs.length) :
    K.lab (18+u)=K.xs.get ⟨u,hu⟩ := nativeLab_positive _ hu

theorem lab_core_mem {a : Nat} (ha : a<18) : K.lab a∈T.CX9 := by
  change nativeLab T K.xs a∈T.CX9
  rw [nativeLab_core _ ha]
  exact coreLab_mem_CX9 ha

theorem row_iff (a b : Nat) :
    (K.g.getD a 0).testBit b=true ↔ ∃ e∈F.nativeFullCoreEdges,(a,b)=e ∨ (a,b)=e.swap := by
  apply C9NineFourKey.addEdges_zero_row_iff
  intro e he
  have h := F.native_core_bounds e he
  have hp := K.len_parents
  have hl := K.lengthEq
  omega

theorem row_symm {a b : Nat} (h : (K.g.getD a 0).testBit b=true) :
    (K.g.getD b 0).testBit a=true := by
  obtain ⟨e,he,hh|hh⟩ := (K.row_iff _ _).mp h
  · exact (K.row_iff _ _).mpr ⟨e,he,Or.inr (by simpa using congrArg Prod.swap hh)⟩
  · exact (K.row_iff _ _).mpr ⟨e,he,Or.inl (by simpa using congrArg Prod.swap hh)⟩

theorem row_base (e : C9Loss4.Edge) (he : e∈baseEdges) :
    (K.g.getD e.1 0).testBit e.2=true :=
  (K.row_iff _ _).mpr ⟨e,List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))),Or.inl rfl⟩

theorem row_cycle_step (i : Fin 9) :
    (K.g.getD i.val 0).testBit (i+1).val=true := by
  apply K.row_base (i.val,(i+1).val)
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)

theorem row_spoke_step (i : Fin 9) :
    (K.g.getD i.val 0).testBit (9+i.val)=true := by
  apply K.row_base (i.val,9+i.val)
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))

theorem row_direct_step {i j : Fin 9} (h : G.Adj (T.X i) (T.X j)) :
    (K.g.getD (9+i.val) 0).testBit (9+j.val)=true := by
  have hm : orientFin i j∈directList (T:=T) := (directList_mem _).mpr (F.orient_mem_direct h)
  have hn : pairNat (orientFin i j)∈sortedNumericList T :=
    F.sorted_perm.mem_iff.mpr (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have he : (9+(pairNat (orientFin i j)).1,9+(pairNat (orientFin i j)).2)∈F.nativeFullCoreEdges :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hn,rfl⟩))))
  rcases orient_cases i j with hh|hh
  · rw [hh] at he
    exact (K.row_iff _ _).mpr ⟨_,he,Or.inl rfl⟩
  · rw [hh] at he
    exact (K.row_iff _ _).mpr ⟨_,he,Or.inr rfl⟩

theorem row_positive_step {u : Nat} (hu : u<K.xs.length) (r : Fin 9)
    (h : G.Adj (K.lab (18+u)) (K.lab (9+r.val))) :
    (K.g.getD (18+u) 0).testBit (9+r.val)=true :=
  (F.native_positive_row_iff K.xs K.masks K.lengthEq hu r).mpr h

theorem cycle_neighbour_coord (i : Fin 9) {z : V} (h : G.Adj (T.C i) z) :
    ∃ b<18,K.lab b=z ∧ (K.g.getD i.val 0).testBit b=true := by
  rcases T.C9_next h with h|h|h
  · refine ⟨(i-1).val,by omega,?_,?_⟩
    · rw [K.lab_cycle]
      exact h.symm
    · have he : (i-1)+1=i := (by decide : ∀ j : Fin 9,(j-1)+1=j) i
      have hr := K.row_cycle_step (i-1)
      rw [he] at hr
      exact K.row_symm hr
  · exact ⟨(i+1).val,by omega,(K.lab_cycle _).trans h.symm,K.row_cycle_step i⟩
  · exact ⟨9+i.val,by omega,(K.lab_spoke _).trans h.symm,K.row_spoke_step i⟩

theorem row_from_cycle (i : Fin 9) {b : Nat} (hb : b<K.n)
    (h : G.Adj (T.C i) (K.lab b)) : (K.g.getD i.val 0).testBit b=true := by
  obtain ⟨c,hc,he,hr⟩ := K.cycle_neighbour_coord i h
  have heq := K.lab_inj (K.core_lt_n hc) hb he
  exact heq ▸ hr

theorem row_from_core {a b : Nat} (ha : a<18) (hb : b<K.n)
    (h : G.Adj (K.lab a) (K.lab b)) : (K.g.getD a 0).testBit b=true := by
  by_cases ha' : a<9
  · let i : Fin 9 := ⟨a,ha'⟩
    change (K.g.getD i.val 0).testBit b=true
    apply K.row_from_cycle i hb
    rw [←K.lab_cycle i]
    exact h
  · have hia : a-9<9 := by omega
    let i : Fin 9 := ⟨a-9,hia⟩
    have haEq : 9+i.val=a := by dsimp [i]; omega
    by_cases hb' : b<9
    · let j : Fin 9 := ⟨b,hb'⟩
      have he : G.Adj (T.C j) (K.lab a) := by rw [←K.lab_cycle j]; exact h.symm
      exact K.row_symm (K.row_from_cycle j (K.core_lt_n ha) he)
    · by_cases hb'' : b<18
      · have hjb : b-9<9 := by omega
        let j : Fin 9 := ⟨b-9,hjb⟩
        have hbEq : 9+j.val=b := by dsimp [j]; omega
        have he : G.Adj (T.X i) (T.X j) := by rw [←K.lab_spoke i,←K.lab_spoke j,haEq,hbEq]; exact h
        rw [←haEq,←hbEq]
        exact K.row_direct_step he
      · have hu : b-18<K.xs.length := by change b<18+K.xs.length at hb; omega
        have hbe : 18+(b-18)=b := by omega
        have he : G.Adj (K.lab (18+(b-18))) (K.lab (9+i.val)) := by rw [hbe,haEq]; exact h.symm
        have hr := K.row_symm (K.row_positive_step hu i he)
        rw [hbe,haEq] at hr
        exact hr

theorem coord_core {z : V} (hz : z∈T.CX9) : ∃ a<18,K.lab a=z := by
  rcases mem_union.mp hz with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i.val,by omega,K.lab_cycle i⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨9+i.val,by omega,K.lab_spoke i⟩

theorem coord_positive {z : V} (hz : z∈T.L9s) : ∃ a<K.n,K.lab a=z := by
  rw [←K.image,List.mem_toFinset] at hz
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
  exact ⟨18+i.val,K.positive_lt_n i.isLt,(K.lab_positive i.isLt).trans hi⟩

theorem core_neighbour_coord {a : Nat} (ha : a<18) {z : V}
    (h : G.Adj (K.lab a) z) : ∃ b<K.n,K.lab b=z := by
  by_cases hz : z∈T.CX9
  · obtain ⟨b,hb,he⟩ := K.coord_core hz
    exact ⟨b,K.core_lt_n hb,he⟩
  · have ho : z∈T.O9s := mem_sdiff.mpr ⟨adj_active G h,hz⟩
    obtain ⟨i,hi⟩ := T.core_adj_outside9 (K.lab_core_mem ha) hz h
    have hadj : G.Adj (T.X i) z := hi ▸ h
    have hp : 0<degIn G T.X9s z := card_pos.mpr
      ⟨T.X i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,T.X9s_mem i⟩⟩
    exact K.coord_positive (mem_filter.mpr ⟨ho,hp⟩)

theorem rowWithin_two {x y : V} (p : G.Walk x y) (hp : p.length≤2)
    (a b : Nat) (ha : a<18) (hb : b<18) (hxa : K.lab a=x) (hyb : K.lab b=y) :
    C9Loss4.RowWithin K.g a 2 b := by
  cases p with
  | nil =>
    have he := K.lab_inj (K.core_lt_n ha) (K.core_lt_n hb) (hxa.trans hyb.symm)
    subst b
    exact C9Loss4.RowWithin.zero.pad (by decide : 0≤2)
  | @cons _ z _ e p =>
    simp only [Walk.length_cons] at hp
    cases p with
    | nil =>
      have he : G.Adj (K.lab a) (K.lab b) := by rw [hxa,hyb]; exact e
      exact (C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero (K.row_from_core ha (K.core_lt_n hb) he)).pad (by decide : 1≤2)
    | @cons _ w _ e' p =>
      simp only [Walk.length_cons] at hp
      cases p with
      | nil =>
        have he : G.Adj (K.lab a) z := by rw [hxa]; exact e
        obtain ⟨c,hc,hcz⟩ := K.core_neighbour_coord ha he
        have h1 : G.Adj (K.lab a) (K.lab c) := by rw [hcz]; exact he
        have h2 : G.Adj (K.lab b) (K.lab c) := by rw [hyb,hcz]; exact e'.symm
        exact C9Loss4.RowWithin.edge (C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero
          (K.row_from_core ha hc h1)) (K.row_symm (K.row_from_core hb hc h2))
      | cons e'' p =>
        simp only [Walk.length_cons] at hp
        omega

theorem rowWithin_three_from_cycle {y : V} (i : Fin 9) (p : G.Walk (T.C i) y)
    (hp : p.length<4) (b : Nat) (hb : b<18) (hyb : K.lab b=y) :
    C9Loss4.RowWithin K.g i.val 3 b := by
  cases p with
  | nil =>
    have he := K.lab_inj (K.core_lt_n (by omega : i.val<18)) (K.core_lt_n hb) ((K.lab_cycle i).trans hyb.symm)
    subst b
    exact C9Loss4.RowWithin.zero.pad (by decide : 0≤3)
  | @cons _ z _ e p =>
    simp only [Walk.length_cons] at hp
    obtain ⟨c,hc,hcz,hr⟩ := K.cycle_neighbour_coord i e
    exact (C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero hr).append
      (K.rowWithin_two p (by omega) c b hc hb hcz hyb)


theorem outer_neighbour_positive {a : Nat} (ha : a<18) {z : V}
    (hz : z∉T.CX9) (h : G.Adj (K.lab a) z) : z∈T.L9s := by
  have ho : z∈T.O9s := mem_sdiff.mpr ⟨adj_active G h,hz⟩
  obtain ⟨i,hi⟩ := T.core_adj_outside9 (K.lab_core_mem ha) hz h
  have hadj : G.Adj (T.X i) z := hi ▸ h
  have hp : 0<degIn G T.X9s z := card_pos.mpr
    ⟨T.X i,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm,T.X9s_mem i⟩⟩
  exact mem_filter.mpr ⟨ho,hp⟩

theorem positive_index {z : V} (hz : z∈T.L9s) :
    ∃ u<K.xs.length,K.lab (18+u)=z := by
  rw [←K.image,List.mem_toFinset] at hz
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
  exact ⟨i.val,i.isLt,(K.lab_positive i.isLt).trans hi⟩

/-- Every actual short walk between cycle/spoke vertices is a row walk
in the parent-core, or uses a single positive-positive edge bracketed
by actual spoke-parent edges. No blank can occur in the latter case. -/
theorem rowWithin_three_core_cases {x y : V} (p : G.Walk x y) (hp : p.length≤3)
    (a b : Nat) (ha : a<18) (hb : b<18) (hxa : K.lab a=x) (hyb : K.lab b=y) :
    C9Loss4.RowWithin K.g a 3 b ∨
      ∃ u<K.xs.length,∃ v<K.xs.length,
        G.Adj (K.lab (18+u)) (K.lab (18+v)) ∧
        (K.g.getD a 0).testBit (18+u)=true ∧
        (K.g.getD (18+v) 0).testBit b=true := by
  by_cases hp' : p.length≤2
  · exact Or.inl ((K.rowWithin_two p hp' a b ha hb hxa hyb).pad (by decide : 2≤3))
  cases p with
  | nil => simp at hp'
  | @cons _ z _ e p =>
    simp only [Walk.length_cons] at hp hp'
    cases p with
    | nil => simp at hp'
    | @cons _ w _ e' p =>
      simp only [Walk.length_cons] at hp hp'
      cases p with
      | nil => simp at hp'
      | @cons _ v _ e'' p =>
        cases p with
        | nil =>
          have he : G.Adj (K.lab a) z := by rw [hxa]; exact e
          have hf : G.Adj (K.lab b) w := by rw [hyb]; exact e''.symm
          by_cases hz : z∈T.CX9
          · obtain ⟨c,hc,hcz⟩ := K.coord_core hz
            have hr : (K.g.getD a 0).testBit c=true :=
              K.row_from_core ha (K.core_lt_n hc) (by rw [hcz]; exact he)
            let q := Walk.cons e' (Walk.cons e'' Walk.nil)
            exact Or.inl ((C9Loss4.RowWithin.edge C9Loss4.RowWithin.zero hr).append
              (K.rowWithin_two q (by change (2:Nat)≤2; decide) c b hc hb hcz hyb))
          · by_cases hw : w∈T.CX9
            · obtain ⟨c,hc,hcw⟩ := K.coord_core hw
              let q := Walk.cons e (Walk.cons e' Walk.nil)
              have hr : (K.g.getD c 0).testBit b=true := K.row_symm
                (K.row_from_core hb (K.core_lt_n hc) (by rw [hcw]; exact hf))
              exact Or.inl (C9Loss4.RowWithin.edge
                (K.rowWithin_two q (by change (2:Nat)≤2; decide) a c ha hc hxa hcw) hr)
            · obtain ⟨u,hu,huz⟩ := K.positive_index (K.outer_neighbour_positive ha hz he)
              obtain ⟨v',hv,hvw⟩ := K.positive_index (K.outer_neighbour_positive hb hw hf)
              refine Or.inr ⟨u,hu,v',hv,?_,?_,?_⟩
              · rw [huz,hvw]
                exact e'
              · exact K.row_from_core ha (K.positive_lt_n hu) (by rw [huz]; exact he)
              · exact K.row_symm (K.row_from_core hb (K.positive_lt_n hv) (by rw [hvw]; exact hf))
        | cons e''' p =>
          simp only [Walk.length_cons] at hp
          omega

theorem native_demand_witness (i j : Fin 9) :
    C9Loss4.near K.g i.val j.val 3=true ∨
    C9Loss4.near K.g ((i+1).val) j.val 3=true ∨
    C9Loss4.near K.g i.val (9+j.val) 3=true ∨
    C9Loss4.near K.g ((i+1).val) (9+j.val) 3=true := by
  obtain ⟨a,ha,b,hb,p,hp⟩ := near_edges G F.noFar (T.adj i) (T.CX j)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl (C9Loss4.near_complete _ _ _ _ (K.rowWithin_three_from_cycle i p hp j.val (by omega) (K.lab_cycle j)))
  · exact Or.inr (Or.inr (Or.inl (C9Loss4.near_complete _ _ _ _
      (K.rowWithin_three_from_cycle i p hp (9+j.val) (by omega) (K.lab_spoke j)))))
  · exact Or.inr (Or.inl (C9Loss4.near_complete _ _ _ _
      (K.rowWithin_three_from_cycle (i+1) p hp j.val (by omega) (K.lab_cycle j))))
  · exact Or.inr (Or.inr (Or.inr (C9Loss4.near_complete _ _ _ _
      (K.rowWithin_three_from_cycle (i+1) p hp (9+j.val) (by omega) (K.lab_spoke j)))))

theorem native_demandOK : C9NineFourKey.demandOK K.g=true := by
  unfold C9NineFourKey.demandOK
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  let i : Fin 9 := ⟨a,List.mem_range.mp ha⟩
  let j : Fin 9 := ⟨b,List.mem_range.mp hb⟩
  have h := K.native_demand_witness i j
  have ha' := List.mem_range.mp ha
  have h1 : a<18 := by omega
  have h2 : (a+1)%9<18 := by have hh := Nat.mod_lt (a+1) (by decide : 0<9); omega
  have hr (u : Nat) (hu : u<18) :
      ((List.range 18).map (fun v=>C9Loss4.reach K.g (C9Loss4.bit v) 3)).getD u 0 =
        C9Loss4.reach K.g (C9Loss4.bit u) 3 := by
    rw [C9NineFourKey.getD_at _ _ _ (by simpa using hu)]
    simp
  rw [hr a h1,hr ((a+1)%9) h2]
  simp only [Nat.testBit_or,Bool.or_eq_true]
  change (C9Loss4.near K.g i.val j.val 3=true ∨
      C9Loss4.near K.g (i+1).val j.val 3=true) ∨
      (C9Loss4.near K.g i.val (9+j.val) 3=true ∨ C9Loss4.near K.g (i+1).val (9+j.val) 3=true)
  tauto
end NativeCoreContext
end NineSpokeFourContext
end Cycle9Frame
end Erdos934Subcubic

#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.exists_NativeCoreContext
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.len_parents
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.lab_inj
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.lab_cycle
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.lab_spoke
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.lab_positive
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.lab_core_mem
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_iff
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_symm
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_base
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_cycle_step
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_spoke_step
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_direct_step
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_positive_step
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.cycle_neighbour_coord
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_from_cycle
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.row_from_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.coord_core
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.coord_positive
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.core_neighbour_coord
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.rowWithin_two
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.rowWithin_three_from_cycle
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.outer_neighbour_positive
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.positive_index
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.rowWithin_three_core_cases
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_demand_witness
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.native_demandOK
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.core_lt_n
#print axioms Erdos934Subcubic.Cycle9Frame.NineSpokeFourContext.NativeCoreContext.positive_lt_n
