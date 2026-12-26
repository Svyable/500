import CycleRankOrientation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Native finite acyclic graph adapter to the actual canonical integer
edge leaf certificate. No new degree arithmetic; consumes #561 forest_actual.
No unicyclic adapter is asserted in this file. -/
open Finset MarginalShadow PairedGapOrientation CycleRankOrientation
namespace NativeForestOrientation

def supportGraph (S : Finset Edge) : SimpleGraph ℤ :=
  SimpleGraph.fromRel (fun u v => (u,v)∈S)

def vertices (S : Finset Edge) : Finset ℤ :=
  S.image Prod.fst ∪ S.image Prod.snd

theorem adj_iff (S : Finset Edge) (u v : ℤ) :
    (supportGraph S).Adj u v ↔ u≠v∧((u,v)∈S∨(v,u)∈S) :=
  SimpleGraph.fromRel_adj _ _ _

theorem supportGraph_mono {S T : Finset Edge} (h : S⊆T) :
    supportGraph S≤supportGraph T := by
  intro u v ha
  exact (adj_iff T u v).mpr ⟨((adj_iff S u v).mp ha).1,
    ((adj_iff S u v).mp ha).2.imp h h⟩

theorem adj_vertices {S : Finset Edge} {u v : ℤ} (h : (supportGraph S).Adj u v) :
    u∈vertices S ∧ v∈vertices S := by
  rcases ((adj_iff S u v).mp h).2 with h|h
  · exact ⟨mem_union_left _ (mem_image_of_mem Prod.fst h),
      mem_union_right _ (mem_image_of_mem Prod.snd h)⟩
  · exact ⟨mem_union_right _ (mem_image_of_mem Prod.snd h),
      mem_union_left _ (mem_image_of_mem Prod.fst h)⟩

/-- Any finite native acyclic graph containing an edge has a vertex with
exactly one neighbor. Restrict to the nontrivial connected component and
use Mathlib's existing tree-leaf theorem. -/
theorem finite_forest_leaf {V : Type*} [Finite V] (G : SimpleGraph V)
    (hA : G.IsAcyclic) (hE : ∃ u v,G.Adj u v) :
    ∃ v w,G.Adj v w ∧ ∀ z,G.Adj v z→z=w := by
  classical
  obtain ⟨u,v,huv⟩ := hE
  let c := G.connectedComponentMk u
  have hu : u∈c.supp := rfl
  have hv : v∈c.supp := (c.mem_supp_congr_adj huv).mp hu
  let u' : c := ⟨u,hu⟩
  let v' : c := ⟨v,hv⟩
  haveI : Nontrivial c := ⟨⟨u',v',fun he=>huv.ne (congrArg Subtype.val he)⟩⟩
  letI : Fintype c := Fintype.ofFinite c
  letI : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
  obtain ⟨a,ha⟩ := (hA.isTree_connectedComponent c).exists_vert_degree_one_of_nontrivial
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at ha
  obtain ⟨b,hab,huniq⟩ := ha
  have hab' : G.Adj (a:V) (b:V) := hab
  refine ⟨a,b,hab',?_⟩
  intro z hz
  have hz' : z∈c.supp := (c.mem_supp_congr_adj hz).mp a.property
  have hh : c.toSimpleGraph.Adj a ⟨z,hz'⟩ := hz
  exact congrArg Subtype.val (huniq ⟨z,hz'⟩ hh)

/-- Transfer the native adjacency leaf to an actual unique canonical
integer support edge and its endpoint. -/
theorem support_leaf (S : Finset Edge) (ho : ordered S) (hA : (supportGraph S).IsAcyclic)
    (hS : S.Nonempty) :
    ∃ e∈S,∃ v : ℤ,(e.1=v∨e.2=v) ∧
      ∀ d∈S,d≠e→d.1≠v∧d.2≠v := by
  classical
  obtain ⟨e,he⟩ := hS
  let V := {v : ℤ // v∈vertices S}
  let J : SimpleGraph V := (supportGraph S).induce (vertices S:Set ℤ)
  let u : V := ⟨e.1,mem_union_left _ (mem_image_of_mem Prod.fst he)⟩
  let w : V := ⟨e.2,mem_union_right _ (mem_image_of_mem Prod.snd he)⟩
  have hE : J.Adj u w := (adj_iff S e.1 e.2).mpr ⟨(ho e he).ne,Or.inl he⟩
  obtain ⟨v,z,hvz,huniq⟩ := finite_forest_leaf J (hA.induce _) ⟨u,w,hE⟩
  have hvz' : (supportGraph S).Adj (v:ℤ) (z:ℤ) := hvz
  have vv (q : ℤ) (hq : (supportGraph S).Adj (v:ℤ) q) : q=(z:ℤ) := by
    let q' : V := ⟨q,(adj_vertices hq).2⟩
    have hq' : J.Adj v q' := hq
    exact congrArg Subtype.val (huniq q' hq')
  rcases ((adj_iff S (v:ℤ) (z:ℤ)).mp hvz').2 with hj|hj
  · refine ⟨((v:ℤ),(z:ℤ)),hj,(v:ℤ),Or.inl rfl,?_⟩
    intro d hd hn
    have hdo := ho d hd
    constructor
    · intro h
      have hq := (adj_iff S (v:ℤ) d.2).mpr ⟨by omega,Or.inl (by simpa [h] using hd)⟩
      exact hn (Prod.ext h (vv _ hq))
    · intro h
      have hq := (adj_iff S (v:ℤ) d.1).mpr ⟨by omega,Or.inr (by simpa [h] using hd)⟩
      have heq := vv _ hq
      have hjo := ho _ hj
      omega
  · refine ⟨((z:ℤ),(v:ℤ)),hj,(v:ℤ),Or.inr rfl,?_⟩
    intro d hd hn
    have hdo := ho d hd
    constructor
    · intro h
      have hq := (adj_iff S (v:ℤ) d.2).mpr ⟨by omega,Or.inl (by simpa [h] using hd)⟩
      have heq := vv _ hq
      have hjo := ho _ hj
      omega
    · intro h
      have hq := (adj_iff S (v:ℤ) d.1).mpr ⟨by omega,Or.inr (by simpa [h] using hd)⟩
      exact hn (Prod.ext (vv _ hq) h)

/-- Native finite canonical acyclicity yields the explicit leaf-removal
certificate required by #561, including disconnected forests. -/
theorem acyclic_peels_empty (S : Finset Edge) (ho : ordered S)
    (hA : (supportGraph S).IsAcyclic) : PeelsTo ∅ S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hS
    · exact PeelsTo.base
    · obtain ⟨e,he,v,hv,hi⟩ := support_leaf S ho hA hS
      have hsub : S.erase e⊆S := erase_subset _ _
      have hA' := hA.anti (supportGraph_mono hsub)
      have ho' : ordered (S.erase e) := fun d hd=>ho d (hsub hd)
      have hp := ih (S.erase e) (erase_ssubset he) ho' hA'
      have he' : e∉S.erase e := by simp
      have hl (d : Edge) (hd : d∈S.erase e) : d.1≠v∧d.2≠v :=
        hi d (mem_erase.mp hd).2 (mem_erase.mp hd).1
      have h := PeelsTo.attach hp e v he' hv hl
      rw [insert_erase he] at h
      exact h

/-- Unconditional native forest consumer: with any bounded joint rational
solution, an actual integer difference-injective orientation exists. -/
theorem native_forest_actual (S : Finset Edge) (ho : ordered S)
    (hA : (supportGraph S).IsAcyclic) (r s : ℤ→ℕ) (x : Edge→ℚ)
    (hb : bounded S x) (hd : ∀ v,outInc S x v=r v∧inInc S x v=s v)
    (hg : PairLaw S x) : Actual S r s :=
  forest_actual (acyclic_peels_empty S ho hA) ho r s x hb hd hg

#print axioms adj_iff
#print axioms supportGraph_mono
#print axioms adj_vertices
#print axioms finite_forest_leaf
#print axioms support_leaf
#print axioms acyclic_peels_empty
#print axioms native_forest_actual
end NativeForestOrientation
