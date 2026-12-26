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
    ((adj_iff S u v).mp ha).2.imp (fun h' => h h') (fun h' => h h')⟩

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
  have : Nontrivial c := ⟨⟨u',v',fun he=>huv.ne (congrArg Subtype.val he)⟩⟩
  let : Fintype c := Fintype.ofFinite c
  let : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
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
      have hq := (adj_iff S (v:ℤ) d.2).mpr ⟨by omega,Or.inl (by rw [show ((v:ℤ),d.2)=d from Prod.ext h.symm rfl]; exact hd)⟩
      exact hn (Prod.ext h (vv _ hq))
    · intro h
      have hq := (adj_iff S (v:ℤ) d.1).mpr ⟨by omega,Or.inr (by rw [show (d.1,(v:ℤ))=d from Prod.ext rfl h.symm]; exact hd)⟩
      have heq := vv _ hq
      have hjo := ho _ hj
      omega
  · refine ⟨((z:ℤ),(v:ℤ)),hj,(v:ℤ),Or.inr rfl,?_⟩
    intro d hd hn
    have hdo := ho d hd
    constructor
    · intro h
      have hq := (adj_iff S (v:ℤ) d.2).mpr ⟨by omega,Or.inl (by rw [show ((v:ℤ),d.2)=d from Prod.ext h.symm rfl]; exact hd)⟩
      have heq := vv _ hq
      have hjo := ho _ hj
      omega
    · intro h
      have hq := (adj_iff S (v:ℤ) d.1).mpr ⟨by omega,Or.inr (by rw [show (d.1,(v:ℤ))=d from Prod.ext rfl h.symm]; exact hd)⟩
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

namespace NativeForestOrientation

/-- A concrete native source family: every subset of the unit-step path
on the integer line is acyclic, even when its intervals are disconnected. -/
theorem unit_support_acyclic (S : Finset Edge)
    (h : ∀ e∈S,e.2=e.1+1) : (supportGraph S).IsAcyclic := by
  apply (SimpleGraph.isAcyclic_hasse_of_linearOrder ℤ).anti
  intro u v huv
  rw [SimpleGraph.hasse_adj]
  rcases ((adj_iff S u v).mp huv).2 with h'|h'
  · left
    have he := h (u,v) h'
    change v=u+1 at he
    refine ⟨by omega,?_⟩
    intro z hz
    omega
  · right
    have he := h (v,u) h'
    change u=v+1 at he
    refine ⟨by omega,?_⟩
    intro z hz
    omega

def pathSupport : Finset Edge := {(0,1),(1,2)}
def pathX (e : Edge) : ℚ := if e=(0,1) then 1 else 0
def pathOut (v : ℤ) : ℕ := if v=0∨v=2 then 1 else 0
def pathIn (v : ℤ) : ℕ := if v=1 then 2 else 0

/-- Actual positive control: the two unit gaps can point in opposite
directions while both prescribed marginal histograms are retained. -/
theorem path_actual : Actual pathSupport pathOut pathIn := by
  have ho : ordered pathSupport := by
    intro e he
    simp [pathSupport] at he
    rcases he with rfl|rfl <;> decide
  have hA : (supportGraph pathSupport).IsAcyclic := by
    apply unit_support_acyclic
    intro e he
    simp [pathSupport] at he
    rcases he with rfl|rfl <;> decide
  apply native_forest_actual pathSupport ho hA pathOut pathIn pathX
  · intro e he
    simp [pathSupport] at he
    rcases he with rfl|rfl <;> norm_num [pathX]
  · intro v
    by_cases h0 : v=0 <;> by_cases h1 : v=1 <;> by_cases h2 : v=2 <;>
      norm_num [outInc,inInc,pathSupport,pathX,pathOut,pathIn,eq_comm, *]
  · intro e he d hd hne hg
    simp [pathSupport] at he hd
    rcases he with rfl|rfl <;> rcases hd with rfl|rfl <;>
      norm_num [pathX,gap] at *

#print axioms unit_support_acyclic
#print axioms path_actual
end NativeForestOrientation
