import Frontier
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Spider trees in the Formal Conjectures graceful labeling convention

A positive vertex index is the child endpoint of exactly one edge.
The ordering within each leg runs from the hub out to its tip.
-/

namespace SpiderGraph
open SimpleGraph

abbrev Vertex (ns : List ℕ) := Fin (ns.sum + 1)

def up (ns : List ℕ) (i : Vertex ns) : Vertex ns :=
  ⟨if Mixed.begins ns i then 0 else i.val - 1, by split <;> omega⟩

theorem up_lt (ns : List ℕ) (i : Vertex ns) (h : 0 < i.val) : (up ns i).val < i.val := by
  simp only [up]
  split <;> omega

def graph (ns : List ℕ) : SimpleGraph (Vertex ns) where
  Adj i j := (0 < i.val ∧ up ns i = j) ∨ (0 < j.val ∧ up ns j = i)
  symm := by
    constructor
    intro i j h
    exact Or.symm h
  loopless := by
    constructor
    intro i h
    rcases h with h | h <;> exact (ne_of_lt (up_lt ns i h.1)) (congrArg Fin.val h.2)

instance (ns : List ℕ) : DecidableRel (graph ns).Adj := fun i j =>
  inferInstanceAs (Decidable ((0 < i.val ∧ up ns i = j) ∨ (0 < j.val ∧ up ns j = i)))

def incoming (ns : List ℕ) (i : Fin ns.sum) : Sym2 (Vertex ns) :=
  s(i.succ, up ns i.succ)

theorem edges (ns : List ℕ) :
    (graph ns).edgeFinset = Finset.univ.image (incoming ns) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
    change ((0 < i.val ∧ up ns i = j) ∨ (0 < j.val ∧ up ns j = i)) ↔ _
    constructor
    · rintro (⟨hi, rfl⟩ | ⟨hj, rfl⟩)
      · let a : Fin ns.sum := ⟨i.val-1, by omega⟩
        have ha : a.succ = i := Fin.ext (by simp [a]; omega)
        exact ⟨a, Finset.mem_univ _, by rw [incoming, ha]⟩
      · let a : Fin ns.sum := ⟨j.val-1, by omega⟩
        have ha : a.succ = j := Fin.ext (by simp [a]; omega)
        exact ⟨a, Finset.mem_univ _, by rw [incoming, ha, Sym2.eq_swap]⟩
    · rintro ⟨a, _, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl ⟨by simp, rfl⟩
      · exact .inr ⟨by simp, rfl⟩

theorem size (ns : List ℕ) : (graph ns).edgeFinset.card = ns.sum := by
  have inj : Function.Injective (incoming ns) := by
    intro i j e
    rcases Sym2.eq_iff.mp e with h | h
    · exact Fin.succ_injective _ h.1
    have a := up_lt ns i.succ (by simp)
    have b := up_lt ns j.succ (by simp)
    rw [h.2] at a
    rw [← h.1] at b
    omega
  rw [edges, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

theorem tree (ns : List ℕ) : (graph ns).IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    size, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨((graph ns).connected_iff_exists_forall_reachable).mpr ⟨0, ?_⟩, rfl⟩
  intro i
  refine (measure (fun v : Vertex ns => v.val)).wf.induction i ?_
  intro i ih
  by_cases h : i.val = 0
  · rw [show i = 0 from Fin.ext h]
  have hi : 0 < i.val := by omega
  have adj : (graph ns).Adj (up ns i) i := Or.inr ⟨hi,rfl⟩
  exact (ih _ (up_lt ns i hi)).trans adj.reachable

/-- The FC edge-image conclusion with the extra freedom to prescribe zero. -/
def Rotates {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] : Prop :=
  ∀ d : V,
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, f d = 0 ∧ Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - f v),
          fun u v => by
            show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
            rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 m

theorem translate (ns : List ℕ) (rot : Mixed.ZeroRotatable ns) : Rotates (graph ns) := by
  intro d
  obtain ⟨f, ⟨b, inj, diff⟩, z⟩ := rot d.val (by omega)
  dsimp only
  rw [size]
  refine ⟨fun i => f i.val, z, fun i j e => Fin.ext (inj _ _ (by omega) (by omega) e),
    fun i => b _ (by omega), ?_⟩
  have wt (i : Fin ns.sum) :
      Int.natAbs ((f i.succ.val : ℤ) - f (up ns i.succ).val) = Mixed.edge ns f i.succ.val := by
    change _ = Mixed.dist (f (up ns i.succ).val) (f i.succ.val)
    unfold Mixed.dist
    omega
  rw [edges, Finset.image_image]
  change Finset.univ.image (fun i : Fin ns.sum =>
    Int.natAbs ((f i.succ.val : ℤ) - f (up ns i.succ).val)) = Finset.Icc 1 ns.sum
  simp only [wt]
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    have lo := up_lt ns i.succ (by simp)
    have ne : f (up ns i.succ).val ≠ f i.succ.val :=
      fun e => (ne_of_lt lo) (inj _ _ (by omega) (by omega) e)
    have := b (up ns i.succ).val (by omega)
    have := b i.succ.val (by omega)
    rw [Finset.mem_Icc]
    change 1 ≤ Mixed.dist (f (up ns i.succ).val) (f i.succ.val) ∧
      Mixed.dist (f (up ns i.succ).val) (f i.succ.val) ≤ ns.sum
    unfold Mixed.dist
    omega
  · have hi : Function.Injective (fun i : Fin ns.sum => Mixed.edge ns f i.succ.val) := by
      intro i j e
      have eq := diff i.succ.val j.succ.val (by simp) (by simp) (by omega) (by omega) e
      exact Fin.ext (by simpa using eq)
    rw [Finset.card_image_of_injective _ hi]
    simp

theorem logarithmic (n p k t : ℕ) (hn : 0 < n) (hp : 1 ≤ p)
    (h : p ≤ 4^t) (hk : p+t ≤ k) :
    Rotates (graph (List.replicate p (2*n) ++ List.replicate k n)) :=
  translate _ (Patterson.allDoubledLog n p k t hn hp h hk)

theorem balanced (n t : ℕ) (hn : 0 < n) :
    Rotates (graph (List.replicate (Patterson.balanced t) (2*n) ++
      List.replicate (Patterson.balanced t) n)) :=
  translate _ (Patterson.allDoubledBalanced n t hn)

theorem surplus (n t : ℕ) (hn : 0 < n) :
    Rotates (graph (List.replicate (Patterson.shorts t+t) (2*n) ++
      List.replicate (Patterson.shorts t) n)) :=
  translate _ (Patterson.allDoubledSurplus n t hn)

/-- All positive multiplicities of the two leg lengths n and 2n. -/
theorem allDoubledFree (n p k : ℕ) (hn : 0 < n) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    Rotates (graph (List.replicate p (2*n) ++ List.replicate k n)) :=
  translate _ (Patterson.allDoubledFree n p k hn hp hk)

end SpiderGraph
