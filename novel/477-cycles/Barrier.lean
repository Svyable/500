import Small
import Solution
open SimpleGraph Finset
namespace PendantGraph

/-- On any graph with at most two neighbors at each vertex the
child-to-weight involution forces at most six edges in the rooted model. -/
theorem barrier {n : ℕ} (H : SimpleGraph (Label n)) [DecidableRel H.Adj]
    (degree : ∀ v, H.degree v ≤ 2) (sw : Swaps H) : n ≤ 6 := by
  obtain ⟨u,r,z,edges,d,w⟩ := sw
  have few (v : Label n) : (H.neighborFinset v).card ≤ 2 := by
    rw [card_neighborFinset_eq_degree]
    exact degree v
  have child (i : ℕ) (a : i ∈ Icc 1 n) (v : Label n) (e : u i = v.val) :
      (⟨i,Nat.lt_succ_of_le (mem_Icc.mp a).2⟩ : Label n) ∈ H.neighborFinset v := by
    rw [mem_neighborFinset,edges]
    exact .inr ⟨(mem_Icc.mp a).1,e⟩
  by_contra! bad
  refine Pendant.noInvolutivePath (show 7 ≤ n from bad) (u := u) ⟨z,⟨r,d⟩,w⟩ ?_ ?_
  · have sub : ((Icc 1 n).filter fun i => u i = 0) ⊆ (H.neighborFinset 0).image Fin.val := by
      intro i a
      obtain ⟨t,e⟩ := mem_filter.mp a
      exact mem_image.mpr ⟨_,child i t 0 e,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (few 0))
  intro i a j b nz e
  by_contra ne
  obtain ⟨pi,li⟩ := mem_Icc.mp a
  obtain ⟨pj,lj⟩ := mem_Icc.mp b
  obtain ⟨cap,lo⟩ := d i pi li
  have lo' := (d j pj lj).2
  rw [← e] at lo'
  let v : Label n := ⟨u i,Nat.lt_succ_of_le cap⟩
  obtain ⟨cap',low⟩ := d (u i) (Nat.pos_of_ne_zero nz) cap
  let q : Label n := ⟨u (u i),Nat.lt_succ_of_le cap'⟩
  have adj : q ∈ H.neighborFinset v :=
    (mem_neighborFinset ..).mpr ((edges _ _).mpr (.inl ⟨Nat.pos_of_ne_zero nz,rfl⟩))
  apply (Nat.not_lt_of_le (few v))
  refine two_lt_card_iff.mpr ⟨_,_,q,child i a v rfl,child j b v e.symm,adj,
    fun t => ne (congrArg Fin.val t),?_,?_⟩
  · intro t
    have eq : i = u (u i) := congrArg Fin.val t
    exact (Nat.lt_irrefl _ (lt_trans low lo |>.trans_le (le_of_eq (congrArg r eq))))
  intro t
  have eq : j = u (u i) := congrArg Fin.val t
  exact (Nat.lt_irrefl _ (lt_trans low lo' |>.trans_le (le_of_eq (congrArg r eq))))

-- The path 1,5,0,6,3,4,2 witnesses sharpness.
private def six (x : ℕ) := [0,5,4,6,3,0,0][x]?.getD 0
private def depth (x : ℕ) := [0,2,4,2,3,1,1][x]?.getD 0

theorem sharp : ∃ H : SimpleGraph (Label 6), Graceful H ∧ Swaps H ∧
    ∀ v a b c, H.Adj v a → H.Adj v b → H.Adj v c → a=b ∨ a=c ∨ b=c := by
  let E (x y : Label 6) := (0 < x.val ∧ six x = y.val) ∨ (0 < y.val ∧ six y = x.val)
  have loop : ∀ x, ¬ E x x := by unfold E; decide +kernel
  let H : SimpleGraph (Label 6) := ⟨E,⟨fun _ _ => Or.symm⟩,⟨loop⟩⟩
  have rank : ∀ x : Label 6, 0 < x.val → six x ≤ 6 ∧ depth (six x) < depth x := by
    decide +kernel
  have weights : ∀ x : Label 6, 0 < x.val → 0 < Pendant.weight six x ∧
      Pendant.weight six x ≤ 6 ∧ Pendant.weight six (Pendant.weight six x) = x := by
    decide +kernel
  have sw : Swaps H := ⟨six,depth,rfl,fun _ _ => Iff.rfl,fun x a b =>
    rank ⟨x,by omega⟩ a,fun x a b => weights ⟨x,by omega⟩ a⟩
  refine ⟨H,sw.graceful,sw,?_⟩
  change ∀ v a b c, E v a → E v b → E v c → a=b ∨ a=c ∨ b=c
  unfold E
  decide +kernel

#print axioms barrier
#print axioms sharp
end PendantGraph
