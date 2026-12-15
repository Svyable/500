module

public import MarkedBound

@[expose] public section
/-! An asymmetric block of permitted labels forces extra branching inside a double fiber. -/
namespace Branching
open Finset Equiv
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1000000

omit [Fintype I] in
/-- All triples on V give alternatives, and all pairs on K give alternatives.
The larger first branching factor on K improves the balanced quota. -/
private lemma block_degree {m : ℕ} (hm : 3 ≤ m)
    (F : Finset (Perm I)) (nonempty : F.Nonempty) (V K : Finset I)
    (cv : V.card = 2*m-2) (ck : K.card = m) (sub : K ⊆ V)
    (triple : ∀ r ∈ F, ∀ U ⊆ V, 2 < U.card →
      ∃ t ∈ F, t ≠ r ∧ ∀ l ∉ U, t l = r l)
    (pair : ∀ r ∈ F, ∀ U ⊆ K, 1 < U.card →
      ∃ t ∈ F, t ≠ r ∧ ∀ l ∉ U, t l = r l) :
    m * quota 2 (2*m-3) ≤ F.card := by
  have wide : ∃ k ∈ K, m ≤ (F.image fun t => t k).card := by
    by_contra! bad
    obtain ⟨r,hr⟩ := nonempty
    have h := degree_bound F r hr (m-1) 1 K
      (fun i hi => Nat.le_sub_one_of_lt (bad i hi)) (pair r hr)
    rw [Nat.mul_one,ck] at h
    omega
  obtain ⟨k,hk,deg⟩ := wide
  let L := F.image fun t => t k
  have count_fiber (z : I) (hz : z ∈ L) :
      quota 2 (2*m-3) ≤ (F.filter (fun t => t k = z)).card := by
    apply count_on _ (V.erase k)
    · rw [card_erase_of_mem (sub hk),cv]; omega
    · obtain ⟨r,hr,he⟩ := mem_image.mp hz
      exact ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
    intro r hr U hu big
    obtain ⟨hs,he⟩ := mem_filter.mp hr
    obtain ⟨t,ht,ne,fix⟩ := triple r hs U (hu.trans (erase_subset _ _)) big
    have nk : k ∉ U := fun h => (mem_erase.mp (hu h)).1 rfl
    exact ⟨t,mem_filter.mpr ⟨ht,(fix k nk).trans he⟩,ne,fix⟩
  calc
    _ ≤ L.card * quota 2 (2*m-3) := Nat.mul_le_mul_right _ deg
    _ = ∑ _z ∈ L, quota 2 (2*m-3) := by rw [sum_const,smul_eq_mul]
    _ ≤ F.card := sum_lower F L (fun t => t k) (fun _ => quota 2 (2*m-3)) count_fiber

/-- If every pair of one of m+1 slots and one of m+1 labels occurs in
a single fiber, then that fiber pays for at least m+2 balanced double fibers. -/
theorem extra_degree {m : ℕ} (hm : 3 ≤ m) (size : Fintype.card I = 2*m)
    (S : Finset (Perm I))
    (exchange : ∀ r ∈ S, ∀ U : Finset I, 2 < U.card →
      ∃ t ∈ S, t ≠ r ∧ ∀ j ∉ U, t j = r j)
    {x i : I} (G Y : Finset I) (cg : G.card = m+1) (cy : Y.card = m+1)
    (ni : i ∉ G)
    (hit : ∀ j ∈ G, ∀ y ∈ Y, ∃ r ∈ S, r i = x ∧ r j = y) :
    (m+2)*(m-1).factorial ^ 2 ≤ (S.filter fun r => r.symm x = i).card := by
  let T := S.filter fun r => r.symm x = i
  let Q := (m-1).factorial ^ 2
  by_contra! low
  change T.card < (m+2)*Q at low
  have neq (j : I) (hj : j ∈ G) : i ≠ j := fun e => ni (e.symm ▸ hj)
  have cover (r : Perm I) (hr : r ∈ T) : r i = x :=
    (r.symm_apply_eq.mp (mem_filter.mp hr).2).symm
  have inside (r : Perm I) (hr : r ∈ T) (j : I) (hj : j ∈ G) : r j ∈ Y := by
    by_contra miss
    have bound (y : I) (hy : y ∈ insert (r j) Y) :
        Q ≤ (T.filter fun t => t j = y).card := by
      apply fiber_lower hm size S exchange (neq j hj)
      rcases mem_insert.mp hy with eq | mem
      · exact ⟨r,(mem_filter.mp hr).1,cover r hr,eq.symm⟩
      exact hit j hj y mem
    have b := sum_lower T (insert (r j) Y) (fun t => t j) (fun _ => Q) bound
    rw [sum_const,smul_eq_mul,card_insert_of_notMem miss,cy] at b
    exact (Nat.not_le_of_gt low) b
  obtain ⟨h,_,hh⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i G).card < (univ : Finset I).card by
      rw [card_insert_of_notMem ni,cg,card_univ,size]; omega)
  have hi : h ≠ i := fun e => hh (mem_insert.mpr (.inl e))
  have hg : h ∉ G := fun a => hh (mem_insert.mpr (.inr a))
  have outside (r : Perm I) (hr : r ∈ T) : r h ∉ Y := by
    intro mem
    have b := split_left hm size S exchange (x := x) (i := i) (y := r h)
      (insert h G) (by
        intro j hj
        rcases mem_insert.mp hj with eq | hj
        · subst j
          exact ⟨hi.symm,r,(mem_filter.mp hr).1,cover r hr,rfl⟩
        exact ⟨neq j hj,hit j hj _ mem⟩)
    rw [card_insert_of_notMem hg,cg] at b
    exact (Nat.not_le_of_gt low) b
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < G.card by omega)
  have ij := neq j hj
  let V := (univ.erase i).erase j
  let K := G.erase j
  have cv : V.card = 2*m-2 := by
    unfold V
    rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,size]
    omega
  have ck : K.card = m := by
    unfold K
    rw [card_erase_of_mem hj,cg,Nat.add_sub_cancel]
  have sub : K ⊆ V := by
    intro k hk
    obtain ⟨kj,kg⟩ := mem_erase.mp hk
    exact mem_erase.mpr ⟨kj,mem_erase.mpr ⟨(neq k kg).symm,mem_univ _⟩⟩
  have hv : h ∈ V := mem_erase.mpr ⟨fun e => hg (e.symm ▸ hj),
    mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  have large (y : I) (hy : y ∈ Y) :
      m * quota 2 (2*m-3) ≤ (T.filter fun r => r j = y).card := by
    let F := T.filter fun r => r j = y
    have ne : F.Nonempty := by
      obtain ⟨r,hr,e,f⟩ := hit j hj y hy
      exact ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨hr,r.symm_apply_eq.mpr e.symm⟩,f⟩⟩
    have triple : ∀ r ∈ F, ∀ U ⊆ V, 2 < U.card →
        ∃ t ∈ F, t ≠ r ∧ ∀ l ∉ U, t l = r l := by
      intro r hr U hu big
      obtain ⟨ht,ej⟩ := mem_filter.mp hr
      obtain ⟨t,hs,other,fix⟩ := exchange r (mem_filter.mp ht).1 U big
      have ui : i ∉ U := fun a => (mem_erase.mp (mem_erase.mp (hu a)).2).1 rfl
      have uj : j ∉ U := fun a => (mem_erase.mp (hu a)).1 rfl
      have ti := (fix i ui).trans (cover r ht)
      exact ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨hs,t.symm_apply_eq.mpr ti.symm⟩,
        (fix j uj).trans ej⟩,other,fix⟩
    apply block_degree hm F ne V K cv ck sub triple
    intro r hr U hu big
    have uh : h ∉ U := fun a => hg (mem_erase.mp (hu a)).2
    obtain ⟨t,ht,other,fix⟩ := triple r hr (insert h U) (insert_subset hv (hu.trans sub))
      (by rw [card_insert_of_notMem uh]; omega)
    have eq : t h = r h := by
      apply forced _ fix
      intro l hl e
      exact outside t (mem_filter.mp ht).1
        (e ▸ inside r (mem_filter.mp hr).1 l (mem_erase.mp (hu hl)).2)
    refine ⟨t,ht,other,?_⟩
    intro l hl
    by_cases e : l = h
    · subst l; exact eq
    exact fix l (by simp [e,hl])
  have b := sum_lower T Y (fun r => r j) (fun _ => m * quota 2 (2*m-3)) large
  rw [sum_const,smul_eq_mul,cy,← Nat.mul_assoc] at b
  have q : Q = (m-1) * quota 2 (2*m-3) := by
    unfold Q
    rw [← quota_two,show 2*(m-1)=2*m-3+1 by omega,quota,
      show (2*m-3)/2+1=m-1 by omega]
  apply (Nat.not_le_of_gt low)
  apply le_trans _ b
  rw [q,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.add_mul]
  omega

end Branching
