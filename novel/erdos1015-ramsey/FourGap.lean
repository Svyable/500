import Ramsey
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The four-clique Ramsey gap

The upper argument uses the impossibility of a graph of odd degree on
nine vertices. The lower example is the classical Paley graph of order 17.
Its edge test is translation invariant, so only three differences have to
be checked in the kernel.
-/

namespace Erdos1015

open SimpleGraph Finset

namespace Four

private def red (x : Fin 17) : Bool :=
  decide (x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 8 ∨ x.val = 9 ∨
    x.val = 13 ∨ x.val = 15 ∨ x.val = 16)

private theorem flip : ∀ x y : Fin 17, red (x-y) = red (y-x) := by decide +kernel

private def paley : SimpleGraph (Fin 17) where
  Adj x y := red (x-y) = true
  symm := ⟨fun x y h => (flip y x).trans h⟩
  loopless := ⟨fun x h => by change red (x-x) = true at h; rw [sub_self] at h; contradiction⟩

set_option maxHeartbeats 4000000 in
private theorem residue_check :
    ∀ a b c : Fin 17, red a = red b → red a = red c →
    red a = red (a-b) → red a = red (a-c) → red a = red (b-c) →
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c → False := by
  decide +kernel

private theorem no_four {K : Finset (Fin 17)} (hk : K.card = 4) (d : Bool)
    (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → red (x-y) = d) : False := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,he⟩ := card_eq_four.mp hk
  have hx : x ∈ K := by rw [he]; simp
  have hy : y ∈ K := by rw [he]; simp
  have hz : z ∈ K := by rw [he]; simp
  have hw : w ∈ K := by rw [he]; simp
  apply residue_check (x-w) (y-w) (z-w)
  · rw [h x hx w hw hxw, h y hy w hw hyw]
  · rw [h x hx w hw hxw, h z hz w hw hzw]
  · rw [sub_sub_sub_cancel_right, h x hx w hw hxw, h x hx y hy hxy]
  · rw [sub_sub_sub_cancel_right, h x hx w hw hxw, h x hx z hz hxz]
  · rw [sub_sub_sub_cancel_right, h x hx w hw hxw, h y hy z hz hyz]
  · exact sub_ne_zero.mpr hxw
  · exact sub_ne_zero.mpr hyw
  · exact sub_ne_zero.mpr hzw
  · exact fun e => hxy (sub_left_inj.mp e)
  · exact fun e => hxz (sub_left_inj.mp e)
  · exact fun e => hyz (sub_left_inj.mp e)

theorem _root_.Erdos1015.ramsey_four_four_lower : 18 ≤ classicalRamsey 4 4 := by
  by_contra! h
  rcases ramsey paley univ 4 4 (by rw [card_fin]; omega) with ⟨K,_,hc⟩ | ⟨K,_,hc⟩
  · exact no_four hc.card_eq true fun _ hx _ hy hxy => hc.isClique hx hy hxy
  · refine no_four hc.card_eq false fun x hx y hy hxy => ?_
    exact Bool.eq_false_iff.mpr ((paley.compl_adj _ _).mp (hc.isClique hx hy hxy)).2

variable {n k : ℕ}

private theorem degree_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] (x : Fin n) :
    (univ.filter (G.Adj x)).card + (univ.filter (Gᶜ.Adj x)).card = n-1 := by
  have he (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
      univ.filter (H.Adj x) = (univ.erase x).filter (H.Adj x) := by
    rw [filter_erase, erase_eq_of_notMem]
    exact fun h => (mem_filter.mp h).2.ne rfl
  have hx : (univ.erase x).card = n-1 := by rw [card_erase_of_mem (mem_univ x), card_fin]
  rw [he G, he Gᶜ, ← hx,
    ← card_filter_add_card_filter_not (s := univ.erase x) (G.Adj x)]
  congr 2
  ext y
  rw [mem_filter, mem_filter]
  exact and_congr_right fun hy =>
    (G.compl_adj x y).trans (and_iff_right (mem_erase.mp hy).1.symm)

private theorem local_bound {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : G.CliqueFree 3) (h' : Gᶜ.CliqueFree k) (x : Fin n) :
    (univ.filter (G.Adj x)).card < k := by
  by_contra! hf
  obtain ⟨L,hL,hl⟩ := exists_subset_card_eq hf
  refine h' L ⟨?_,hl⟩
  intro y hy z hz hyz
  refine (G.compl_adj y z).mpr ⟨hyz,fun hadj => ?_⟩
  have hp : G.IsNClique 2 {y,z} :=
    ⟨by rw [coe_insert, coe_singleton]; exact isClique_pair.mpr fun _ => hadj, card_pair hyz⟩
  refine h _ (hp.insert (a := x) ?_)
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · exact (mem_filter.mp (hL hy)).2
  · rw [mem_singleton.mp hw]
    exact (mem_filter.mp (hL hz)).2

private theorem six : classicalRamsey 3 3 ≤ 6 := by
  classical
  by_contra! h
  obtain ⟨G,hr,hb⟩ := critical 3 3 (by decide) (by decide)
  let x : Fin (classicalRamsey 3 3 - 1) := ⟨0,by omega⟩
  have ht := degree_sum G x
  have hl := local_bound hr hb x
  have hu := local_bound hb (by rwa [compl_compl] : Gᶜᶜ.CliqueFree 3) x
  omega

private theorem handshake (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ m : ℕ, (∑ x, (univ.filter (G.Adj x)).card) = m + m := by
  let f (x y : Fin n) := if G.Adj x y ∧ x < y then 1 else 0
  refine ⟨∑ x, ∑ y, f x y, ?_⟩
  have hswap : (∑ x, ∑ y, f y x) = ∑ x, ∑ y, f x y := sum_comm
  calc
    _ = ∑ x, ∑ y, (f x y + f y x) := by
      refine sum_congr rfl fun x _ => ?_
      rw [card_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : G.Adj x y
      · rcases lt_or_gt_of_ne h.ne with hlt | hgt
        · simp [f,h,h.symm,hlt,not_lt_of_ge hlt.le]
        · simp [f,h,h.symm,hgt,not_lt_of_ge hgt.le]
      · have h' : ¬ G.Adj y x := fun a => h a.symm
        simp [f,h,h']
    _ = _ := by simp only [sum_add_distrib]; rw [hswap]

theorem _root_.Erdos1015.ramsey_four_three_upper : classicalRamsey 4 3 ≤ 9 := by
  classical
  by_contra! h
  obtain ⟨G,hr,hb⟩ := critical 4 3 (by decide) (by decide)
  have regular (x : Fin (classicalRamsey 4 3 - 1)) :
      (univ.filter (G.Adj x)).card = 5 ∧ classicalRamsey 4 3 - 1 = 9 := by
    have ht := degree_sum G x
    have hu := local_bound hb (by rwa [compl_compl] : Gᶜᶜ.CliqueFree 4) x
    have hl : (univ.filter (G.Adj x)).card < 6 := by
      by_contra! h6
      rcases ramsey G (univ.filter (G.Adj x)) 3 3 (six.trans h6) with
        ⟨L,hL,hc⟩ | ⟨L,_,hc⟩
      · exact hr _ (hc.insert (fun y hy => (mem_filter.mp (hL hy)).2))
      · exact hb L hc
    omega
  obtain ⟨m,hm⟩ := handshake G
  rw [sum_const_nat (m := 5) (fun x _ => (regular x).1), card_fin,
    (regular ⟨0,by omega⟩).2] at hm
  omega

end Four

theorem ramsey_four_gap : classicalRamsey 4 3 + 8 ≤ classicalRamsey 4 4 := by
  have := ramsey_four_three_upper
  have := ramsey_four_four_lower
  omega

end Erdos1015

#print axioms Erdos1015.ramsey_four_four_lower
#print axioms Erdos1015.ramsey_four_three_upper
#print axioms Erdos1015.ramsey_four_gap
