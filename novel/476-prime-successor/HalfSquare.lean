import FullVeto

namespace PrimeRota.Two
open Finset Equiv Matrix ThreeMarks
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]
set_option maxHeartbeats 1200000

theorem half_square_scores (hp5 : 5 ≤ p) {a b : D} (ab : a ≠ b)
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) :
    (p+1) * ((p+1)/2) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  have h : 2 < p := by omega
  have coef : (W a b a b b a : K) = 2 * (M a b a b : K) := by
    have v := congrArg (fun z : ℤ => (z:K)) (integer_swap (even_size h) ab ab)
    simpa [ZMod.card] using v
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let d := fun x i => B x i * Y i x
  let C := fun x i => S.filter (fun r => r.symm x = i)
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  have absent (x i j y : D) (ij : i ≠ j) (xy : x ≠ y)
      (miss : y ∉ (C x i).image (fun r => r j)) : d x j + d y i = 0 := by
    have z := blank_two (x := x) (y := y) ab ij nb by' (by
      intro r hr e f
      exact miss (mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,
        r.symm_apply_eq.mpr e.symm⟩,f⟩))
    have t := two_slots h ab ij xy by'
    dsimp only at t
    rw [z,coef,sub_self] at t
    apply (mul_eq_zero.mp (show 2 * (M a b a b : K) * (d x j + d y i) = 0 by
      unfold d
      simpa only [zero_mul,mul_zero,sub_zero,zero_add,add_zero] using t.symm)).resolve_left
    exact mul_ne_zero (odd_ne K h) (M_ne K h a b a b ab ab)
  have total (x : D) (large : ∀ i : D, (p+1)/2 ≤ (C x i).card) :
      (p+1)*((p+1)/2) ≤ S.card := by
    have z := sum_le_sum (s := univ) (f := fun _ => (p+1)/2)
      (g := fun i => (C x i).card) (fun i _ => large i)
    unfold C at z
    rw [sum_card_fiberwise_eq_card_filter] at z
    rw [sum_const, sz, smul_eq_mul] at z
    simpa using z
  by_cases diff : ∃ x j k, d x j ≠ d x k
  · obtain ⟨x,j,k,ne⟩ := diff
    by_cases rich : ∀ i : D, ∃ r s, i ≠ r ∧ i ≠ s ∧ d x r ≠ d x s
    · apply total x
      intro i
      obtain ⟨r,s,ir,is',rs⟩ := rich i
      let U := fun t : D => (C x i).image (fun v => v t)
      have sub : univ.erase x ⊆ U r ∪ U s := by
        intro y hy
        have xy := (mem_erase.mp hy).1.symm
        by_contra bad
        rw [mem_union,not_or] at bad
        exact rs (add_right_cancel ((absent x i r y ir xy bad.1).trans
          (absent x i s y is' xy bad.2).symm))
      have le := (card_le_card sub).trans (card_union_le _ _)
      rw [card_erase_of_mem (mem_univ _),sz] at le
      have u : (U r).card ≤ (C x i).card := card_image_le
      have v : (U s).card ≤ (C x i).card := card_image_le
      omega
    push Not at rich
    obtain ⟨q,constant⟩ := rich
    have cost (i : D) (iq : i ≠ q) : p-1 ≤ (C x i).card := by
      have same (r : D) (rq : r ≠ q) : d x r = d x i := constant r i rq.symm iq.symm
      have special : d x q ≠ d x i := by
        intro eq
        have all (r : D) : d x r = d x i := by
          by_cases rq : r=q
          · rw [rq,eq]
          exact same r rq
        exact ne ((all j).trans (all k).symm)
      by_cases good : ∃ y, x ≠ y ∧ d x i + d y i ≠ 0
      · obtain ⟨y,xy,nz⟩ := good
        have sub : (univ.erase q).erase i ⊆ (C x i).image (fun r => r.symm y) := by
          intro t ht
          have it := (mem_erase.mp ht).1.symm
          have tq := (mem_erase.mp (mem_erase.mp ht).2).1
          have hit : y ∈ (C x i).image (fun r => r t) := by
            by_contra miss
            exact nz (by rw [← same t tq]; exact absent x i t y it xy miss)
          obtain ⟨r,hr,e⟩ := mem_image.mp hit
          exact mem_image.mpr ⟨r,hr,r.symm_apply_eq.mpr e.symm⟩
        have le := (card_le_card sub).trans card_image_le
        rw [card_erase_of_mem (mem_erase.mpr ⟨iq,mem_univ _⟩),
          card_erase_of_mem (mem_univ _),sz] at le
        omega
      push Not at good
      have sub : univ.erase x ⊆ (C x i).image (fun r => r q) := by
        intro y hy
        have xy := (mem_erase.mp hy).1.symm
        by_contra miss
        exact special (add_right_cancel ((absent x i q y iq xy miss).trans (good y xy).symm))
      have le := (card_le_card sub).trans card_image_le
      rw [card_erase_of_mem (mem_univ _),sz] at le
      omega
    have e : (univ.erase q).card = p := by rw [card_erase_of_mem (mem_univ _),sz]; omega
    have z := sum_le_sum (s := univ.erase q) (f := fun _ => p-1)
      (g := fun i => (C x i).card) (fun i hi => cost i (mem_erase.mp hi).1)
    unfold C at z
    rw [sum_card_fiberwise_eq_card_filter] at z
    have le : p*(p-1) ≤ S.card := by simpa [e] using z.trans (card_filter_le _ _)
    apply le_trans _ le
    nlinarith [Nat.mul_le_mul_left p hp5, Nat.sub_add_cancel (show 1 ≤ p by omega),
      Nat.mul_le_mul_left (p+1) (show 2*((p+1)/2) ≤ p+1 by omega),
      congrArg (fun t : ℕ => p*t) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  push Not at diff
  have flat (x i : D) : d x i = 1 := by
    have t : ∑ j, d x j = 1 := by
      unfold d
      rw [← Matrix.mul_apply,by',one_apply_eq]
    rw [sum_congr rfl (fun j _ => diff x j i),sum_const,sz,nsmul_eq_mul] at t
    simpa using t
  apply total a
  intro i
  obtain ⟨j,ji⟩ := exists_ne i
  have sub : univ.erase a ⊆ (C a i).image (fun r => r j) := by
    intro y hy
    by_contra miss
    have z := absent a i j y ji.symm (mem_erase.mp hy).1.symm miss
    rw [flat,flat,one_add_one_eq_two] at z
    exact odd_ne K h z
  have le := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),sz] at le
  omega

theorem half_square_veto (h : 5 ≤ p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (ban : Finset (Perm D)) (small : ban.card < (p+1) * ((p+1)/2)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := half_square_scores h ab ne inv
  apply veto_from_score_bound (by omega) ab A B ha ban
  exact small.trans_le count


end PrimeRota.Two
#print axioms PrimeRota.Two.half_square_scores
#print axioms PrimeRota.Two.half_square_veto
