import Quadratic
import Flow

/-! Retain both marks in the actual signed sum. The sign-ratio regime,
rather than being an obstruction, forces a stronger cancellation law. -/
namespace PrimeRota.Two
open Finset Matrix Equiv ThreeMarks
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- Two-mark version of the certified one-mark sum identity. -/
lemma pair_weight {a b i j : I} (ab : a ≠ b) (ij : i ≠ j)
    (B Y : Matrix I I K) (by' : B * Y = 1) (x y : I) :
    (∑ r : Perm I with r i = x ∧ r j = y, placed (couple a b 1 B r)) =
      (∏ k, (if k = b then B else 1).det) *
        placed (grid a b i j (proj B Y x) (proj B Y y)) := by
  let U : I → Matrix I I K := fun k => if k = b then B else 1
  let G : Cells I K := fun k l => U k * grid a b i j (proj B Y x) (proj B Y y) k l
  change _ = (∏ k, (U k).det) * _
  rw [← transfer]
  change _ = placed G
  have lock_proj (z : I) : B * proj B Y z = lock B z := by
    ext u v
    have eq : (B * proj B Y z) u v = (B * Y) u z * B z v := by
      simp only [proj,Matrix.mul_apply,of_apply,sum_mul,mul_assoc]
    rw [eq,by']
    by_cases uz : u = z <;> simp [lock,Matrix.one_apply,uz]
  have e : G b i = lock B x := by
    simp [G,U,grid,ab.symm,lock_proj]
  have e' : G b j = lock B y := by
    simp [G,U,grid,ab.symm,ij.symm,lock_proj]
  have part (r : Perm I) (hr : r i = x ∧ r j = y) :
      couple a b 1 B r = freeze {b} G (reset {b} (fun _ => r)) := by
    funext k l
    by_cases ka : k = a
    · subst k; simp [couple,freeze,G,U,ab,grid]
    by_cases kb : k = b
    · subst k
      by_cases li : l = i
      · subst l
        ext u v
        by_cases ux : u = x <;> simp [freeze,couple,reset,e,ab.symm,lock,hr.1,ux]
      by_cases lj : l = j
      · subst l
        ext u v
        by_cases uy : u = y <;> simp [freeze,couple,reset,e',ab.symm,lock,hr.2,uy]
      simp [couple,freeze,reset,G,U,ab.symm,grid,li,lj]
    · simp [couple,freeze,G,U,ka,kb,grid]
  have restr (r : Perm I) (q : Board I) :
      reset ({b} : Finset I) (fun _ => r) = reset {b} q ↔ r = q b := by
    constructor
    · intro h
      simpa [reset] using congrFun h b
    · intro h
      funext k
      by_cases kb : k = b
      · subst k; simp [reset,h]
      · simp [reset,kb]
  simp only [placed]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ r : Perm I with r i = x ∧ r j = y, sg K q *
        (if r = q b then ∏ l, (col G q l).det else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [part r (mem_filter.mp hr).2,cols]
      simp only [restr]
    _ = _ := by
      rw [← mul_sum]
      by_cases hi : q b i = x
      · by_cases hj : q b j = y
        · simp [hi,hj]
        have z : (col G q j).det = 0 := by
          apply det_eq_zero_of_column_eq_zero b
          intro u
          simp [ThreeMarks.col,e',lock,hj]
        simp [prod_eq_zero (f := fun l => (col G q l).det) (mem_univ j) z]
      · have z : (col G q i).det = 0 := by
          apply det_eq_zero_of_column_eq_zero b
          intro u
          simp [ThreeMarks.col,e,lock,hi]
        simp [prod_eq_zero (f := fun l => (col G q l).det) (mem_univ i) z]

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable [CharP K p]
set_option maxHeartbeats 1200000

theorem flow_scores (h : 2 < p) {a b : D} (ab : a ≠ b)
    (coef : (W a b a b b a : K) = 2 * (M a b a b : K))
    {B Y : Matrix D D K} (nb : B.det ≠ 0) (by' : B * Y = 1) :
    p * (p-1) ≤ (univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)).card := by
  let w := fun r : Perm D => placed (couple a b 1 B r)
  let S := univ.filter (fun r : Perm D => placed (couple a b 1 B r) ≠ 0)
  let d := fun x i => B x i * Y i x
  let C := fun x i => S.filter (fun r => r.symm x = i)
  have sz : (univ : Finset D).card = p+1 := by simp [ZMod.card]
  let u := ∏ k : D, (if k = b then B else 1).det
  have nu : u ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k _
    by_cases e : k = b <;> simp [e,nb]
  let m := (M a b a b : K)
  have nm : m ≠ 0 := M_ne K h a b a b ab ab
  have value (x i j y : D) (ij : i ≠ j) (xy : x ≠ y) :
      (∑ r ∈ C x i with r j = y, w r) = u * (m * (d x j + d y i)) := by
    have e : (C x i).filter (fun r => r j = y) =
        (univ.filter (fun r : Perm D => r i = x ∧ r j = y)).filter (fun r => w r ≠ 0) := by
      ext r
      simp only [C,S,w,mem_filter,mem_univ,true_and,r.symm_apply_eq]
      grind
    have trim (T : Finset (Perm D)) : (∑ r ∈ T with w r ≠ 0, w r) = ∑ r ∈ T, w r := by
      apply sum_subset (filter_subset _ _)
      intro r hr hn
      by_contra ne
      exact hn (mem_filter.mpr ⟨hr,ne⟩)
    rw [e,trim]
    unfold w
    rw [pair_weight ab ij B Y by' x y]
    have t := two_slots h ab ij xy by'
    dsimp only at t
    rw [coef,sub_self] at t
    refine congrArg (fun z => u*z) ?_
    apply mul_left_cancel₀ (odd_ne K h)
    unfold m d
    linear_combination t
  have total (x q : D) (large : ∀ i : D, i ≠ q → p-1 ≤ (C x i).card) :
      p * (p-1) ≤ S.card := by
    have e : (univ.erase q).card = p := by rw [card_erase_of_mem (mem_univ _),sz]; omega
    have z := sum_le_sum (s := univ.erase q) (f := fun _ => p-1)
      (g := fun i => (C x i).card) (fun i hi => large i (mem_erase.mp hi).1)
    unfold C at z
    rw [sum_card_fiberwise_eq_card_filter] at z
    simpa [e] using z.trans (card_filter_le _ _)
  by_cases diff : ∃ x j k, d x j ≠ d x k
  · obtain ⟨x,j,k,ne⟩ := diff
    have jk : j ≠ k := by intro eq; exact ne (by rw [eq])
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
      (show ({j,k} : Finset D).card < (univ : Finset D).card by rw [sz]; simp [jk]; omega)
    simp at hl
    have bound (i r s : D) (ir : i ≠ r) (is' : i ≠ s) (rs : d x r ≠ d x s) :
        p-1 ≤ (C x i).card := by
      have dom (v : Perm D) (hv : v ∈ C x i) (t : D) (it : i ≠ t) : v t ∈ univ.erase x := by
        have q : x = v i := v.symm_apply_eq.mp (mem_filter.mp hv).2
        exact mem_erase.mpr ⟨by rw [q]; exact v.injective.ne it.symm,mem_univ _⟩
      apply Flow.divergence (p := p) (univ.erase x) (C x i)
        (fun v => v r) (fun v => v s) w (by omega)
        (by rw [card_erase_of_mem (mem_univ _),sz]; omega)
        (fun v hv => ⟨dom v hv r ir,dom v hv s is'⟩)
        (mul_ne_zero nu (mul_ne_zero nm (sub_ne_zero.mpr rs)))
      intro y hy
      have xy := (mem_erase.mp hy).1.symm
      rw [value x i r y ir xy,value x i s y is' xy]
      ring
    by_cases e : d x l = d x j
    · apply total x k
      intro i ik
      by_cases ij : i = j
      · subst i; exact bound j l k (Ne.symm hl.1) jk (by rwa [e])
      exact bound i j k ij ik ne
    apply total x j
    intro i ij
    by_cases ik : i = k
    · subst i; exact bound k l j (Ne.symm hl.2) jk.symm e
    exact bound i j k ij ik ne
  push Not at diff
  have flat (x i : D) : d x i = 1 := by
    have t : ∑ j, d x j = 1 := by
      unfold d
      rw [← Matrix.mul_apply,by',one_apply_eq]
    rw [sum_congr rfl (fun j _ => diff x j i),sum_const,sz,nsmul_eq_mul] at t
    simpa using t
  apply total a b
  intro i _
  obtain ⟨j,ji⟩ := exists_ne i
  have sub : univ.erase a ⊆ (C a i).image (fun r => r j) := by
    intro y hy
    by_contra miss
    have e := value a i j y ji.symm (mem_erase.mp hy).1.symm
    have z : (∑ v ∈ C a i with v j = y, w v) = 0 := by
      apply sum_eq_zero
      intro v hv
      exact (miss (mem_image.mpr ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)).elim
    rw [z,flat,flat,one_add_one_eq_two] at e
    exact mul_ne_zero nu (mul_ne_zero nm (odd_ne K h)) e.symm
  have le := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ _),sz] at le
  omega

theorem flow_veto (h : 2 < p) {a b : D} (ab : a ≠ b)
    (A B : Matrix D D K) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (coef : (W a b a b b a : K) = 2 * (M a b a b : K))
    (ban : Finset (Perm D)) (small : ban.card < p * (p-1)) :
    ∃ r : Perm D, r ∉ ban ∧ Wins (p-1) {a,b}
        (Function.update (Function.update (fun _ => 1) a A) b B)
        (Function.update (fun _ => 1) b r) := by
  have ne : (B * A⁻¹).det ≠ 0 := by
    rw [det_mul]
    refine mul_ne_zero hb (right_ne_zero_of_mul (a := A.det) ?_)
    rw [← det_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),det_one]
    exact one_ne_zero
  have inv := mul_nonsing_inv (B*A⁻¹) (isUnit_iff_ne_zero.mpr ne)
  have count := flow_scores h ab coef ne inv
  apply veto_from_score_bound (by omega) ab A B ha ban
  exact small.trans_le count

end PrimeRota.Two
