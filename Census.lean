module

public import Packing
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-! Count ordered pairs agreeing on a projection in two ways. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

def Avoids (q x : W n) := ∀ i, x i ≠ q i
def Hits (q : W n) (i : Fin n) (x : W n) := x i = q i ∧ ∀ j, j ≠ i → x j ≠ q j
def Agree (I : Finset (Fin n)) (x y : W n) := ∀ i ∈ I, x i = y i
noncomputable def box (C : Finset (W n)) (q : W n) := C.filter (Avoids q)
noncomputable def row (C : Finset (W n)) (q : W n) (i : Fin n) := C.filter (Hits q i)
noncomputable def coll (C : Finset (W n)) (I : Finset (Fin n)) : ℚ :=
  ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ Agree I x y then 1 else 0

theorem offdiag {α : Type} [DecidableEq α] (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ P x ∧ P y then (1:ℚ) else 0) =
      ((S.filter P).card : ℚ)^2 - (S.filter P).card := by
  let T := S.filter P
  have eq : (∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ P x ∧ P y then (1:ℚ) else 0) =
      ∑ x ∈ T, ∑ y ∈ T, ((1:ℚ) - if x = y then 1 else 0) := by
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_filter]
    by_cases px : P x
    · rw [ite_eq_left px]
      apply sum_congr rfl
      intro y _
      by_cases h : x = y <;> by_cases py : P y <;> simp [h,px,py]
    · simp [px]
  rw [eq]
  have e (x : α) (hx : x ∈ T) :
      (∑ y ∈ T, ((1:ℚ) - if x = y then 1 else 0)) = T.card - (1:ℚ) := by
    simp [sum_sub_distrib,hx]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
  unfold T
  ring

theorem box_size (h : Trifferent C) (q : W n) : (box C q).card ≤ 2 := by
  by_contra! hh
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (box C q).card by omega)
  obtain ⟨z,hz,zy⟩ := exists_mem_ne (s := (box C q).erase x)
    (by rw [card_erase_of_mem hx]; omega) y
  obtain ⟨zx,hz⟩ := mem_erase.mp hz
  obtain ⟨mx,ax⟩ := mem_filter.mp hx
  obtain ⟨my,ay⟩ := mem_filter.mp hy
  obtain ⟨mz,az⟩ := mem_filter.mp hz
  obtain ⟨i,hr⟩ := h x mx y my z mz xy zx.symm zy.symm
  exact three _ _ _ _ (ax i) (ay i) (az i) hr

theorem row_size (h : Trifferent C) (q : W n) (i : Fin n) :
    ((row C q i).card : ℚ)^2 - (row C q i).card = 2 * (if PairAt C q i then 1 else 0) := by
  have mem (x : W n) : x ∈ row C q i ↔ Touch C q i x := by
    rw [row,mem_filter]
    exact ⟨fun ⟨m,e,f⟩ => ⟨m,e,f⟩, fun t => ⟨t.mem,t.hit,t.miss⟩⟩
  by_cases p : PairAt C q i
  · rw [ite_eq_left p]
    obtain ⟨x,y,hx,hy,xy⟩ := p
    have eq : row C q i = {x,y} := by
      ext z
      simp only [mem,mem_insert,mem_singleton]
      exact ⟨fun hz => unique_touch h hx hy hz xy, by rintro (rfl|rfl) <;> assumption⟩
    simp [eq,xy]; norm_num
  · have le : (row C q i).card ≤ 1 := by
      refine card_le_one.mpr fun x mx y my => ?_
      by_contra e
      exact p ⟨x,y,(mem x).mp mx,(mem y).mp my,e⟩
    rw [ite_eq_right p]
    interval_cases (row C q i).card <;> norm_num

theorem avoid_count (x y : W n) :
    (univ.filter fun q => Avoids q x ∧ Avoids q y).card =
      (univ.filter fun I => Agree I x y).card := by
  let E := univ.filter fun i => x i = y i
  let T := fun i => ((univ : Finset (Fin 3)).erase (x i)).erase (y i)
  have e : (univ.filter fun q => Avoids q x ∧ Avoids q y) = Fintype.piFinset T := by
    apply Finset.ext; intro q; rw [mem_filter]
    simp [Avoids,Fintype.mem_piFinset,T,forall_and,ne_comm,and_comm]
  have f : (univ.filter fun I => Agree I x y) = E.powerset := by
    apply Finset.ext; intro I; rw [mem_filter]
    simp [Agree,E,subset_iff]
  rw [e,f,Fintype.card_piFinset,card_powerset]
  have each (i : Fin n) : (T i).card = if x i = y i then 2 else 1 := by
    by_cases he : x i = y i
    · simp [T,he,card_erase_of_mem]
    · unfold T
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩),
        card_erase_of_mem (mem_univ _),ite_eq_right he]
      simp
  simp only [each,← prod_filter,prod_const,E]

theorem hit_count (x y : W n) (i : Fin n) :
    (univ.filter fun q => Hits q i x ∧ Hits q i y).card =
      (univ.filter fun I => i ∈ I ∧ Agree I x y).card := by
  by_cases he : x i = y i
  · let E := (univ.filter fun j => x j = y j).erase i
    let T := fun j => if i = j then ({x i} : Finset (Fin 3)) else
      ((univ : Finset (Fin 3)).erase (x j)).erase (y j)
    have e : (univ.filter fun q => Hits q i x ∧ Hits q i y) = Fintype.piFinset T := by
      apply Finset.ext; intro q; rw [mem_filter]
      simp only [mem_univ,true_and,Fintype.mem_piFinset,Hits,T]
      constructor
      · rintro ⟨⟨h,hx⟩,_,hy⟩ j
        by_cases ij : i = j
        · subst j; simp [h]
        simp [ij,Ne.symm (hx j (Ne.symm ij)),Ne.symm (hy j (Ne.symm ij))]
      intro h
      have hi : x i = q i := by simpa [eq_comm] using h i
      refine ⟨⟨hi,fun j hj => ?_⟩,he.symm.trans hi,fun j hj => ?_⟩
      · have := h j
        simp [hj.symm] at this
        exact Ne.symm this.2
      · have := h j
        simp [hj.symm] at this
        exact Ne.symm this.1
    have f : (univ.filter fun I => i ∈ I ∧ Agree I x y) = E.powerset.image (insert i) := by
      apply Finset.ext; intro I; rw [mem_filter]
      simp only [mem_univ,true_and,mem_image,mem_powerset]
      constructor
      · rintro ⟨hi,ha⟩
        exact ⟨I.erase i, fun j hj => mem_erase.mpr ⟨(mem_erase.mp hj).1,
          mem_filter.mpr ⟨mem_univ _,ha j (mem_erase.mp hj).2⟩⟩,insert_erase hi⟩
      rintro ⟨J,hJ,rfl⟩
      refine ⟨mem_insert_self ..,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|m
      · exact he
      exact (mem_filter.mp (mem_erase.mp (hJ m)).2).2
    have inj : Set.InjOn (fun s : Finset (Fin n) => insert i s) (↑E.powerset : Set (Finset (Fin n))) := by
      intro I mi J mj eq
      have aux (U : Finset (Fin n)) (m : U ∈ E.powerset) : i ∉ U :=
        fun h => (mem_erase.mp (mem_powerset.mp m h)).1 rfl
      simpa [aux I mi,aux J mj] using congrArg (fun s : Finset (Fin n) => s.erase i) eq
    rw [e,f,Fintype.card_piFinset,card_image_of_injOn inj,card_powerset]
    have each (j : Fin n) : (T j).card = if j ∈ E then 2 else 1 := by
      by_cases ij : i = j
      · subst j; simp [T,E]
      by_cases eq : x j = y j
      · simp [T,E,ij,Ne.symm ij,eq,card_erase_of_mem]
      · unfold T
        rw [ite_eq_right ij,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩),
          card_erase_of_mem (mem_univ _)]
        simp [E,eq]
    simp only [each,← prod_filter,prod_const]
    simp
  · have e (q : W n) : ¬ (Hits q i x ∧ Hits q i y) :=
      fun t => he (t.1.1.trans t.2.1.symm)
    have f (I : Finset (Fin n)) : ¬ (i ∈ I ∧ Agree I x y) := fun t => he (t.2 i t.1)
    simp [e,f]

/-- Exchange projection and mask counts without division by the code size. -/
theorem exchange (C : Finset (W n)) (P : W n → W n → Prop) (R : Finset (Fin n) → Prop) [DecidablePred R]
    (counts : ∀ x y, (univ.filter fun q => P q x ∧ P q y).card =
      (univ.filter fun I => R I ∧ Agree I x y).card) :
    (∑ I, if R I then coll C I else 0) =
      ∑ q, (((C.filter (P q)).card : ℚ)^2 - (C.filter (P q)).card) := by
  calc
    _ = ∑ I, ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ R I ∧ Agree I x y then (1:ℚ) else 0 := by
        apply sum_congr rfl
        intro I _
        by_cases p : R I <;> simp [p,coll]
    _ = ∑ q, ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ P q x ∧ P q y then (1:ℚ) else 0 := by
        conv_lhs => rw [sum_comm]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro x _
        conv_lhs => rw [sum_comm]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro y _
        by_cases e : x = y
        · simp [e]
        simp only [e,ne_eq,not_false_eq_true,true_and,sum_boole,counts]
    _ = _ := sum_congr rfl fun q _ => offdiag C (P q)

theorem contact_moment (h : Trifferent C) :
    (∑ I, (I.card : ℚ) * coll C I) = 2 * (contacts C : ℚ) := by
  have one (i : Fin n) : (∑ I, if i ∈ I then coll C I else 0) =
      ∑ q : W n, 2 * (if PairAt C q i then (1:ℚ) else 0) := by
    rw [exchange C (fun q => Hits q i) (fun I => i ∈ I) (fun x y => hit_count x y i)]
    exact sum_congr rfl fun q _ => row_size h q i
  have eq (I : Finset (Fin n)) :
      (I.card : ℚ) * coll C I = ∑ i, if i ∈ I then coll C I else 0 := by
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (fun I _ => eq I),sum_comm,sum_congr rfl (fun i _ => one i),sum_comm]
  unfold contacts
  simp only [← mul_sum,sum_boole,dirs,Int.cast_sum,Int.cast_natCast]

theorem incidence (C : Finset (W n)) :
    (∑ q, ((box C q).card : ℚ)) = (C.card : ℚ) * 2^n := by
  have each (x : W n) : (univ.filter fun q => Avoids q x).card = 2^n := by
    simpa [Agree, Fintype.card_finset] using avoid_count x x
  unfold box
  simp only [← sum_boole]
  rw [sum_comm]
  simp only [sum_boole,each,Nat.cast_pow,Nat.cast_ofNat,sum_const,nsmul_eq_mul]

theorem occupancy (h : Trifferent C) :
    2 * ((holes C).card : ℚ) = 2 * 3 ^ n - 2 * C.card * 2^n + ∑ I, coll C I := by
  have occ (q : W n) :
      2 * (if EmptyBox C q then (1:ℚ) else 0) =
      2 - 2 * (box C q).card + (((box C q).card : ℚ)^2 - (box C q).card) := by
    have e : EmptyBox C q ↔ (box C q).card = 0 := by
      rw [card_eq_zero]
      simp only [box,filter_eq_empty_iff,Avoids,EmptyBox]
      push Not
      rfl
    rw [e]
    have := box_size h q
    interval_cases (box C q).card <;> norm_num
  have all : (∑ I, coll C I) = ∑ q, (((box C q).card : ℚ)^2 - (box C q).card) := by
    simpa only [true_and,ite_true,box] using
      exchange C Avoids (fun _ => True) (by simpa only [true_and] using (avoid_count (n := n)))
  unfold holes
  rw [← sum_boole, mul_sum,sum_congr rfl (fun q _ => occ q),sum_add_distrib,
    sum_sub_distrib,← mul_sum,incidence,all,sum_const,nsmul_eq_mul]
  simp only [W,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring

/-- A signed moment for the off-diagonal projection counts. -/
theorem signed_moment (h : Trifferent C) :
    (∑ I, ((I.card : ℚ) - 4) * coll C I) + (deviation C : ℚ)/8 ≤
      8 * 3^n - 8 * C.card * 2^n := by
  have pack : 16 * (contacts C : ℚ) + (deviation C : ℚ) ≤ 64 * ((holes C).card : ℚ) := by
    exact_mod_cast stability h
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  rw [contact_moment h]
  linarith [occupancy h]

end Contact399
