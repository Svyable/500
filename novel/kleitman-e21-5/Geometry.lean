import Base
set_option maxHeartbeats 0
namespace K21
abbrev Valid (x : Nat) := x < 2097152
def W (h x : Nat) := pc x + pc (x &&& h)
def Copy (F : List Nat) := ∃ h, Valid h ∧ pc h = 3 ∧ ∀ x, Valid x → (x ∈ F ↔ 5 ≤ W h x)

theorem ds {x y : Nat} (d : Disj x y) : Disj y x := by
  unfold Disj at *; rwa [Nat.and_comm]
theorem dor {x y z : Nat} (d : Disj x (y ||| z)) : Disj x y ∧ Disj x z := by
  have t := not_both_of_disj d
  constructor <;> apply disj_of_not_both <;> intro k hk <;>
    apply t k <;> simp [Nat.testBit_or,hk.1,hk.2]
theorem vor {x y : Nat} (l : Valid x) (r : Valid y) : Valid (x ||| y) :=
  Nat.or_lt_two_pow (n := 21) l r
theorem vbit {i : Nat} (hi : i < 21) : Valid (2^i) :=
  Nat.pow_lt_pow_right (a:=2) (n:=21) (by decide) hi
theorem dp {x i : Nat} : Disj x (2^i) ↔ x.testBit i = false := by
  constructor
  · intro d
    have t := not_both_of_disj d i
    simpa [Nat.testBit_two_pow_self] using t
  · intro e; apply disj_of_not_both; intro k
    by_cases h : i = k
    · subst k; simp [e]
    · simp [h]
theorem bitpc {i : Nat} (hi : i < 21) : pc (2^i) = 1 := by
  have h : (List.range 21).all (fun j => pc (2^j) == 1) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
theorem band (h i : Nat) : 2^i &&& h = if h.testBit i then 2^i else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases e : i = k
  · subst k; cases t : h.testBit i <;> simp [Nat.testBit_and,t]
  · cases t : h.testBit i <;> simp [Nat.testBit_and,e]
theorem Wbit (h : Nat) {i : Nat} (hi : i < 21) :
    W h (2^i) = if h.testBit i then 2 else 1 := by
  unfold W; rw [bitpc hi,band]; cases h.testBit i <;> simp [bitpc hi,show pc 0 = 0 by decide]
theorem Wzero (h : Nat) : W h 0 = 0 := by simp [W,show pc 0 = 0 by decide]
theorem Wadd (h : Nat) {a b : Nat} (d : Disj a b) :
    W h (a ||| b) = W h a + W h b := by
  have dd : Disj (a &&& h) (b &&& h) := by
    apply disj_of_not_both; intro k
    have := not_both_of_disj d k
    simp only [Nat.testBit_and,Bool.and_eq_true]; grind
  unfold W; rw [pc_or_of_disj d,Nat.and_or_distrib_right,pc_or_of_disj dd]; omega
theorem Wsym (h x : Nat) : W h x + pc h = W x h + pc x := by
  unfold W; rw [Nat.and_comm]; omega
theorem Wunion (h a b : Nat) : W h (a ||| b) ≤ W h a + W h b := by
  have le (x y : Nat) : pc (x ||| y) ≤ pc x + pc y := by
    rw [pc_eq_sum,pc_eq_sum,pc_eq_sum,← sum_add_map_nat]
    apply sum_le_sum_nat
    intro k _
    rw [Nat.testBit_or]
    cases x.testBit k <;> cases y.testBit k <;> decide
  unfold W; rw [Nat.and_or_distrib_right]
  have := le a b
  have := le (a &&& h) (b &&& h)
  omega

theorem splitBit {a i : Nat} (ha : Valid a) (hi : i < 21) (t : a.testBit i = true) :
    ∃ b, Valid b ∧ Disj b (2^i) ∧ a = b ||| 2^i := by
  refine ⟨a ^^^ 2^i,Nat.xor_lt_two_pow (n:=21) ha (vbit hi),dp.mpr ?_,?_⟩
  · simp [Nat.testBit_xor,t]
  · apply Nat.eq_of_testBit_eq; intro k
    by_cases e : i = k
    · subst k; simp [Nat.testBit_or,t]
    · simp [Nat.testBit_or,Nat.testBit_xor,e]

theorem rest (h : Nat) (vh : Valid h) (ph : pc h = 3) {a : Nat} (va : Valid a) :
    ∃ b, Valid b ∧ Disj b a ∧ W h b + W h a = 24 := by
  have full : ∀ k, (2097151 : Nat).testBit k = decide (k < 21) := by
    intro k
    by_cases t : k < 21
    · have hc : (List.range 21).all (fun j => (2097151 : Nat).testBit j) = true := by decide +kernel
      simpa [t] using List.all_eq_true.mp hc k (List.mem_range.mpr t)
    · have le : 2097151 < 2^k := Nat.lt_of_lt_of_le (by decide : 2097151 < 2^21)
        (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow le,t]
  have bit (z : Nat) (vz : Valid z) (k : Nat) (hk : ¬ k < 21) : z.testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le vz (Nat.pow_le_pow_right (n:=2) (i:=21) (by decide) (by omega)))
  let b := 2097151 ^^^ a
  have d : Disj b a := by
    apply disj_of_not_both; intro k
    by_cases t : k < 21
    · simp [b,Nat.testBit_xor,full,t]
    · simp [bit a va k t]
  have u : b ||| a = 2097151 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases t : k < 21
    · cases e : a.testBit k <;> simp [b,Nat.testBit_xor,Nat.testBit_or,full,t,e]
    · simp [b,Nat.testBit_xor,Nat.testBit_or,full,t,bit a va k t]
  have v : 2097151 &&& h = h := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases t : k < 21
    · simp [Nat.testBit_and,full,t]
    · simp [Nat.testBit_and,bit h vh k t]
  refine ⟨b,Nat.xor_lt_two_pow (n:=21) (by decide) va,d,?_⟩
  rw [← Wadd h d,u,W,v,ph,show pc 2097151 = 21 by decide]

theorem pick (h : Nat) {a : Nat} (va : Valid a) (t : Nat)
    (ht : t + 2 * pc (a &&& h) ≤ W h a) :
    ∃ b c, Valid b ∧ Valid c ∧ Disj b c ∧ a = b ||| c ∧ W h b = t := by
  induction t generalizing a with
  | zero => exact ⟨0,a,by decide,va,by simp [Disj],by simp,Wzero h⟩
  | succ t ih =>
    have hv : ∃ i, i < 21 ∧ a.testBit i = true ∧ h.testBit i = false := by
      apply Classical.byContradiction; intro neg
      have e : a &&& h = a := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and]
        by_cases hk : k < 21
        · have : ¬ (a.testBit k = true ∧ h.testBit k = false) :=
            fun hh => neg ⟨k,hk,hh⟩
          cases ea : a.testBit k <;> cases eh : h.testBit k <;> simp_all
        · have ee : a.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le va (Nat.pow_le_pow_right (n:=2) (i:=21) (by decide) (by omega)))
          simp [ee]
      unfold W at ht; rw [e] at ht; omega
    obtain ⟨i,hi,ai,hhi⟩ := hv
    obtain ⟨r,vr,d,ar⟩ := splitBit va hi ai
    have eq : a &&& h = r &&& h := by rw [ar,Nat.and_or_distrib_right,band]; simp [hhi]
    rw [eq,ar,Wadd h d,Wbit h hi,ite_eq_right (by simp [hhi])] at ht
    obtain ⟨b,c,vb,vc,bc,er,wb⟩ := ih vr (by omega)
    rw [er] at d
    obtain ⟨ib,ic⟩ := dor (ds d)
    refine ⟨b ||| 2^i,c,vor vb (vbit hi),vc,disj_or_left bc ic,?_,?_⟩
    · rw [ar,er,Nat.or_assoc,Nat.or_assoc,Nat.or_comm c]
    · rw [Wadd h (ds ib),wb,Wbit h hi]; simp [hhi]
end K21
