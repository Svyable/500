import TwentyThreeFiniteSound

namespace Erdos600.TwentyThreeFinite
open TwentyThreeCycle

theorem popN_le (n m : Nat) : popN n m≤n := by
  induction n generalizing m with
  | zero => simp [popN]
  | succ n ih =>
    have a := Nat.mod_lt m (by decide : 0<2)
    have b := ih (m/2)
    simp only [popN]
    omega

theorem bit_le_popN (n m j : Nat) (hj : j<n) : bit m j≤popN n m := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [bit,popN]
    | succ j =>
      have h := ih (m/2) j (by omega)
      have eq : bit m (j+1)=bit (m/2) j := by
        unfold bit
        rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^j) 2]
      rw [eq,popN]
      omega

theorem high_type (m : Nat) : rowType m/10=popN 6 (m%64) := by
  unfold rowType
  have h := popN_le 6 (m/64)
  omega

theorem low_type (m : Nat) : rowType m%10=popN 6 (m/64) := by
  unfold rowType
  have h := popN_le 6 (m/64)
  omega

theorem bit_low_six (m j : Nat) (hj : j<6) : bit m j=bit (m%64) j := by
  have a : (m%64).testBit j=m.testBit j := by
    rw [show (64:Nat)=2^6 by decide,Nat.testBit_mod_two_pow]
    simp [hj]
  have h : bit m j<2 := Nat.mod_lt _ (by decide)
  have q : bit (m%64) j<2 := Nat.mod_lt _ (by decide)
  rw [Nat.testBit_to_div_mod,Nat.testBit_to_div_mod] at a
  unfold bit at h q ⊢
  by_cases e : m/2^j%2=1
  · have f : (m%64)/2^j%2=1 := by simpa [e] using a
    omega
  · have f : (m%64)/2^j%2≠1 := by simpa [e] using a
    omega

theorem bit_high_six (m j : Nat) (hj : 6≤j) : bit m j=bit (m/64) (j-6) := by
  unfold bit
  rw [Nat.div_div_eq_div_mul,←show (2:Nat)^6=64 by decide,←Nat.pow_add]
  rw [show 6+(j-6)=j by omega]

/-- A missing bit can only occur in a row type that pays for its
high or low side. This is exactly the residual-population pruning. -/
theorem bit_possible (m j : Nat) (hj : j<12) :
    bit m j≤if 0<(if j<6 then rowType m/10 else rowType m%10) then 1 else 0 := by
  have h : bit m j<2 := Nat.mod_lt _ (by decide)
  by_cases small : j<6
  · rw [if_pos small,high_type]
    have p := bit_le_popN 6 (m%64) j small
    rw [←bit_low_six m j small] at p
    by_cases q : 0<popN 6 (m%64) <;> simp [q] <;> omega
  · rw [if_neg small,low_type]
    have p := bit_le_popN 6 (m/64) (j-6) (by omega)
    rw [←bit_high_six m j (by omega)] at p
    by_cases q : 0<popN 6 (m/64) <;> simp [q] <;> omega

theorem misses_append (a b : List Nat) (j : Nat) :
    misses (a++b) j=misses a j+misses b j := by
  induction a with
  | nil => simp [misses]
  | cons x a ih => simp [misses,List.sum_cons] at ih ⊢;omega

theorem misses_possible (rows : List Nat) (j : Nat) (hj : j<12) :
    misses rows j≤remPossible (rows.map rowType) j := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons m rows ih =>
    have a := bit_possible m j hj
    unfold misses at ih ⊢
    unfold remPossible at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    by_cases q : 0<(if j<6 then rowType m/10 else rowType m%10) <;>
      simp [q] at a ⊢ <;> omega

theorem take_append_split {A : Type} (a b : List A) (n : Nat) :
    (a++b).take n=a.take n++b.take (n-a.length) := by
  induction a generalizing n with
  | nil => simp
  | cons x a ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.cons_append,List.take,List.length_cons,Nat.succ_sub_succ_eq_sub,ih]

theorem drop_append_exact {A : Type} (a b : List A) :
    (a++b).drop a.length=b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [List.drop,ih]

theorem overlap_append (s : Scenario) (a b : List Nat) (j : Nat) :
    overlap s (a++b) j=overlap s a j+overlap s b j := by
  unfold overlap
  rw [List.filter_append,List.length_append]

/-- All magnitude and overlap prefix pruners follow from terminal
column bills and support availability; only the explicit sorting tie
condition remains. No prefix estimate is separately assumed. -/
theorem prefix_pruning (s : Scenario) (a b : List Nat)
    (columns : ∀ j<12,misses (a++b) j=capColumn s j)
    (high : ∀ j<6,misses ((a++b).take s.R) j≤s.R+1-lo s)
    (over : s.special≠6→∀ j<6,overlap s (a++b) j≤1)
    (tie : (if a.length≤1 then true else
      let i := a.length-1
      if flag s (i-1)=flag s i ∧ ((a++b).map rowType)[i-1]?.getD 0=((a++b).map rowType)[i]?.getD 0 then
        decide (a[i-1]?.getD 0≤a[i]?.getD 0)
      else true)=true) :
    partialOK s ((a++b).map rowType) a=true := by
  unfold partialOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,tie⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hj' := List.mem_range.mp hj
    have q := columns j hj'
    rw [misses_append] at q
    have rem := misses_possible b j hj'
    rw [List.map_append,←show (a.map rowType).length=a.length by simp,drop_append_exact]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  · apply List.all_eq_true.mpr
    intro j hj
    have q := high j (List.mem_range.mp hj)
    rw [take_append_split,misses_append] at q
    exact decide_eq_true_eq.mpr (by omega)
  · by_cases e : s.special=6
    · simp [e]
    rw [show decide (s.special=6)=false by simp [e],Bool.false_or]
    apply List.all_eq_true.mpr
    intro j hj
    have q := over e j (List.mem_range.mp hj)
    rw [overlap_append] at q
    exact decide_eq_true_eq.mpr (by omega)

#print axioms bit_possible
#print axioms misses_possible
#print axioms prefix_pruning
end Erdos600.TwentyThreeFinite
