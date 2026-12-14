import Boundary

/-!
Exact Zarankiewicz numbers with three rows outside a forbidden rectangle.
The forbidden dimensions are (m-3) by (3a+2), with the first dimension
on the m side. Repeated columns are allowed.
-/
open Finset
namespace Atlas213

def regular (m n a : ℕ) : ℤ :=
  let B : ℤ := (a:ℤ)*m.choose 2 + (m:ℤ)/2
  let L : ℤ := (3*(a:ℤ)+1)*m.choose 3
  if L < n then L-n else min n (min B ((L-n)/((m:ℤ)-3)))

def bonus (m n a : ℕ) : ℤ :=
  if n < a*m.choose 2 + 3 then (a:ℤ)*m.choose 2 + 3 else regular m n a

def answer (m n a : ℕ) : ℤ := ((m:ℤ)-3)*n + bonus m n a

private theorem optimize {m n a : ℕ} (hm : 6 ≤ m)
    (hn : a*m.choose 2 + 3 ≤ n) :
    let s : Finset (Fin m) := univ
    (∀ F, Free s a F → cols s F = n → gain s F ≤ regular m n a) ∧
    ∃ F, Free s a F ∧ cols s F = n ∧ gain s F = regular m n a := by
  intro s
  have cs : s.card = m := card_fin _
  have sz : 6 ≤ s.card := by omega
  have nt : base s a + 3 ≤ (n:ℤ) := by
    unfold base; rw [cs]; exact_mod_cast hn
  have e : regular m n a =
      if budget s a < n then budget s a - n
      else min (n:ℤ) (min (peak s a) ((budget s a-n)/((s.card:ℤ)-3))) := by
    simp only [budget,peak,base,cs,regular]
  rw [e]
  split
  next l =>
    refine ⟨?_,last_build s sz a (by omega) n l.le⟩
    intro F ok c
    have := last_bound s sz a F ok
    omega
  next l =>
    have pos : 0 < (s.card:ℤ)-3 := by omega
    constructor
    · intro F ok c
      obtain ⟨u,v⟩ := offset s sz a F ok
      refine le_min (by omega) (le_min u ?_)
      rw [Int.le_ediv_iff_mul_le pos,mul_comm]
      have := roman s sz a F ok
      omega
    · have np : 0 ≤ peak s a := by
        unfold peak base
        exact add_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have nd : 0 ≤ (budget s a-n)/((s.card:ℤ)-3) := by
        rw [Int.le_ediv_iff_mul_le pos,zero_mul]
        omega
      apply build s (by omega) a (by omega) n _ (by omega) (by omega) (by omega)
      rw [← le_sub_iff_add_le,mul_comm,← Int.le_ediv_iff_mul_le pos]
      omega

private theorem sharp {m n a : ℕ} (hm : 6 ≤ m)
    (hn : max 3 (a*m.choose 2) ≤ n) :
    let s : Finset (Fin m) := univ
    (∀ F, Free s a F → cols s F = n → gain s F ≤ bonus m n a) ∧
    ∃ F, Free s a F ∧ cols s F = n ∧ gain s F = bonus m n a := by
  intro s
  by_cases h : n < a*m.choose 2 + 3
  · have ha : 1 ≤ (a:ℤ) := by
      by_cases z : a = 0
      · rw [z,zero_mul] at h; omega
      · omega
    have cs : s.card = m := card_fin _
    have sz : 6 ≤ s.card := by omega
    have b : base s a = ↑(a*m.choose 2) := by simp [base,cs]
    have eq : bonus m n a = base s a + 3 := by simp [bonus,h,b]
    rw [eq]
    refine ⟨?_,boundary s sz a ha n (by omega) (by omega)⟩
    intro F ok c
    have := (offset s sz a F ok).2
    omega
  · simp only [bonus,h,ite_false]
    exact optimize hm (by omega)

/-- Exact maximum among all binary matrices. Each column is its set of one-rows. -/
theorem zarankiewicz {m n a : ℕ} (hm : 6 ≤ m) (hn : max 3 (a*m.choose 2) ≤ n) :
    (∀ A : Fin n → Finset (Fin m),
      (∀ r : Finset (Fin m), r.card = m-3 →
        (univ.filter (fun j => r ⊆ A j)).card < 3*a+2) →
      ((∑ j, (A j).card : ℕ) : ℤ) ≤ answer m n a) ∧
    ∃ A : Fin n → Finset (Fin m),
      (∀ r : Finset (Fin m), r.card = m-3 →
        (univ.filter (fun j => r ⊆ A j)).card < 3*a+2) ∧
      ((∑ j, (A j).card : ℕ) : ℤ) = answer m n a := by
  obtain ⟨up,F,ok,c,g⟩ := sharp hm hn
  constructor
  · intro A h
    obtain ⟨P,np,p⟩ := encode A
    have u := up P ((p.iff_free np (by omega) a).mpr h) p.size
    rw [← p.total,count_ones,p.size,card_fin]
    exact add_le_add_right u _
  · obtain ⟨A,p⟩ := decode F ok.1 c
    refine ⟨A,(p.iff_free ok.1 (by omega) a).mp ok,?_⟩
    rw [← p.total,count_ones,c,g,card_fin]
    rfl

#print axioms zarankiewicz

/-- The diagonal forbidden graph K(t,t) with m = t+3. -/
theorem diagonal (a n : ℕ) (ha : 1 ≤ a) (hn : max 3 (a*(3*a+5).choose 2) ≤ n) :
    (∀ A : Fin n → Finset (Fin (3*a+5)),
      (∀ r : Finset (Fin (3*a+5)), r.card = 3*a+2 →
        (univ.filter (fun j => r ⊆ A j)).card < 3*a+2) →
      ((∑ j, (A j).card : ℕ) : ℤ) ≤ answer (3*a+5) n a) ∧
    ∃ A : Fin n → Finset (Fin (3*a+5)),
      (∀ r : Finset (Fin (3*a+5)), r.card = 3*a+2 →
        (univ.filter (fun j => r ⊆ A j)).card < 3*a+2) ∧
      ((∑ j, (A j).card : ℕ) : ℤ) = answer (3*a+5) n a := by
  have h := zarankiewicz (m := 3*a+5) (by omega) hn
  rw [show 3*a+5-3 = 3*a+2 by omega] at h
  exact h

#print axioms diagonal

example : answer 8 28 1 = 171 ∧ answer 8 32 1 = 192 ∧
    answer 8 64 1 = 352 ∧ answer 8 65 1 = 356 := by decide +kernel

example : answer 11 110 2 = 993 ∧ answer 11 115 2 = 1035 ∧
    answer 11 235 2 = 1995 ∧ answer 11 236 2 = 2002 := by decide +kernel

/-- Sharp loss relative to the all-pairs count in the indicated range.
The total incidence test still permits n columns of weight m-2. -/
theorem loss {m n a : ℕ} (hm : 6 ≤ m)
    (hn : a*m.choose 2 + m/2 ≤ n)
    (cap : (m-2)*n ≤ (3*a+1)*m.choose 3) :
    ((m:ℤ)-2)*n - answer m n a = (n:ℤ) - (a:ℤ)*m.choose 2 - (m:ℤ)/2 := by
  have h : ((m:ℤ)-2)*n ≤ (3*(a:ℤ)+1)*m.choose 3 := by
    have e := Int.ofNat_le.mpr cap
    push_cast [Nat.cast_sub (show 2 ≤ m by omega)] at e
    exact e
  have k : (a:ℤ)*m.choose 2 + (m:ℤ)/2 ≤ (n:ℤ) := by
    have e := Int.ofNat_le.mpr hn
    rw [Nat.cast_add,Nat.cast_mul,Int.natCast_ediv] at e
    exact e
  have pos : 0 < (m:ℤ)-3 := by omega
  have t := mul_nonneg pos.le (Int.natCast_nonneg n)
  have le : (n:ℤ) ≤ (3*(a:ℤ)+1)*m.choose 3 := by linarith only [t,h]
  have d : (n:ℤ) ≤ ((3*(a:ℤ)+1)*m.choose 3-n)/((m:ℤ)-3) := by
    rw [Int.le_ediv_iff_mul_le pos]
    linarith only [h]
  unfold answer bonus regular
  simp only [show ¬ n < a*m.choose 2+3 by omega,not_lt.mpr le,ite_false,
    min_eq_left (k.trans d),min_eq_right k]
  ring

theorem eight_by_eight :
    (∀ A : Fin 128 → Finset (Fin 11),
      (∀ r : Finset (Fin 11), r.card = 8 → (univ.filter (fun j => r ⊆ A j)).card < 8) →
      (∑ j, (A j).card) ≤ 1139) ∧
    ∃ A : Fin 128 → Finset (Fin 11),
      (∀ r : Finset (Fin 11), r.card = 8 → (univ.filter (fun j => r ⊆ A j)).card < 8) ∧
      (∑ j, (A j).card) = 1139 := by
  have h : answer 11 128 2 = 1139 := by decide +kernel
  obtain ⟨upper,A,ok,eq⟩ := zarankiewicz (m := 11) (n := 128) (a := 2) (by decide) (by decide)
  rw [h] at upper eq
  constructor
  · intro B hb
    exact_mod_cast upper B hb
  · exact ⟨A,ok,by exact_mod_cast eq⟩

#print axioms loss
#print axioms eight_by_eight

end Atlas213
